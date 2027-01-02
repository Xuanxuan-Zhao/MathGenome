import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Complement
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMetric
import Mathlib.LinearAlgebra.Trace

noncomputable section
namespace IndexGeometry.TOP05.Complement
open JointTopology JointTopology.Bundles JointTopology.Bundles.Frames
open Bundle Matrix Filter Topology Set
universe u
variable {K : Type} [RCLike K] {X : Type u} [TopologicalSpace X] {N : ℕ}

lemma splits (A : C(X,Mat K N))
    (h : ∀ x v, (A x).mulVecLin ((A x).mulVecLin v) = (A x).mulVecLin v) :
    Projection.Splits (VBundle.trivial K X N) (fun x => (A x).mulVecLin) := by
  apply Projection.projection
  · let e := Trivial.homeomorphProd X (Std K N)
    exact e.symm.continuous.comp (e.continuous.fst.prodMk
      ((A.continuous.comp e.continuous.fst).matrix_mulVec e.continuous.snd))
  · exact h
  intro x
  let d := fun y => Module.finrank K (LinearMap.range (A y).mulVecLin)
  have tr (y) : (A y).trace = (d y : K) := by
    have hp : LinearMap.IsProj (LinearMap.range (A y).mulVecLin) (A y).mulVecLin :=
      ⟨fun v => ⟨v,rfl⟩, by rintro _ ⟨v,rfl⟩; exact h y v⟩
    rw [← Matrix.trace_toLin'_eq]
    exact hp.trace
  have c : Continuous (fun y => (d y : ℝ)) := by
    simpa only [Function.comp_def,tr,RCLike.natCast_re] using
      (RCLike.continuous_re.comp A.continuous.matrix_trace)
  have l := (c.add continuous_const).continuousAt.eventually
    (lt_mem_nhds (show (d x : ℝ) < d x + 1 by linarith))
  have r := c.continuousAt.eventually
    (gt_mem_nhds (show (d x : ℝ) < d x + 1 by linarith))
  filter_upwards [l,r] with y hl hr
  change (d x : ℝ) < d y + 1 at hl
  change (d y : ℝ) < d x + 1 at hr
  have a : d x < d y + 1 := by exact_mod_cast hl
  have b : d y < d x + 1 := by exact_mod_cast hr
  change d y = d x
  omega

lemma unique {A B : Mat K N} {S : Submodule K (Std K N)}
    (a : OrthogonalOnto A S) (b : OrthogonalOnto B S) : A = B := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let v : Std K N := Pi.single j 1
  have hk : v - A.mulVecLin v ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker,map_sub,a.1,sub_self]
  rw [a.2.2, ← b.2.2, LinearMap.mem_ker,map_sub] at hk
  have hm : A.mulVecLin v ∈ LinearMap.range B.mulVecLin := by
    rw [b.2.1, ← a.2.1]
    exact ⟨v,rfl⟩
  have hf : B.mulVecLin (A.mulVecLin v) = A.mulVecLin v := by
    obtain ⟨w,hw⟩ := hm
    rw [← hw,b.1]
  rw [hf,sub_eq_zero] at hk
  exact hk.symm

lemma localProjection (D : X → Submodule K (Std K N))
    (h : Projection.Subbundle (VBundle.trivial K X N) D) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ B : C(U,Mat K N), ∀ y, OrthogonalOnto (B y) (D y.val) := by
  obtain ⟨U,n,s,ho,hx,c,hs⟩ := h x
  let M : U → Matrix (Fin N) (Fin n) K :=
    fun y => Matrix.of fun i j => s j y.val i
  have cm : Continuous M := by
    apply continuous_matrix
    intro i j
    let e := Trivial.homeomorphProd X (Std K N)
    exact (continuous_apply i).comp (e.continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp (c j))).snd
  have inj (y : U) : Function.Injective (M y).mulVec :=
    Matrix.mulVec_injective_iff.mpr (hs y.val y.property).1
  obtain ⟨ct,_,hp⟩ := Projection.orthogonal M cm inj
  refine ⟨U,ho,hx,⟨_,ct⟩,fun y => ?_⟩
  have he : LinearMap.range (M y).mulVecLin = D y.val := by
    rw [Matrix.range_mulVecLin]
    exact (hs y.val y.property).2
  rw [← he]
  exact hp y

theorem image : imageType.{u} := by
  intro K _ X _ N A ha
  have hs := splits A (by
    intro x v
    simp only [mulVecLin_apply,mulVec_mulVec,ha])
  refine ⟨hs,?_⟩
  let D := fun x => LinearMap.range (A x).mulVecLin
  have hex (x : X) : ∃ B, OrthogonalOnto B (D x) := by
    obtain ⟨U,_,hx,B,hB⟩ := localProjection D hs.1 x
    exact ⟨_,hB ⟨x,hx⟩⟩
  choose P hp using hex
  refine ⟨⟨P,?_⟩,hp⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨U,ho,hx,B,hB⟩ := localProjection D hs.1 x
  apply ContinuousOn.continuousAt _ (ho.mem_nhds hx)
  rw [continuousOn_iff_continuous_domRestrict]
  exact B.continuous.congr fun y => unique (hB y) (hp y.val)

lemma metric [T2Space X] [CompactSpace X] (V : VBundle K X) : Nonempty V.Metric := by
  apply exists_bundleMetric V
  let d := trivializationAt V.F V.E
  exact ⟨X,fun x => (d x).baseSet,paracompactNumerable _
    (fun x => (d x).open_baseSet)
    (fun x => ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩),
    fun x => ⟨d x,inferInstance,rfl⟩⟩

lemma realize (V : VBundle K X) (g : V.Metric)
    (h : Ambient.Complement V (some g) N) :
    ∃ P : C(X,Mat K N), Realizes V g P := by
  obtain ⟨i,r,ci,cr,hi,_,hk,hg⟩ := h
  let P := fun x => LinearMap.toMatrix' ((i x).comp (r x))
  have cp : Continuous P := by
    apply continuous_matrix
    intro j k
    have cc : Continuous (fun x => i x (r x (Pi.single k (1 : K)))) :=
      (ci.comp cr).comp (continuous_id.prodMk (continuous_const (y := (Pi.single k 1 : Std K N))))
    exact (continuous_apply j).comp cc
  have eq (x z) : (P x).mulVecLin z = i x (r x z) :=
    LinearMap.toMatrix'_mulVec ((i x).comp (r x)) z
  refine ⟨⟨P,cp⟩,i,r,ci,cr,hi,hg g rfl,eq,fun x => ?_⟩
  change OrthogonalOnto (P x) _
  refine ⟨fun z => by rw [eq,eq,hi],?_,fun z => ?_⟩
  · ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨_,(eq x v).symm⟩
    · rintro ⟨v,rfl⟩
      exact ⟨i x v,by rw [eq,hi]⟩
  · rw [LinearMap.mem_ker,eq,show i x (r x z) = 0 ↔ r x z = 0 from
      ⟨fun e => by rw [← hi x (r x z),e,map_zero],fun e => by rw [e,map_zero]⟩,hk]
    constructor
    · rintro h' _ ⟨v,rfl⟩
      exact h' v
    · exact fun h' v => h' _ ⟨v,rfl⟩

lemma emptyRealization [IsEmpty X] (V : VBundle K X) (g : V.Metric) (N : ℕ) :
    ∃ P : C(X,Mat K N), Realizes V g P := by
  refine ⟨0,fun _ => 0,fun _ => 0,?_,continuous_of_discreteTopology,
    fun x => isEmptyElim x,fun x => isEmptyElim x,fun x => isEmptyElim x,
    fun x => isEmptyElim x⟩
  exact continuous_const

theorem compact : compactType.{u} := by
  classical
  intro K _ X _ _ _ V
  refine ⟨(isCompact_range V.rank.continuous).finite DiscreteTopology.isDiscrete,?_⟩
  have (n : ℕ) : CompactSpace (Level V.rank n) :=
    isCompact_iff_compactSpace.mp (isClosed_eq V.rank.continuous continuous_const).isCompact
  let g : V.Metric := fun n => Classical.choice (metric (V.part n))
  obtain ⟨N,hN⟩ := Ambient.varying V.rank V.rank.continuous
    (fun n => V.part n.val) (fun n => some (g n.val))
  have hex (n : ℕ) : ∃ P : C(Level V.rank n,Mat K N), Realizes (V.part n) (g n) P := by
    rcases isEmpty_or_nonempty (Level V.rank n) with h|⟨x,hx⟩
    · exact emptyRealization _ _ _
    · exact realize _ _ (hN ⟨n,x,hx⟩)
  choose Q hQ using hex
  let P := fun x => Q (V.rank x) ⟨x,rfl⟩
  have eq (n : ℕ) : (fun x : Level V.rank n => P x.val) = ⇑(Q n) := by
    funext x
    obtain ⟨x,hx⟩ := x
    subst n
    rfl
  have cp : Continuous P := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ho : IsOpen {y | V.rank y = V.rank x} :=
      (isOpen_discrete ({V.rank x} : Set ℕ)).preimage V.rank.continuous
    apply ContinuousOn.continuousAt _ (ho.mem_nhds (show V.rank x = V.rank x from rfl))
    rw [continuousOn_iff_continuous_domRestrict]
    exact (Q (V.rank x)).continuous.congr (fun y => congrFun (eq (V.rank x)).symm y)
  refine ⟨g,N,⟨P,cp⟩,splits _ ?_,fun n => ?_⟩
  · intro x
    obtain ⟨_,_,_,_,_,_,_,ho⟩ := hQ (V.rank x)
    exact (ho ⟨x,rfl⟩).1
  · change Realizes (V.part n) (g n) (fun x => P x.val)
    rw [eq]
    exact hQ n

end IndexGeometry.TOP05.Complement
