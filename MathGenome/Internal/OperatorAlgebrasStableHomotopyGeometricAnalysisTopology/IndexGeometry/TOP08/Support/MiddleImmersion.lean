import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.TietzeExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Covering
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Examples.SpheresAndTori
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collars
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.RelativeSingularChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.AtlasComparison
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Collar
import Mathlib.Topology.UrysohnsLemma
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import Mathlib.Topology.Homotopy.Lifting
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MiddleImmersion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativePosition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleDiskFrames
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleNormalColumns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleTangentAdjustment

noncomputable section
open scoped Manifold ContDiff unitInterval Topology
open Set IndexGeometry.GEO12
namespace IndexGeometry.TOP08.MiddleImmersion
open MiddleSpec JetSpec

set_option maxHeartbeats 1200000

theorem collar : MiddleSpec.collar := by
  intro P M Y _ _ _ f c v h
  let a (p : I × I × P) : ℝ := p.2.1.val * (1 + p.1.val)
  let cut := projIcc (0 : ℝ) 1 zero_le_one
  have hc : Continuous cut := continuous_projIcc
  have ha : Continuous a := by unfold a; fun_prop
  have c0 : cut 0 = 0 := projIcc_left _
  have c1 : cut 1 = 1 := projIcc_right _
  have cv (t : I) : cut t.val = t := projIcc_of_mem _ t.property
  let left (p : I × I × P) := c.disk (cut (a p),p.2.2)
  let right (p : I × I × P) := f (h (cut (a p - 1),p.2.2))
  have hl : Continuous left := c.disk.continuous.comp
    ((hc.comp ha).prodMk continuous_snd.snd)
  have hr : Continuous right := f.continuous.comp (h.continuous.comp
    ((hc.comp (ha.sub continuous_const)).prodMk continuous_snd.snd))
  have agree (p) (hp : a p = 1) : left p = right p := by
    simp only [left,right,hp,sub_self,c0,c1,c.rim,h.apply_zero]
  refine ⟨⟨_,hl.if_le hr ha (continuous_const (y := (1 : ℝ))) agree⟩,?_,?_,?_⟩
  · intro r x
    have e : a (0,r,x) = r.val := by simp [a]
    exact (ite_eq_left (e.le.trans r.property.2) : (if a (0,r,x) ≤ 1 then left (0,r,x)
      else right (0,r,x)) = _).trans (by simp only [left,e,cv])
  · intro t x
    have e : a (t,0,x) = 0 := by simp [a]
    exact (ite_eq_left (e.le.trans zero_le_one) : (if a (t,0,x) ≤ 1 then left (t,0,x)
      else right (t,0,x)) = _).trans (by simp only [left,e,c0])
  · intro t x
    change (if a (t,1,x) ≤ 1 then left (t,1,x) else right (t,1,x)) = _
    have e : a (t,1,x) = 1 + t.val := by simp [a]
    have r : right (t,1,x) = f (h (t,x)) := by simp [right,e,cv]
    split
    · next hle => exact (agree _ (le_antisymm hle (by rw [e]; exact le_add_of_nonneg_right t.property.1))).trans r
    · exact r

variable {P M : Manifold} {n : ℕ}
abbrev Static (P M : Manifold) (n : ℕ) := MapsAt (fun _ : Fin n => P) M false

private theorem zeroTime : (0 : Time false) ∈ cube false :=
  ⟨le_rfl,fun i => Fin.elim0 i⟩

private theorem speed (g : Static P M n) (i : Fin n) (x : P) (u : Time false) (v : E P) :
    velocity g 0 i x u v = spatial g 0 i x v := by
  have hu : u = 0 := funext fun j => Fin.elim0 j
  let L : Time false →L[ℝ] E M :=
    mfderivWithin 𝓘(ℝ,Time false) M.model (fun s => g i (s,x)) (cube false) 0
  change L u + _ = _
  rw [hu,map_zero,zero_add]

private theorem regular (g : Static P M n) (hg : General (fun _ => ∅) 3 g)
    (hd : M.dim = 2 * P.dim) (i : Fin n) (x : P) :
    Function.Injective (spatial g 0 i x) := by
  let A := spatial g 0 i x
  have test := hg 0 zeroTime 1 (by decide) (fun _ => i) (fun _ => x)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ => rfl) univ
    (fun _ _ => ⟨0,0,0,fun _ h => False.elim h⟩)
  let D := (rankD g 0 i x).comp (LinearMap.inr ℝ (Time false) (E P))
  have sur : Function.Surjective D := by
    intro h
    obtain ⟨u,w,v,hv⟩ := test 0 (fun _ => h)
    have hu : u = 0 := funext fun j => Fin.elim0 j
    subst u
    exact ⟨v 0,(hv 0 trivial).2 trivial⟩
  have bound := LinearMap.finrank_le_finrank_of_surjective sur
  rw [MultiJet.normalDimension (X := P) (M := M) A,
    show Module.finrank ℝ (E P) = P.dim by simp [E]] at bound
  have k := A.finrank_range_add_finrank_ker
  rw [show Module.finrank ℝ (E P) = P.dim by simp [E]] at k
  by_contra hn
  have pos := Submodule.one_le_finrank_iff.mpr (mt (LinearMap.ker_eq_bot (f := A)).mp hn)
  have lt : P.dim < M.dim - Module.finrank ℝ (LinearMap.range A) := by omega
  have hp : 1 ≤ P.dim - Module.finrank ℝ (LinearMap.range A) := by omega
  exact (not_le.mpr lt) ((Nat.le_mul_of_pos_left _ hp).trans bound)

private theorem velocities (g : Static P M n) (hg : General (fun _ => ∅) 3 g)
    {q : ℕ} (hq : q ≤ 3) (z : Fin q → Fin n × P) (hz : Function.Injective z)
    (hit : ∀ j l, g (z j).1 (0,(z j).2) = g (z l).1 (0,(z l).2)) (a : Fin q → E M) :
    ∃ w : E M, ∃ v : Fin q → E P, ∀ j,
      spatial g 0 (z j).1 (z j).2 (v j) = a j + w := by
  have inj : Function.Injective (fun j => (⟨(z j).1,(z j).2⟩ : Σ _ : Fin n, P.carrier)) :=
    fun j l e => hz (congrArg (fun p : Σ _ : Fin n, P.carrier => (p.1,p.2)) e)
  obtain ⟨u,w,v,hv⟩ := hg 0 zeroTime q hq (fun j => (z j).1) (fun j => (z j).2)
    inj hit ∅ (fun _ _ => ⟨0,0,0,fun _ h => False.elim h⟩) a 0
  exact ⟨w,v,fun j => (speed g _ _ _ _).symm.trans (hv j trivial).1⟩

private theorem position (g : Static P M n) (had : Admissible g)
    (hg : General (fun _ => ∅) 3 g) (hp : 0 < P.dim) (hd : M.dim = 2 * P.dim) :
    MiddleSpec.Position P M (fun i x => g i (0,x)) := by
  refine ⟨fun i => ⟨⟨((had i).2 0 zeroTime).1,regular g hg hd i⟩,
    ((had i).2 0 zeroTime).2⟩,?_,?_⟩
  · intro z hz hit a
    obtain ⟨w,v,h⟩ := velocities g hg (by decide) z hz hit ![a,0]
    refine ⟨v 0,v 1,?_⟩
    exact (congrArg₂ (· - ·) (h 0) (h 1)).trans (by simp)
  · intro z hz hit
    let A := fun i => spatial g 0 (z i).1 (z i).2
    let L : (Fin 3 → E P) →ₗ[ℝ] E M × E M :=
      { toFun := fun v => (A 0 (v 0) - A 2 (v 2), A 1 (v 1) - A 2 (v 2))
        map_add' := by intros; simp [add_sub_add_comm]
        map_smul' := by intros; simp [smul_sub] }
    have sur : Function.Surjective L := by
      rintro ⟨a,b⟩
      obtain ⟨w,v,h⟩ := velocities g hg le_rfl z hz hit ![a,b,0]
      refine ⟨v,Prod.ext ?_ ?_⟩
      · exact (congrArg₂ (· - ·) (h 0) (h 2)).trans (by simp)
      · exact (congrArg₂ (· - ·) (h 1) (h 2)).trans (by simp)
    have bad := LinearMap.finrank_le_finrank_of_surjective sur
    simp [E,Module.finrank_prod,Module.finrank_pi_fintype] at bad
    omega

private theorem smoothInterior [CompactSpace P] (f : C(P,M))
    (hi : ∀ x, f x ∈ M.model.interior M) :
    ∃ g : C(P,M), Smooth P M g ∧ (∀ x, g x ∈ M.model.interior M) ∧ f.Homotopic g := by
  have op : IsOpen (M.model.interior M) := M.model.isOpen_interior (n := ∞) (by simp)
  obtain ⟨H,⟨hc,h0,_,ho⟩,hs⟩ := IndexGeometry.TOP08.Position.smoothing P M f ∅
    (univ ×ˢ M.model.interior M) f.continuous isClosed_empty
    ⟨∅,isOpen_empty,Subset.rfl,fun x hx => False.elim hx⟩
    (isOpen_univ.prod op) (fun x => ⟨trivial,hi x⟩)
  exact ⟨⟨fun x => H (1,x),hc.comp (continuous_const.prodMk continuous_id)⟩,
    hs,fun x => (ho 1 x).2,⟨⟨⟨H,hc⟩,h0,fun _ => rfl⟩⟩⟩

theorem generalPosition : MiddleSpec.generalPosition := by
  intro P M _ bd hp hd n f hi
  choose g sm inside hom using fun i => smoothInterior (f i) (hi i)
  let G : Static P M n := fun i p => g i p.2
  have adm : Admissible G := by
    intro i
    have s : ContMDiff P.model M.model ∞ (g i) := sm i
    exact ⟨(s.comp contMDiff_snd).contMDiffOn,fun _ _ => ⟨sm i,inside i⟩⟩
  have rel : Relative (P := fun _ : Fin n => P) (b := false) (fun _ => ∅) := by
    have cu : cube false = univ := eq_univ_of_forall fun t =>
      (show t = 0 from funext fun i => Fin.elim0 i).symm ▸ zeroTime
    intro i
    refine ⟨isClosed_empty,?_⟩
    simp [bd,cu]
  obtain ⟨H,h0,hs,had,good⟩ := MultiJet.perturbation n (fun _ => P) M false G
    (fun _ => ∅) adm rel 3 0 (fun i => Fin.elim0 i)
  obtain ⟨a,reg,_⟩ := good.exists
  have pos := position (H a) (had a).1 reg hp hd
  refine ⟨fun i => ⟨fun x => H a i (0,x),((pos.1 i).1.1).continuous⟩,pos,fun i => ?_⟩
  apply (hom i).trans
  let K (p : I × P) := (p.1.val * a, (0 : Time false), p.2)
  have hk : Continuous K := by unfold K; fun_prop
  have hc := (hs i).continuousOn.comp_continuous hk (fun p => ⟨trivial,zeroTime,trivial⟩)
  refine ⟨⟨⟨_,hc⟩,?_,?_⟩⟩
  · intro x
    change H ((0 : I).val * a) i (0,x) = g i x
    simp [h0,G]
  · intro x
    change H ((1 : I).val * a) i (0,x) = H a i (0,x)
    simp

open P202Specs.SingularChains P202Specs.RelativeSingularChains PDSpec LocalSpec.Singular
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem absoluteCycle {U : TopCat.{0}} {j : ℕ} (c : cycles (X := U) ∅ (j+1)) :
    boundary ℤ ℤ U j c.val = 0 := by
  have hc : π U ∅ j (boundary ℤ ℤ U j c.val) = 0 := c.property
  obtain ⟨e,he⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ ⟨U,∅⟩ j
  have h := he (boundary ℤ ℤ U j c.val)
  change e (π U ∅ j (boundary ℤ ℤ U j c.val)) = _ at h
  rw [hc,map_zero] at h
  apply Finsupp.ext
  intro s
  exact (congrArg (fun b : Outside ⟨U,∅⟩ j →₀ ℤ => b ⟨s,fun hs => hs (.single 0)⟩) h).symm

theorem homotopicPush {U W : TopCat.{0}} (f g : U ⟶ W) (h : TopCat.Homotopy f g)
    {j : ℕ} {a : Absolute U (j+1)} {b : Absolute W (j+1)}
    (hf : degreeOne f a b) : degreeOne g a b := by
  obtain ⟨_,c,d,ha,hb,hd⟩ := hf
  let K := P202.PrismHomotopy.chainPrism ℤ ℤ h
  let z := (K.hom (j+1) (j+2)).hom c.val
  have eq := K.comm (j+1)
  rw [dNext_eq K.hom (i' := j) (by rfl),prevD_eq K.hom (j' := j+2) (by rfl)] at eq
  have he := congrArg (fun l => l.hom c.val) eq
  change ((chainMap ℤ ℤ g).f (j+1)).hom c.val =
    (K.hom j (j+1)).hom (boundary ℤ ℤ U j c.val) + boundary ℤ ℤ W (j+1) z +
      ((chainMap ℤ ℤ f).f (j+1)).hom c.val at he
  rw [absoluteCycle c,map_zero,zero_add,hd] at he
  have hh : boundary ℤ ℤ W j (boundary ℤ ℤ W (j+1) z) = 0 :=
    congrArg (fun l => l.hom z) ((complex ℤ ℤ W).d_comp_d (j+2) (j+1) j)
  let e : cycles (X := W) ∅ (j+1) := ⟨boundary ℤ ℤ W (j+1) z,by
    change π W ∅ j (boundary ℤ ℤ W j _) = 0
    rw [hh,map_zero]⟩
  refine ⟨mapsTo_empty _ _,c,e+d,ha,?_,he⟩
  have hzero : cls e = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨π W ∅ (j+2) z,?_⟩
    exact congrArg (fun l => l.hom z)
      ((projection (chainFunctor ℤ ℤ) ⟨W,∅⟩).comm (j+2) (j+1))
  change cls e + cls d = b
  rw [hzero,zero_add,hb]

open CoveringSpec
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (f : C(M,X)) (p : C(Y,X))

def first : C(Pull f p,M) :=
  ⟨fun q => q.val.1, continuous_fst.comp continuous_subtype_val⟩

def second : C(Pull f p,Y) :=
  ⟨fun q => q.val.2, continuous_snd.comp continuous_subtype_val⟩

theorem liftMove (hp : IsCoveringMap p) (u : C(Z,Pull f p)) (v : C(Z,M))
    (H : ((first f p).comp u).Homotopy v) :
    ∃ (w : C(Z,Pull f p)) (K : u.Homotopy w), ∀ t x, first f p (K (t,x)) = H (t,x) := by
  let G := f.comp H.toContinuousMap
  let a := (second f p).comp u
  have h0 (x : Z) : G (0,x) = p (a x) := by
    change f (H (0,x)) = _
    rw [H.apply_zero]
    exact (u x).property
  let L := hp.liftHomotopy G a h0
  let K : C(I × Z,Pull f p) := ⟨fun q => ⟨(H q,L q),
    (congrFun (hp.liftHomotopy_lifts G a h0) q).symm⟩,
    (H.continuous.prodMk L.continuous).subtype_mk _⟩
  have k0 (x : Z) : K (0,x) = u x :=
    Subtype.ext (Prod.ext (H.apply_zero x) (hp.liftHomotopy_zero G a h0 x))
  exact ⟨⟨fun x => K (1,x),K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨K,k0,fun _ => rfl⟩,fun _ _ => rfl⟩

theorem moveCore (hp : IsCoveringMap p) (c : Core Z (Pull f p) Y (second f p))
    (v : C(Z,M)) (h : ((first f p).comp c.u).Homotopic v) :
    ∃ d : Core Z (Pull f p) Y (second f p), (first f p).comp d.u = v ∧
      ∃ (K : c.u.Homotopy d.u) (D : C(I × I × Z,Y)),
      (∀ r x, D (0,r,x) = c.disk (r,x)) ∧ (∀ r x, D (1,r,x) = d.disk (r,x)) ∧
      (∀ t x, D (t,0,x) = c.disk (0,x)) ∧ ∀ t x, D (t,1,x) = second f p (K (t,x)) := by
  obtain ⟨H⟩ := h
  obtain ⟨w,K,hK⟩ := liftMove f p hp c.u v H
  obtain ⟨D,d0,dc,dr⟩ := collar c w K
  let d : Core Z (Pull f p) Y (second f p) :=
    ⟨w,⟨fun q => D (1,q),D.continuous.comp (continuous_const.prodMk continuous_id)⟩,
     fun x y => (dc 1 x).trans ((c.centre x y).trans (dc 1 y).symm),
     fun x => (dr 1 x).trans (congrArg (second f p) (K.apply_one x))⟩
  exact ⟨d,ContinuousMap.ext fun x => (congrArg (first f p) (K.apply_one x).symm).trans ((hK 1 x).trans (H.apply_one x)),
    K,D,d0,fun _ _ => rfl,dc,dr⟩

open SmoothManifolds.CollarData

theorem pushInterior (M : Manifold) [CompactSpace M] :
    ∃ v : C(M,M), (ContinuousMap.id M).Homotopic v ∧ ∀ x, v x ∈ M.model.interior M := by
  classical
  obtain ⟨c⟩ := SmoothManifolds.Collars.collar_exists M.presentation
  let U := c.neighborhood
  let B := TOP05.CollarSpec.Boundary M
  have hb : IsClosed B := SmoothManifolds.isClosed_intrinsicBoundary M.presentation
  obtain ⟨b,hb1,_,hs,hr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hb.isCompact c.isOpen_neighborhood c.boundary_subset
  let G := c.toHomeomorph
  let τ (p : I × U) : CollarTime :=
    ⟨max (G.symm p.2).2.val (p.1.val * b p.2.val / 2),
     (G.symm p.2).2.property.1.trans (le_max_left _ _),
     max_lt (G.symm p.2).2.property.2 (by
       have h := mul_le_mul_of_nonneg_right p.1.property.2 (hr p.2.val).1
       have := (hr p.2.val).2
       linarith)⟩
  have ht : Continuous τ := by unfold τ; fun_prop
  let F (p : I × U) := (G ((G.symm p.2).1,τ p)).val
  have hf : Continuous F := by unfold F; fun_prop
  have fixed (p : I × U) (h : p.1.val * b p.2.val = 0) : F p = p.2.val := by
    have eq : τ p = (G.symm p.2).2 := Subtype.ext (by
      change max _ (p.1.val * b p.2.val / 2) = _
      rw [h,zero_div,max_eq_left (G.symm p.2).2.property.1])
    simp [F,eq]
  let H (p : I × M) := if h : p.2 ∈ U then F (p.1,⟨p.2,h⟩) else p.2
  have hc : Continuous H := by
    let D : Set (I × M) := Prod.snd ⁻¹' U
    let E : Set (I × M) := Prod.snd ⁻¹' (tsupport b)ᶜ
    have hd : ContinuousOn H D := by
      rw [continuousOn_iff_continuous_domRestrict]
      let a (p : D) : I × U := (p.val.1,⟨p.val.2,p.property⟩)
      have eq : D.domRestrict H = F ∘ a := funext fun p => dite_eq_left p.property
      rw [eq]
      exact hf.comp (by unfold a; fun_prop)
    have he : ContinuousOn H E := by
      apply continuous_snd.continuousOn.congr
      intro p hp
      unfold H
      split
      · next h =>
        exact fixed (p.1,⟨p.2,h⟩) (by simp [image_eq_zero_of_notMem_tsupport hp])
      · rfl
    have hu : D ∪ E = univ := eq_univ_of_forall fun p =>
      or_iff_not_imp_left.mpr fun hn h => hn (hs h)
    rw [← continuousOn_univ,← hu]
    exact hd.union_of_isOpen he (c.isOpen_neighborhood.preimage continuous_snd)
      ((isClosed_tsupport b).isOpen_compl.preimage continuous_snd)
  refine ⟨⟨fun x => H (1,x),hc.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨⟨⟨H,hc⟩,?_,fun _ => rfl⟩⟩,?_⟩
  · intro x
    change H (0,x) = x
    unfold H
    split
    · next h => exact fixed (0,⟨x,h⟩) (by simp)
    · rfl
  · intro x
    apply (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    change H (1,x) ∉ M.model.boundary M
    rw [Atlas.boundary]
    change H (1,x) ∉ B
    by_cases h : x ∈ U
    · let y : U := ⟨x,h⟩
      rw [show H (1,x) = F (1,y) from dite_eq_left y.property]
      intro hi
      let q : B := ⟨F (1,y),hi⟩
      have eq : G (q,timeZero) = G ((G.symm y).1,τ (1,y)) :=
        Subtype.ext (c.zero_section q)
      have hz : (τ (1,y)).val = 0 := congrArg (fun a => a.2.val) (G.injective eq.symm)
      have ht0 : (G.symm y).2.val ≤ (τ (1,y)).val := le_max_left _ _
      have he : (G.symm y).2 = timeZero := Subtype.ext
        (le_antisymm (ht0.trans hz.le) (G.symm y).2.property.1)
      have hh := c.zero_section (G.symm y).1
      change (G (_,timeZero)).val = _ at hh
      rw [← he,Prod.mk.eta,G.apply_symm_apply] at hh
      have hx : x ∈ B := by change y.val ∈ B; rw [hh]; exact (G.symm y).1.property
      have hp : (1:I).val * b x / 2 ≤ (τ (1,y)).val := le_max_right _ _
      rw [hz,show b x = 1 from hb1 hx] at hp
      norm_num at hp
    · rw [show H (1,x) = x from dite_eq_right h]
      exact fun hx => h (c.boundary_subset hx)

theorem positionForContinuous [CompactSpace P] [CompactSpace M]
    (bd : P.model.boundary P = ∅) (hp : 0 < P.dim) (hd : M.dim = 2 * P.dim)
    (u : Fin n → C(P,M)) :
    ∃ v : Fin n → C(P,M), MiddleSpec.Position P M (fun i => v i) ∧
      ∀ i, (u i).Homotopic (v i) := by
  obtain ⟨m,hm,hi⟩ := pushInterior M
  obtain ⟨v,pos,h⟩ := generalPosition P M bd hp hd n (fun i => m.comp (u i))
    (fun i x => hi (u i x))
  exact ⟨v,pos,fun i => (hm.comp (.refl (u i))).trans (h i)⟩

/-- From any system of continuous lifted cores to transverse representatives,
retaining each lifted homology class. No restriction on boundary contact in
the initial data. -/
theorem positionCores [CompactSpace M] {k : ℕ} (hk : 3 ≤ k) (hd : M.dim = 2*k)
    (hp : IsCoveringMap p) (S : Sphere k)
    (a : Fin n → Absolute (TopCat.of (Pull f p)) k)
    (c : Fin n → Core S.P (Pull f p) Y (second f p))
    (h : ∀ i, degreeOne (TopCat.ofHom (c i).u) S.z (a i)) :
    ∃ d : Fin n → Core S.P (Pull f p) Y (second f p),
      (∀ i, degreeOne (TopCat.ofHom (d i).u) S.z (a i)) ∧
      MiddleSpec.Position S.P M (fun i x => ((d i).u x).val.1) := by
  let := S.closed.1
  obtain ⟨v,pos,hom⟩ := positionForContinuous S.closed.2 (by rw [S.dim]; omega)
    (hd.trans (congrArg (2 * ·) S.dim.symm)) (fun i => (first f p).comp (c i).u)
  choose d eq track using fun i => moveCore f p hp (c i) (v i) (hom i)
  refine ⟨d,fun i => ?_,?_⟩
  · obtain ⟨H,_⟩ := track i
    have aux {j : ℕ} {U W : TopCat.{0}} (u v : U ⟶ W) (h : TopCat.Homotopy u v)
        (z : Absolute U j) (x : Absolute W j) (hj : 0 < j) :
        degreeOne u z x → degreeOne v z x := by
      cases j with
      | zero => omega
      | succ l => exact homotopicPush u v h
    exact aux _ _ H S.z (a i) (by omega) (h i)
  · change MiddleSpec.Position S.P M (fun i => (first f p).comp (d i).u)
    simpa only [eq] using (show MiddleSpec.Position S.P M (fun i => v i) from pos)


section Hurewicz
open JointTopology.Homotopy HDiskClass.Spec HRel.Spec P202Specs.Topology
open P202Specs.RelativeFundamentalClass P202Specs.ChainLES HomologicalComplex
open P202Specs.RelativeSingularChains

def delta (Q : Pair.{0}) (k : ℕ) :=
  connecting (P202.RelativeSingularChains.sequence_shortExact (ordinaryFunctor ℤ ℤ) Q)
    ((k+1 : ℕ) : ℤ) (k : ℤ) (by simp)

/-- On the simply connected lifted pair every element killed by inclusion
is the image of the boundary of one fixed generator of the cubical disk. -/
theorem diskBoundary [CompactlyGeneratedSpace X] (A : Set X) [SimplyConnectedSpace A]
    (x : A) (j : ℕ) (hc : relativeConnected (j+1) A) :
    let Q := boundaryPair X A
    ∃ z : Volume.{0} (j+1), (∃ e : Volume.{0} (j+1) ≃ₗ[ℤ] ℤ, e z = 1) ∧
      ∀ a : (HDiskClass.Spec.H (j+1)).obj Q.sub,
      (HDiskClass.Spec.H (j+1)).map Q.inclusion a = 0 →
      ∃ u : relativeCube (j+1) A x,
        (HDiskClass.Spec.H (j+1)).map (rep u).restrict
          (delta (disk (j+1)) (j+1) z) = a := by
  intro Q
  obtain ⟨z,h,_,gen,form,_,_,_,_,_,rel,_⟩ := C2_8.hurewicz.{0}
  have sur := (rel j X A x (fun a b => PathConnectedSpace.joined a b)
    (fun a => (higherPiOneEquiv a).injective.subsingleton) hc).1.2
  refine ⟨z j,gen j,?_⟩
  intro a ha
  obtain ⟨s,_,nat⟩ := P202.RelativeSingularChains.ordinary_les.{0,0,0} ℤ ℤ
  have sh := (shortExact_iff_degreewise_shortExact _).mpr (s Q)
  have exactness := sh.homology_exact₁ ((j+2 : ℕ) : ℤ) ((j+1 : ℕ) : ℤ) (by simp; omega)
  obtain ⟨b,hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp exactness a ha
  obtain ⟨u,hu⟩ := sur b
  obtain ⟨w,rfl⟩ := Quotient.exists_rep u
  have hw : (R (j+2)).map (rep w) (z j) = b := (form j X A x w).symm.trans hu
  refine ⟨w,?_⟩
  have hn := (nat _ _ (rep w)).2.2 ((j+2 : ℕ) : ℤ) ((j+1 : ℕ) : ℤ) (by simp; omega)
  refine (congrArg (fun l => l.hom (z j)) hn).trans ?_
  change delta Q (j+1) ((R (j+2)).map (rep w) (z j)) = a
  rw [hw]
  exact hb


open HMarkedDisk.Spec
open P202.Homology.CellularDegrees.ConnectingBridge

def shrink (k : ℕ) : C(I × (disk.{0} k).space,(disk.{0} k).space) :=
  ⟨fun q => ULift.up ((fun i => q.1 * q.2.down.1 i),q.1 * q.2.down.2),by
    change Continuous (fun q : I × ULift.{0} (Box k) =>
      ULift.up.{0} ((fun i => q.1 * q.2.down.1 i),q.1 * q.2.down.2))
    fun_prop⟩

theorem shrink_zero (k : ℕ) (x : (disk.{0} k).space) :
    shrink k (0,x) = ULift.up (0 : Box k) := by
  change ULift.up.{0} ((fun i => (0:I) * x.down.1 i),(0:I) * x.down.2) = _
  simp only [zero_mul]
  rfl

theorem shrink_one (k : ℕ) (x : (disk.{0} k).space) : shrink k (1,x) = x := by
  change ULift.up.{0} ((fun i => (1:I) * x.down.1 i),(1:I) * x.down.2) = _
  simp only [one_mul]
  rfl

theorem boundaryGenerator (k : ℕ) (hk : 0 < k) : IsIso (delta (disk k) k) := by
  let b : (disk.{0} k).space := ULift.up (0 : Box k)
  let _ : Nonempty (disk.{0} k).space := ⟨b⟩
  have ht : (ContinuousMap.const (disk.{0} k).space b).Homotopic
      (ContinuousMap.id _) := ⟨⟨shrink k,shrink_zero k,shrink_one k⟩⟩
  let _ : ContractibleSpace (disk.{0} k).space :=
    (contractible_iff_id_nullhomotopic _).mpr ⟨b,ht.symm⟩
  have h := pairConnecting_isIso_of_contractible ℤ ℤ (disk.{0} k) k hk
  rw [P202Specs.CellularChains.pairConnecting_eq ℤ ℤ _ _
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ _)] at h
  exact h

/-- In the lifted pair, use any parametrization of the cubical boundary.
The same fundamental class works simultaneously for all elements. -/
theorem continuousKernel [CompactlyGeneratedSpace X] (A : Set X) [SimplyConnectedSpace A]
    (x : A) (j : ℕ) (hc : relativeConnected (j+1) A)
    (S : TopCat.{0}) (e : S ≃ₜ (disk.{0} (j+1)).sub) :
    let Q := boundaryPair X A
    let T := HDiskClass.Spec.H.{0} (j+1)
    ∃ z : (T.obj S), (∃ b : T.obj S ≃ₗ[ℤ] ℤ, b z = 1) ∧
      ∀ a : T.obj Q.sub, T.map Q.inclusion a = 0 →
      ∃ c : Core S Q.sub X Q.inclusion.hom, T.map (TopCat.ofHom c.u) z = a := by
  intro Q T
  obtain ⟨v,⟨b,hb⟩,hv⟩ := diskBoundary A x j hc
  let D := disk.{0} (j+1)
  let E := T.mapIso (TopCat.isoOfHomeo (X := S) (Y := D.sub) e)
  have hd := boundaryGenerator (j+1) (by omega)
  let F := asIso (delta D (j+1))
  let B := E.toLinearEquiv.trans (F.toLinearEquiv.symm.trans b)
  let z := E.inv (F.hom v)
  have ez : E.hom z = F.hom v := E.inv_hom_id_apply _
  refine ⟨z,⟨B,?_⟩,?_⟩
  · change b (F.inv (E.hom z)) = _
    rw [ez,F.hom_inv_id_apply,hb]
  intro a ha
  obtain ⟨u,hu⟩ := hv a ha
  let g := (rep u).restrict
  let w := (TopCat.isoOfHomeo (X := S) (Y := D.sub) e).hom ≫ g
  let d : C(I × S,X) := ⟨fun p => (rep u).map (shrink (j+1) (p.1,(e p.2).val)),
    (rep u).map.hom.continuous.comp ((shrink (j+1)).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp (e.continuous.comp continuous_snd))))⟩
  refine ⟨⟨w.hom,d,?_,?_⟩,?_⟩
  · intro s t
    simp only [d,ContinuousMap.coe_mk,shrink_zero]
  · intro s
    simp only [d,ContinuousMap.coe_mk,shrink_one]
    rfl
  · change T.map w z = a
    rw [show T.map w = E.hom ≫ T.map g from T.map_comp _ _,ModuleCat.comp_apply,ez]
    exact hu

end Hurewicz

section Compare
open HomologicalComplex JointTopology.Homotopy
variable (U : TopCat.{0}) (j : ℕ)

theorem emptyProjection : Function.Bijective (π U ∅ j) := by
  obtain ⟨e,he⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ ⟨U,∅⟩ j
  constructor
  · intro a b h
    have q : outsideProjection ℤ ℤ ⟨U,∅⟩ j a = outsideProjection ℤ ℤ ⟨U,∅⟩ j b :=
      (he a).symm.trans ((congrArg e h).trans (he b))
    exact Finsupp.ext fun s => congrArg
      (fun l : Outside ⟨U,∅⟩ j →₀ ℤ => l ⟨s,fun hs => hs (.single 0)⟩) q
  · intro z
    obtain ⟨a,ha⟩ := P202.RelativeSingularChains.outsideProjection_surjective ℤ ℤ ⟨U,∅⟩ j (e z)
    exact ⟨a,e.injective ((he a).trans ha)⟩

abbrev Cx := complex ℤ ℤ U
abbrev Cy := cycles (X := U) ∅ (j+1)
theorem dFromZero (c : Cy U j) : ((Cx U).sc (j+1)).g.hom c.val = 0 := by
  change ((Cx U).dFrom (j+1)).hom c.val = 0
  rw [dFrom_eq _ (j := j) (by rfl),ModuleCat.hom_comp,LinearMap.comp_apply]
  exact (congrArg _ (absoluteCycle c)).trans (map_zero _)

def toCycles : Cy U j →ₗ[ℤ] (Cx U).cycles (j+1) := by
  let S := (Cx U).sc (j+1)
  let a : Cy U j →ₗ[ℤ] S.moduleCatLeftHomologyData.K :=
    (Cy U j).subtype.codRestrict S.g.hom.ker (fun x => dFromZero U j x)
  exact S.moduleCatCyclesIso.inv.hom.comp a

theorem readCycles (c : Cy U j) :
    (Cx U).iCycles (j+1) (toCycles U j c) = c.val := by
  let S := (Cx U).sc (j+1)
  let x : S.moduleCatLeftHomologyData.K := ⟨c.val,dFromZero U j c⟩
  change S.iCycles (S.moduleCatCyclesIso.inv x) = _
  rw [← ModuleCat.comp_apply,ShortComplex.moduleCatCyclesIso_inv_iCycles]
  rfl

def projectCycle := ((Cx U).homologyπ (j+1)).hom.comp (toCycles U j)

theorem projectSurj : Function.Surjective (projectCycle U j) := by
  intro a
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective ((Cx U).homologyπ (j+1))).mp inferInstance a
  let c := (Cx U).iCycles (j+1) x
  have hc : boundary ℤ ℤ U j c = 0 := by
    have h := (Cx U).iCycles_d (j+1) j
    exact congrArg (fun l => l.hom x) h
  let z : Cy U j := ⟨c,by change π U ∅ j (boundary ℤ ℤ U j c) = 0; rw [hc,map_zero]⟩
  have eq : toCycles U j z = x :=
    (ModuleCat.mono_iff_injective ((Cx U).iCycles (j+1))).mp inferInstance (readCycles U j z)
  exact ⟨z,congrArg ((Cx U).homologyπ (j+1)) eq⟩

theorem projectKer : nullCycles (X := U) ∅ (j+1) = (projectCycle U j).ker := by
  ext z
  let S := (Cx U).sc (j+1)
  change (∃ w, diff U ∅ (j+1) w = π U ∅ (j+1) z.val) ↔ S.homologyπ (toCycles U j z) = 0
  rw [P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ]
  change _ ↔ ∃ w, (Cx U).dTo (j+1) w = (Cx U).iCycles (j+1) (toCycles U j z)
  have rel : (ComplexShape.down ℕ).Rel (j+2) (j+1) := rfl
  rw [readCycles,dTo_eq _ rel]
  simp only [ModuleCat.comp_apply]
  let e := (Cx U).xPrevIso rel
  have eq (w : Chains ℤ U (j+2)) : diff U ∅ (j+1) (π U ∅ (j+2) w) =
      π U ∅ (j+1) (boundary ℤ ℤ U (j+1) w) :=
    congrArg (fun l => l.hom w) ((projection (chainFunctor ℤ ℤ) ⟨U,∅⟩).comm (j+2) (j+1))
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨w,rfl⟩ := (emptyProjection U (j+2)).2 v
    refine ⟨e.inv w,?_⟩
    rw [e.inv_hom_id_apply]
    exact (emptyProjection U (j+1)).1 ((eq w).symm.trans hv)
  · rintro ⟨w,hw⟩
    exact ⟨_,(eq (e.hom w)).trans (congrArg _ hw)⟩

theorem indexEq (k : ℕ) : (degreeEmbedding 0).f k = (k : ℤ) := zero_add _

def compareAbsolute : Absolute U (j+1) ≃ₗ[ℤ] (HDiskClass.Spec.H (j+1)).obj U :=
  ((Submodule.quotEquivOfEq _ _ (projectKer U j)).trans
    ((projectCycle U j).quotKerEquivOfSurjective (projectSurj U j))).trans
    ((Cx U).extendHomologyIso (degreeEmbedding 0) (indexEq (j+1))).symm.toLinearEquiv

variable {U j} {W : TopCat.{0}}
theorem compareNatural (g : U ⟶ W) (c : Cy U j) (d : Cy W j)
    (h : ((chainMap ℤ ℤ g).f (j+1)).hom c.val = d.val) :
    (HDiskClass.Spec.H (j+1)).map g (compareAbsolute U j (cls c)) =
      compareAbsolute W j (cls d) := by
  let G := chainMap ℤ ℤ g
  have eq : cyclesMap G (j+1) (toCycles U j c) = toCycles W j d := by
    apply (ModuleCat.mono_iff_injective ((Cx W).iCycles (j+1))).mp inferInstance
    rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,readCycles,readCycles]
    exact h
  let L := (Cx U).extendHomologyIso (degreeEmbedding 0) (indexEq (j+1))
  let R := (Cx W).extendHomologyIso (degreeEmbedding 0) (indexEq (j+1))
  have hc : compareAbsolute U j (cls c) = L.inv (projectCycle U j c) := rfl
  have hd : compareAbsolute W j (cls d) = R.inv (projectCycle W j d) := rfl
  rw [hc,hd]
  apply (ModuleCat.mono_iff_injective R.hom).mp inferInstance
  rw [R.inv_hom_id_apply]
  have hn : (HDiskClass.Spec.H (j+1)).map g ≫ R.hom =
      L.hom ≫ homologyMap G (j+1) :=
    extendHomologyIso_hom_naturality G (degreeEmbedding 0) (indexEq (j+1))
  refine (congrArg (fun l => l.hom (L.inv (projectCycle U j c))) hn).trans ?_
  change homologyMap G (j+1) (L.hom (L.inv (projectCycle U j c))) = _
  rw [L.inv_hom_id_apply]
  change homologyMap G (j+1) ((Cx U).homologyπ (j+1) (toCycles U j c)) = _
  rw [← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply,eq]
  rfl

theorem degreeIff (g : U ⟶ W) (a : Absolute U (j+1)) (b : Absolute W (j+1)) :
    degreeOne g a b ↔ (HDiskClass.Spec.H (j+1)).map g (compareAbsolute U j a) =
      compareAbsolute W j b := by
  constructor
  · rintro ⟨_,c,d,rfl,rfl,h⟩
    exact compareNatural g c d h
  · intro h
    obtain ⟨c,rfl⟩ := (nullCycles (X := U) ∅ (j+1)).mkQ_surjective a
    let v := ((chainMap ℤ ℤ g).f (j+1)).hom c.val
    have hv : boundary ℤ ℤ W j v = 0 := by
      have hcomm := congrArg (fun l => l.hom c.val) ((chainMap ℤ ℤ g).comm (j+1) j).symm
      change ((chainMap ℤ ℤ g).f j).hom (boundary ℤ ℤ U j c.val) =
        boundary ℤ ℤ W j v at hcomm
      rwa [absoluteCycle,map_zero,eq_comm] at hcomm
    let d : Cy W j := ⟨v,by
      change π W ∅ j (boundary ℤ ℤ W j v) = 0
      rw [hv,map_zero]⟩
    exact ⟨mapsTo_empty _ _,c,d,rfl,(compareAbsolute W j).injective
      ((compareNatural g c d rfl).symm.trans h),rfl⟩


open P202Specs.RelativeFundamentalClass
theorem kernelInPD [CompactlyGeneratedSpace X] (A : Set X) [SimplyConnectedSpace A]
    (x : A) (j : ℕ) (hc : HRel.Spec.relativeConnected (j+1) A)
    (S : TopCat.{0}) (e : S ≃ₜ (HDiskClass.Spec.disk.{0} (j+1)).sub) :
    let Q := boundaryPair X A
    ∃ z : Absolute S (j+1), (∀ y : Absolute S (j+1), ∃! m : ℤ, m • z = y) ∧
      ∀ a : Absolute Q.sub (j+1), degreeOne Q.inclusion a 0 →
      ∃ c : Core S Q.sub X Q.inclusion.hom, degreeOne (TopCat.ofHom c.u) z a := by
  intro Q
  obtain ⟨v,⟨b,hb⟩,hv⟩ := continuousKernel A x j hc S e
  let z := (compareAbsolute S j).symm v
  have hz : compareAbsolute S j z = v := LinearEquiv.apply_symm_apply _ _
  refine ⟨z,?_,?_⟩
  · let E := (compareAbsolute S j).trans b
    have he : E z = 1 := (congrArg b hz).trans hb
    have hm (m : ℤ) : E (m • z) = m := by rw [map_smul,he,smul_eq_mul,mul_one]
    intro y
    exact ⟨E y,E.injective (hm _),fun m h => (hm m).symm.trans (congrArg E h)⟩
  · intro a ha
    have h := (degreeIff _ _ _).mp ha
    obtain ⟨c,hc⟩ := hv (compareAbsolute Q.sub j a) (h.trans (compareAbsolute Q.space j).map_zero)
    refine ⟨c,(degreeIff _ _ _).mpr ?_⟩
    rw [hz]
    exact hc

end Compare
end IndexGeometry.TOP08.MiddleImmersion

section
open Filter Set
open scoped Topology unitInterval
namespace IndexGeometry.TOP08.MiddleImmersion.Motion
variable {B E D : Type} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

/-- A left inverse depending continuously on the parameters near a point
of full column rank. -/
theorem localRetraction (a : B → D →L[ℝ] E) {U : Set B} (ha : ContinuousOn a U)
    (p : B) (hp : U ∈ 𝓝 p) (hi : Function.Injective (a p)) :
    ∃ W ∈ 𝓝 p, W ⊆ U ∧ ∃ r : B → E →L[ℝ] D, ContinuousOn r W ∧
      ∀ q ∈ W, ∀ v, r q (a q v) = v := by
  obtain ⟨l,hl⟩ := (a p).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let L := l.toContinuousLinearMap
  let A (q : B) := L.comp (a q)
  have hA : ContinuousOn A U := continuousOn_clm_apply.mpr fun v =>
    L.continuous.comp_continuousOn (continuousOn_clm_apply.mp ha v)
  have e : A p = 1 := by
    ext v
    exact LinearMap.congr_fun hl v
  let W := U ∩ {q | IsUnit (A q)}
  have hw : W ∈ 𝓝 p := inter_mem hp
    ((hA.continuousAt hp) (Units.isOpen.mem_nhds (show IsUnit (A p) by rw [e]; exact isUnit_one)))
  refine ⟨W,hw,inter_subset_left,fun q => (Ring.inverse (A q)).comp L,?_,?_⟩
  · have hc : ContinuousOn Ring.inverse {x : D →L[ℝ] D | IsUnit x} := by
      rintro _ ⟨u,rfl⟩
      exact (NormedRing.inverse_continuousAt u).continuousWithinAt
    exact continuousOn_clm_apply.mpr fun v => continuousOn_clm_apply.mp
      (hc.comp (hA.mono inter_subset_left) (fun _ h => h.2)) (L v)
  · intro q h v
    exact congrArg (fun g : D →L[ℝ] D => g v) (Ring.inverse_mul_cancel _ h.2)

def equiv (a : E →L[ℝ] E) (h : IsUnit a) : E ≃ₗ[ℝ] E :=
  { a.toLinearMap with
    invFun := fun v => Ring.inverse a v
    left_inv := fun v => congrArg (fun g : E →L[ℝ] E => g v) (Ring.inverse_mul_cancel _ h)
    right_inv := fun v => congrArg (fun g : E →L[ℝ] E => g v) (Ring.mul_inverse_cancel _ h) }

/-- Compose the small changes on a uniform time subdivision. This keeps
the given time parameter in the equation for the moving columns. -/
theorem integrate [CompactSpace B] (R : I → I → B → (E →L[ℝ] E) → Prop)
    (init : ∀ x, R 0 0 x 1)
    (trans : ∀ s t u x a b, R s t x a → R t u x b → R s u x (b.comp a))
    (A : (I × I) × B → E →L[ℝ] E) (cA : Continuous A)
    (diag : ∀ t x, A ((t,t),x) = 1)
    (hr : ∀ s t x, R s t x (A ((s,t),x))) :
    ∃ G : I × B → E →L[ℝ] E, Continuous G ∧ (∀ x, G (0,x) = 1) ∧
      ∀ t x, IsUnit (G (t,x)) ∧ R 0 t x (G (t,x)) := by
  have around (t : I) : ∃ W : Set I, IsOpen W ∧ t ∈ W ∧
      ∀ a ∈ W, ∀ b ∈ W, ∀ x, IsUnit (A ((a,b),x)) := by
    have op : IsOpen {z | IsUnit (A z)} := Units.isOpen.preimage cA
    obtain ⟨u,v,hu,_,ht,hv,hsub⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (t,t))) (isCompact_univ (X := B)) op (by
        rintro ⟨p,x⟩ ⟨hp,_⟩
        change p = (t,t) at hp
        subst p
        change IsUnit (A ((t,t),x))
        rw [diag]
        exact isUnit_one)
    obtain ⟨l,hl,r,hr,h⟩ := mem_nhds_prod_iff.mp (hu.mem_nhds (ht (mem_singleton _)))
    obtain ⟨w,hw,wo,wt⟩ := mem_nhds_iff.mp (inter_mem hl hr)
    exact ⟨w,wo,wt,fun a ha b hb x => hsub ⟨h ⟨(hw ha).1,(hw hb).2⟩,hv (mem_univ x)⟩⟩
  choose W ho hm hw using around
  obtain ⟨t,h0,mono,⟨N,hN⟩,cov⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    ho (fun x _ => mem_iUnion.mpr ⟨x,hm x⟩)
  have step (m : ℕ) : ∃ G : I × B → E →L[ℝ] E, Continuous G ∧ (∀ x, G (0,x) = 1) ∧
      ∀ r x, IsUnit (G (r,x)) ∧ R 0 (min r (t m)) x (G (r,x)) := by
    induction m with
    | zero =>
      refine ⟨fun _ => 1,continuous_const,fun _ => rfl,fun r x => ⟨isUnit_one,?_⟩⟩
      rw [h0,min_eq_right (show (0:I) ≤ r from bot_le)]
      exact init x
    | succ m ih =>
      obtain ⟨G,cg,g0,hg⟩ := ih
      obtain ⟨i,hi⟩ := cov m
      let s (r : I) := max (t m) (min r (t (m+1)))
      let F (p : I × B) := A ((t m,s p.1),p.2)
      have cf : Continuous F := by unfold F s; fun_prop
      have le := mono (Nat.le_succ m)
      have sf (r : I) (h : r ≤ t m) : s r = t m :=
        max_eq_left ((min_le_left _ _).trans h)
      refine ⟨fun p => (F p).comp (G p),cf.clm_comp cg,?_,?_⟩
      · intro x
        have e : F (0,x) = 1 := by unfold F; rw [sf 0 bot_le,diag]
        dsimp only; rw [e,g0]; rfl
      intro r x
      have hf : IsUnit (F (r,x)) := hw i _ (hi ⟨le_rfl,le⟩) _ (hi
        ⟨le_max_left _ _,max_le le (min_le_right _ _)⟩) x
      refine ⟨hf.mul (hg r x).1,?_⟩
      rcases le_total r (t m) with h|h
      · have e : F (r,x) = 1 := by unfold F; rw [sf r h,diag]
        dsimp only; rw [e,min_eq_left (h.trans le)]
        change R 0 r x (G (r,x))
        simpa only [min_eq_left h] using (hg r x).2
      · have e : s r = min r (t (m+1)) := max_eq_right (le_min h le)
        have g := (hg r x).2
        rw [min_eq_right h] at g
        rw [← e]
        exact trans _ _ _ _ _ _ g (hr _ _ _)
  obtain ⟨G,cg,g0,hg⟩ := step N
  refine ⟨G,cg,g0,fun r x => ?_⟩
  simpa only [hN N le_rfl,min_eq_left (show r ≤ (1:I) from le_top)] using hg r x

open GEO12 Bundle
open scoped Manifold

set_option maxHeartbeats 1200000
variable (P : Manifold)
abbrev PairTimes (P : Manifold) := (I × I) × P.carrier

/-- Extend the change on the moving summand to the fixed ambient space.
The prescribed second summand must lie in the kernel of each extension. -/
theorem extensions [CompactSpace P]
    (J : I → ∀ x : P, Tangent P x →ₗ[ℝ] E) (N : P → D →ₗ[ℝ] E)
    (cj : Continuous (fun p : I × TangentBundle P.model P => J p.1 p.2.1 p.2.2))
    (cn : ∀ w, Continuous (fun x => N x w))
    (inj : ∀ t x, Function.Injective ((J t x).coprod (N x))) :
    ∃ B : C(PairTimes P,E →L[ℝ] E), ∀ p,
      (∀ v w, B p (J p.1.1 p.2 v + N p.2 w) = J p.1.2 p.2 v) ∧
      ∀ z, B p z ∈ LinearMap.range (J p.1.2 p.2) := by
  let T (p : PairTimes P) := {b : E →L[ℝ] E |
    (∀ v w, b (J p.1.1 p.2 v + N p.2 w) = J p.1.2 p.2 v) ∧
      ∀ z, b z ∈ LinearMap.range (J p.1.2 p.2)}
  have convex (p) : Convex ℝ (T p) := by
    intro a ha b hb u v _ _ huv
    refine ⟨fun y w => ?_,fun z => ?_⟩
    · simp only [add_apply,smul_apply,
        ha.1,hb.1,← add_smul,huv,one_smul]
    · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (ha.2 z))
        (Submodule.smul_mem _ _ (hb.2 z))
  apply exists_continuous_forall_mem_convex_of_local convex
  intro p
  let V := Fin P.dim → ℝ
  let t := trivializationAt V (TangentSpace P.model) p.2
  let U : Set (PairTimes P) := Prod.snd ⁻¹' t.baseSet
  have hp : U ∈ 𝓝 p := (t.open_baseSet.preimage continuous_snd).mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt V (TangentSpace P.model) p.2)
  let l (q : PairTimes P) := Trivialization.symmL ℝ t q.2
  have bij (q : PairTimes P) (hq : q ∈ U) : Function.Bijective (l q) := by
    unfold l
    rw [← Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ) t hq]
    exact ContinuousLinearEquiv.bijective _
  have cs (v : V) : ContinuousOn
      (fun q : PairTimes P => (⟨q.2,l q v⟩ : TangentBundle P.model P)) U := by
    have hh : ContinuousOn
        (fun q : PairTimes P => (⟨q.2,t.symm q.2 v⟩ : TangentBundle P.model P)) U :=
      t.continuousOn_symm.comp (continuous_snd.prodMk continuous_const).continuousOn
        (fun q hq => ⟨hq,trivial⟩)
    apply hh.congr
    intro q hq
    simp only [l,Trivialization.symmL_apply t hq]
  let a (q : PairTimes P) : V × D →L[ℝ] E :=
    (((J q.1.1 q.2).comp (l q).toLinearMap).coprod (N q.2)).toContinuousLinearMap
  let b (q : PairTimes P) : V × D →L[ℝ] E :=
    (((J q.1.2 q.2).comp (l q).toLinearMap).comp (LinearMap.fst ℝ V D)).toContinuousLinearMap
  have ca : ContinuousOn a U := by
    apply continuousOn_clm_apply.mpr
    intro v
    exact (cj.comp_continuousOn (continuous_fst.fst.continuousOn.prodMk (cs v.1))).add
      ((cn v.2).comp continuous_snd).continuousOn
  have cb : ContinuousOn b U := by
    apply continuousOn_clm_apply.mpr
    intro v
    exact cj.comp_continuousOn (continuous_fst.snd.continuousOn.prodMk (cs v.1))
  have ai : Function.Injective (a p) := by
    intro v w h
    have eq : (l p v.1,v.2) = (l p w.1,w.2) := inj p.1.1 p.2 h
    exact Prod.ext ((bij p (mem_of_mem_nhds hp)).1 (congrArg Prod.fst eq)) (Prod.mk.inj eq).2
  obtain ⟨W,hw,sub,r,cr,hr⟩ := localRetraction a ca p hp ai
  refine ⟨W,hw,fun q => (b q).comp (r q),(cb.mono sub).clm_comp cr,?_⟩
  intro q hq
  refine ⟨?_,fun z => ⟨l q (r q z).1,rfl⟩⟩
  intro v w
  obtain ⟨u,rfl⟩ := (bij q (sub hq)).2 v
  exact congrArg (b q) (hr q hq (u,w))

theorem carry [CompactSpace P]
    (J : I → ∀ x : P, Tangent P x →ₗ[ℝ] E) (N : P → D →ₗ[ℝ] E)
    (cj : Continuous (fun p : I × TangentBundle P.model P => J p.1 p.2.1 p.2.2))
    (cn : ∀ w, Continuous (fun x => N x w))
    (inj : ∀ t x, Function.Injective ((J t x).coprod (N x)))
    (W : P → Submodule ℝ E) (hw : ∀ t x v, J t x v ∈ W x) :
    ∃ G : I × P → E →L[ℝ] E, Continuous G ∧ (∀ x, G (0,x) = 1) ∧
      ∀ t x, IsUnit (G (t,x)) ∧
        (∀ v, G (t,x) (J 0 x v) = J t x v) ∧ (∀ w, G (t,x) (N x w) = N x w) ∧
        ∀ z ∈ W x, G (t,x) z ∈ W x := by
  obtain ⟨B,hB⟩ := extensions P J N cj cn inj
  let R (s t : I) (x : P) (g : E →L[ℝ] E) :=
    (∀ v, g (J s x v) = J t x v) ∧ (∀ w, g (N x w) = N x w) ∧ ∀ z ∈ W x, g z ∈ W x
  let A (q : PairTimes P) := 1 + (B q - B ((q.1.1,q.1.1),q.2))
  refine integrate R (fun _ => ⟨fun _ => rfl,fun _ => rfl,fun _ h => h⟩) ?_ A ?_ ?_ ?_
  · intro s t u x a b ha hb
    refine ⟨fun v => (congrArg b (ha.1 v)).trans (hb.1 v),
      fun w => (congrArg b (ha.2.1 w)).trans (hb.2.1 w),fun z h => hb.2.2 _ (ha.2.2 _ h)⟩
  · unfold A; fun_prop
  · intro t x
    simp [A]
  · intro s t x
    have bj (r : I) (v) : B ((s,r),x) (J s x v) = J r x v := by
      simpa using (hB ((s,r),x)).1 v 0
    have bn (r : I) (w) : B ((s,r),x) (N x w) = 0 := by
      simpa using (hB ((s,r),x)).1 0 w
    refine ⟨fun v => ?_,fun w => ?_,fun z h => ?_⟩
    · change J s x v + (B ((s,t),x) (J s x v) - B ((s,s),x) (J s x v)) = _
      rw [bj,bj,add_sub_cancel]
    · change N x w + (B ((s,t),x) (N x w) - B ((s,s),x) (N x w)) = _
      rw [bn,bn,sub_self,add_zero]
    · have bw (r : I) : B ((s,r),x) z ∈ W x := by
        obtain ⟨v,hv⟩ := (hB ((s,r),x)).2 z
        rw [← hv]
        exact hw r x v
      exact (W x).add_mem h ((W x).sub_mem (bw t) (bw s))

end IndexGeometry.TOP08.MiddleImmersion.Motion

namespace IndexGeometry.TOP08.MiddleImmersion
open MiddleSpec TOP05.BordismSpec NormalSpec NormalMapSpec
set_option maxHeartbeats 1800000

private theorem separate {a b c : ℕ} (e : a+b = c) {v v' : V a} {w w' : V b}
    (h : resize e (Fin.append v w) = resize e (Fin.append v' w')) : v = v' ∧ w = w' := by
  subst c
  change Fin.append v w = Fin.append v' w' at h
  constructor
  · ext i
    simpa using congrFun h (Fin.castAdd b i)
  · ext i
    simpa using congrFun h (Fin.natAdd a i)

theorem transport : MiddleSpec.transport := by
  intro k hk X A R S F _ _ r T L H actual stable J cj hj init _
  let := S.closed.1
  have cn (w) : Continuous (fun x => T.tail x w) := by
    have h : Continuous (fun x : S.P =>
        H (1,x) (resize T.size (Fin.append (0 : V (2*k)) w))) :=
      stable.1.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    exact h.congr fun x => by rw [stable.2.2,map_zero,zero_add]
  have sub (t x v) : J t x v ∈ LinearMap.range (L x) := by
    change J t x v ∈ range (L x)
    rw [(actual.2 x).2]
    exact (hj t x).2 (mem_range_self _)
  have hi (t x) : Function.Injective ((J t x).coprod (T.tail x)) := by
    rintro ⟨v,w⟩ ⟨v',w'⟩ eq
    obtain ⟨a,ha⟩ := sub t x v
    obtain ⟨b,hb⟩ := sub t x v'
    change J t x v + T.tail x w = J t x v' + T.tail x w' at eq
    rw [← ha,← hb,← stable.2.2,← stable.2.2] at eq
    obtain ⟨e,d⟩ := separate T.size ((H (1,x)).injective eq)
    exact Prod.ext ((hj t x).1 (ha.symm.trans ((congrArg (L x) e).trans hb))) d
  obtain ⟨G,cg,g0,hg⟩ := Motion.carry S.P J T.tail cj cn hi
    (fun x => LinearMap.range (L x)) sub
  let D (t : I) (x : S.P) := (G (t,x)).toLinearMap.comp (L x)
  let K (t : I) (p : I × S.P) :=
    (H p).trans (Motion.equiv (G (t*p.1,p.2)) (hg _ _).1)
  have cd : Continuous (fun p : I × S.P × V (2*k) => D p.1 p.2.1 p.2.2) :=
    (cg.comp (continuous_fst.prodMk continuous_snd.fst)).clm_apply
      (actual.1.comp continuous_snd)
  refine ⟨D,K,?_,?_,cd,?_,?_⟩
  · funext x
    unfold D
    rw [g0]
    rfl
  · funext p
    apply LinearEquiv.ext
    intro v
    change G (0 * p.1,p.2) (H p v) = _
    rw [zero_mul,g0]
    rfl
  · exact (cg.comp ((continuous_fst.mul continuous_snd.fst.fst).prodMk
      continuous_snd.fst.snd)).clm_apply (stable.1.comp continuous_snd)
  intro t
  refine ⟨⟨cd.comp (continuous_const.prodMk continuous_id),?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro x
    have inj : Function.Injective (D t x) :=
      (Motion.equiv _ (hg t x).1).injective.comp (actual.2 x).1
    have le : LinearMap.range (D t x) ≤ LinearMap.range (L x) := by
      rintro _ ⟨v,rfl⟩
      exact (hg t x).2.2.2 _ ⟨v,rfl⟩
    have eq := Submodule.eq_of_le_of_finrank_le le (by
      rw [LinearMap.finrank_range_of_inj inj,LinearMap.finrank_range_of_inj (actual.2 x).1])
    refine ⟨inj,?_⟩
    rw [← (actual.2 x).2]
    exact congrArg SetLike.coe eq
  · exact (cg.comp ((continuous_const.mul continuous_fst.fst).prodMk
      continuous_fst.snd)).clm_apply stable.1
  · intro x v
    change G (t*0,x) (H (0,x) v) = _
    rw [mul_zero,g0,stable.2.1]
    rfl
  · intro x v w
    change G (t*1,x) (H (1,x) _) = _
    rw [mul_one,stable.2.2,map_add,(hg t x).2.2.1]
    rfl
  · intro x v
    change G (t,x) (L x _) = _
    rw [← init]
    exact (hg t x).2.1 v

end IndexGeometry.TOP08.MiddleImmersion

end

noncomputable section
open Set CategoryTheory P202Specs.Topology P202Specs.SingularChains
open JointTopology.Homotopy HRel.Spec P202Specs.RelativeFundamentalClass
open scoped unitInterval
namespace IndexGeometry.TOP08.MiddleImmersion
open MiddleSpec PDSpec
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open private kIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
variable {Z : Type} [TopologicalSpace Z]

abbrev KA (A : Set Z) := (HCG.forgetK ⁻¹' A : Set (HCG.K Z))

def subK (A : Set Z) [CompactlyGeneratedSpace A] : KA A ≃ₜ A where
  toFun x := ⟨HCG.forgetK x.val,x.property⟩
  invFun x := ⟨HCG.forgetK.symm x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (HCGMaps.forgetContinuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (HCGMaps.liftContinuous continuous_subtype_val).subtype_mk _

theorem relK (A : Set Z) [CompactlyGeneratedSpace A] {j : ℕ}
    (hc : relativeConnected j A) : relativeConnected j (KA A) := by
  obtain ⟨cp,wp⟩ := HCGMaps.weak Z
  let p : C(HCG.K Z,Z) := ⟨_,cp⟩
  have h := mapsTo_preimage p A
  constructor
  · intro z
    obtain ⟨a,⟨l⟩⟩ := hc.1 (p z)
    exact ⟨(subK A).symm a,⟨⟨⟨_,HCGMaps.liftContinuous l.continuous⟩,
      congrArg HCG.forgetK.symm l.source,congrArg HCG.forgetK.symm l.target⟩⟩⟩
  · intro n hn a
    have hw : HPi.Spec.weakEquivalence (HRelWeak.Spec.restriction p h) :=
      P202.Topology.homeomorph_weakHomotopyEquivalence (subK A)
    let := hc.2 n hn (subK A a)
    exact (HRelWeak.comparison p h wp hw a (subK A a) rfl n).1.subsingleton

theorem kInjective (Z : Type) [TopologicalSpace Z] (n : ℕ) :
    Function.Injective ((HDiskClass.Spec.H n).map
      (TopCat.ofHom (⟨HCG.forgetK,HCGMaps.forgetContinuous⟩ : C(HCG.K Z,Z)))) := by
  let f : TopCat.of (HCG.K Z) ⟶ TopCat.of Z :=
    TopCat.ofHom ⟨HCG.forgetK,HCGMaps.forgetContinuous⟩
  have : IsIso (TopCat.toSSet.map f) := kIso HCGMaps.forgetContinuous
  have : IsIso (chainMap ℤ ℤ f) := by
    unfold chainMap chainFunctor
    rw [Functor.comp_map]
    infer_instance
  have : IsIso ((HDiskClass.Spec.H n).map f) := by
    unfold HDiskClass.Spec.H homologyFunctor ordinaryFunctor
    rw [Functor.comp_map,Functor.comp_map]
    infer_instance
  exact (ModuleCat.mono_iff_injective ((HDiskClass.Spec.H n).map f)).mp inferInstance

theorem kernelEmbedding {U : Type} [TopologicalSpace U] [CompactlyGeneratedSpace U]
    [SimplyConnectedSpace U] (i : C(U,Z)) (hi : Topology.IsEmbedding i)
    (j : ℕ) (hc : relativeConnected (j+1) (range i))
    (S : TopCat.{0}) (e : S ≃ₜ (HDiskClass.Spec.disk.{0} (j+1)).sub) :
    ∃ z : Absolute S (j+1), (∀ y : Absolute S (j+1), ∃! m : ℤ, m • z = y) ∧
      ∀ a : Absolute (TopCat.of U) (j+1), degreeOne (TopCat.ofHom i) a 0 →
      ∃ c : Core S U Z i, degreeOne (TopCat.ofHom c.u) z a := by
  let D := range i
  let _ : CompactlyGeneratedSpace D := compactlyGeneratedSpace_of_coinduced
    hi.toHomeomorph.continuous hi.toHomeomorph.isQuotientMap.isCoinducing.eq_coinduced
  let F := hi.toHomeomorph.trans (subK D).symm
  let _ : SimplyConnectedSpace (KA D) := F.symm.toHomotopyEquiv.simplyConnectedSpace
  let Q := boundaryPair (HCG.K Z) (KA D)
  let u := TopCat.isoOfHomeo (X := TopCat.of U) (Y := Q.sub) F
  let p : C(HCG.K Z,Z) := ⟨HCG.forgetK,HCGMaps.forgetContinuous⟩
  let T := HDiskClass.Spec.H.{0} (j+1)
  obtain ⟨v,⟨b,hb⟩,hv⟩ := continuousKernel (KA D) (Classical.arbitrary _) j (relK D hc) S e
  let z := (compareAbsolute S j).symm v
  have hz : compareAbsolute S j z = v := LinearEquiv.apply_symm_apply _ _
  refine ⟨z,?_,?_⟩
  · let E := (compareAbsolute S j).trans b
    have he : E z = 1 := (congrArg b hz).trans hb
    have hm (m : ℤ) : E (m • z) = m := by rw [map_smul,he,smul_eq_mul,mul_one]
    intro y
    exact ⟨E y,E.injective (hm _),fun m h => (hm m).symm.trans (congrArg E h)⟩
  intro a ha
  let w := compareAbsolute (TopCat.of U) j a
  have hh : T.map Q.inclusion (T.map u.hom w) = 0 := by
    apply kInjective Z (j+1)
    change T.map (TopCat.ofHom p) _ = T.map (TopCat.ofHom p) 0
    rw [map_zero]
    have hn : T.map (TopCat.ofHom i) = T.map u.hom ≫ T.map Q.inclusion ≫ T.map (TopCat.ofHom p) := by
      rw [← T.map_comp,← T.map_comp]
      rfl
    refine (congrArg (fun l => l.hom w) hn.symm).trans ?_
    exact ((degreeIff _ _ _).mp ha).trans (compareAbsolute (TopCat.of Z) j).map_zero
  obtain ⟨c,hc⟩ := hv _ hh
  let d : Core S U Z i := ⟨u.inv.hom.comp c.u,p.comp c.disk,
    fun x y => congrArg p (c.centre x y),fun x => by
      exact (congrArg p (c.rim x)).trans
        (congrArg (fun a : KA D => p a.val) (F.apply_symm_apply (c.u x))).symm⟩
  refine ⟨d,(degreeIff _ _ _).mpr ?_⟩
  rw [hz]
  change T.map (TopCat.ofHom c.u ≫ u.inv) v = w
  rw [T.map_comp,ModuleCat.comp_apply,hc]
  exact (T.mapIso u).hom_inv_id_apply w

open scoped Topology
theorem generatedCover {U : Type} [TopologicalSpace U] [T2Space U] [LocallyCompactSpace U]
    {p : Z → U} (hp : IsCoveringMap p) : CompactlyGeneratedSpace Z := by
  apply uCompactlyGeneratedSpace_of_isOpen
  intro s hs
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨V,hv,he⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp hp.isLocalHomeomorph z
  let _ : T2Space V := he.isEmbedding.t2Space
  let _ : LocallyCompactSpace V := he.locallyCompactSpace
  have h : IsOpen ((Subtype.val : V → Z) ⁻¹' s) :=
    UCompactlyGeneratedSpace.isOpen fun S g =>
      hs S ⟨_,continuous_subtype_val.comp g.continuous⟩
  let v : V := ⟨z,mem_of_mem_nhds hv⟩
  have hm : s ∈ Filter.map (Subtype.val : V → Z) (𝓝 v) := h.mem_nhds (show v.val ∈ s from hz)
  rwa [map_nhds_subtype_val,nhdsWithin_eq_nhds.mpr hv] at hm

open C1_4.Spec
theorem inclBij {A : Set Z} (x : A) {j : ℕ} (hj : 2 ≤ j)
    (hc : relativeConnected j A) : Function.Bijective (incl x).induced := by
  have h : Function.Bijective (higherInduced 0 (incl x)) := by
    constructor
    · apply (injective_iff_map_eq_one _).mpr
      intro b hb
      obtain ⟨r,rfl⟩ := (C1_4.atSubspace b).mpr hb
      rw [(hc.2 1 hj x).elim r (constantClass 1 A x)]
      rfl
    · intro b
      exact ((C1_4.exactGroups Z A x 0).2.1 _ C1_2.incFormula b).mpr
        ((hc.2 0 (by omega) x).elim _ _)
  apply ((higherPiOneEquiv x).bijective.of_comp_iff _).mp
  have sq : (incl x).induced ∘ higherPiOneEquiv x =
      higherPiOneEquiv x.val ∘ higherInduced 0 (incl x) :=
    funext fun a => (P202.Topology.higherPiOneNaturality _ _ _ _ (incl x) a).symm
  rw [sq]
  exact (higherPiOneEquiv _).bijective.comp h

end IndexGeometry.TOP08.MiddleImmersion
end

noncomputable section
open Set Filter SmoothManifolds.ModelData SmoothManifolds.SphereTorusData
open SmoothManifolds.SphereTorus
open scoped Manifold ContDiff Topology
namespace IndexGeometry.TOP08.MiddleImmersion.Model
open GEO12 TOP05.BordismSpec
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def eucl (n : ℕ) : ModelWithCorners ℝ (Euclidean n) (ModelSpace n .euclidean) :=
  let p : PartialEquiv (ModelSpace n .euclidean) (Euclidean n) :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x,trivial⟩
      source := univ
      target := univ
      map_source' := fun _ _ => trivial
      map_target' := fun _ _ => trivial
      left_inv' := fun _ _ => rfl
      right_inv' := fun _ _ => rfl }
  ModelWithCorners.ofConvexRange p rfl convex_univ continuous_subtype_val
    (continuous_id.subtype_mk _) (by rw [interior_univ]; exact univ_nonempty)

def model (n : ℕ) : Manifold := TOP05.Collars.fromAtlas (eucl n) (fun _ => rfl)
  (hemisphereAtlas n) (hemisphereAtlas_isContDiffAtlas n)

theorem full (n : ℕ) : range (model n).model = univ :=
  eq_univ_of_forall fun x => ⟨⟨x,trivial⟩,rfl⟩

def incl (n : ℕ) (x : model n) : V (n+1) := (x : Sphere n).val

theorem germ (n : ℕ) (x : model n) :
    ∃ (i : Fin (n+1)) (s : Bool),
      squareSum (n := n) (extChartAt (model n).model x x) < 1 ∧
      writtenInExtChartAt (model n).model 𝓘(ℝ,V (n+1)) x (incl n)
        =ᶠ[𝓝 (extChartAt (model n).model x x)] insertRoot i s := by
  let M := model n
  let c := chartAt (ModelSpace M.dim M.kind) x
  have hc : c ∈ hemisphereAtlas n := chart_mem_atlas (ModelSpace M.dim M.kind) x
  obtain ⟨i,s,hs⟩ := hc
  have hx : x ∈ c.source := mem_chart_source _ _
  refine ⟨i,s,?_,?_⟩
  · have h := c.map_source hx
    rw [hs.2.1] at h
    exact h
  · rw [← nhdsWithin_univ,← full n,← map_extChartAt_nhds]
    apply eventually_map.mpr
    filter_upwards [extChartAt_source_mem_nhds («I» := M.model) x] with y hy
    unfold writtenInExtChartAt
    simp only [Function.comp_apply,extChartAt_model_space_eq_id,
      (extChartAt (model n).model x).left_inv hy]
    change (y : Sphere n).val = insertRoot i s (c y).val
    rw [extChartAt_source] at hy
    rw [← hs.2.2.2 (c y) (c.map_source hy),c.left_inv hy]

theorem insertImm {n : ℕ} (i : Fin (n+1)) (s : Bool) (x : Euclidean n)
    (hx : squareSum x < 1) :
    ContDiffAt ℝ ∞ (insertRoot i s) x ∧ Function.Injective (fderiv ℝ (insertRoot i s) x) := by
  have ht : ContDiffAt ℝ ∞ (insertRoot i s) x :=
    (contDiffOn_insertRoot i s).contDiffAt
      ((isOpen_lt (continuous_squareSum n) continuous_const).mem_nhds hx)
  refine ⟨ht,?_⟩
  have d : DifferentiableAt ℝ (omitCoordinate i) (insertRoot i s x) :=
    differentiableAt_pi.mpr fun j => differentiableAt_apply _ _
  have he := fderiv_comp x d (ht.differentiableAt (by simp))
  have eq : omitCoordinate i ∘ insertRoot i s = id := funext (omit_insertRoot i s)
  rw [eq,fderiv_id] at he
  exact Function.Injective.of_comp (f := fderiv ℝ (omitCoordinate i) (insertRoot i s x))
    (show Function.Injective ((fderiv ℝ (omitCoordinate i) (insertRoot i s x)).comp
      (fderiv ℝ (insertRoot i s) x)) by rw [← he]; exact Function.injective_id)

theorem embedded (n : ℕ) : Embedded (model n) (incl n) := by
  have sm : ContMDiff (model n).model 𝓘(ℝ,V (n+1)) ∞ (incl n) := by
    intro x
    obtain ⟨i,s,h,e⟩ := germ n x
    apply contMDiffAt_iff.mpr
    exact ⟨continuous_subtype_val.continuousAt,
      ((insertImm i s _ h).1.congr_of_eventuallyEq e).contDiffWithinAt⟩
  refine ⟨sm,Topology.IsEmbedding.subtypeVal,fun x => ?_⟩
  obtain ⟨i,s,h,e⟩ := germ n x
  rw [mfderiv,ite_eq_left (sm.mdifferentiable (by simp) x),full,fderivWithin_univ,e.fderiv_eq]
  exact (insertImm i s _ h).2

theorem empty (n : ℕ) : (model n).model.boundary (model n) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x
  change ¬ (model n).model.IsBoundaryPoint x
  rw [← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    ModelWithCorners.isInteriorPoint_iff,mem_interior_iff_mem_nhds]
  have h := extChartAt_target_mem_nhdsWithin («I» := (model n).model) x
  rwa [full,nhdsWithin_univ] at h

open JointTopology.Homotopy HMarkedDisk.Spec
def round (n : ℕ) : (model n) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).toHomeomorph
  refine Homeomorph.symm (Homeomorph.subtype (p := fun x => x ∈ Metric.sphere 0 1)
    (q := fun x => squareSum x = 1) e ?_)
  intro x
  rw [Metric.mem_sphere,dist_zero_right]
  change ‖x‖ = 1 ↔ ∑ i, (x.ofLp i)^2 = 1
  rw [← EuclideanSpace.real_norm_sq_eq]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

def boundaryEquiv (n : ℕ) : (model n) ≃ₜ (HDiskClass.Spec.disk.{0} n).sub := by
  let d := (HMarkedDisk.charts n).choose
  let e : ULift.{0} (Box n) ≃ₜ D n := Homeomorph.ulift.trans d
  let a : (HDiskClass.Spec.disk.{0} n).sub ≃ₜ ↥(rim n) :=
    Homeomorph.subtype (p := fun z : ULift.{0} (Box n) => z.down ∈ HRel.Spec.J n ∪ HRel.Spec.T n)
      (q := fun z => z ∈ rim n) e fun z => ((HMarkedDisk.charts n).choose_spec z.down).symm
  refine (round n).trans (Homeomorph.trans ?_ a.symm)
  exact {
    toFun := fun x => ⟨⟨x.val,Metric.sphere_subset_closedBall x.property⟩,x.property⟩
    invFun := fun x => ⟨x.val.val,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

theorem closed (n : ℕ) : GEO12.Closed (model n) := by
  let := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
  exact ⟨(round n).symm.compactSpace,empty n⟩

theorem image (n : ℕ) : range (incl n) = {v | ∑ i, v i * v i = 1} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (show ∑ i, (y : Sphere n).val i * (y : Sphere n).val i = 1 by
      simpa only [squareSum,pow_two] using (y : Sphere n).property)
  · intro h
    exact ⟨(⟨x,by simpa only [squareSum,pow_two,Set.mem_ofPred_eq] using h⟩ : Sphere n),rfl⟩

end IndexGeometry.TOP08.MiddleImmersion.Model
end

noncomputable section
open Set CategoryTheory P202Specs.Topology P202.Topology P202.Topology.MappingCylinder
open JointTopology.Homotopy HRel.Spec P202Specs.RelativeFundamentalClass
namespace IndexGeometry.TOP08.MiddleImmersion
open MiddleSpec PDSpec CoveringSpec
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {M : GEO12.Manifold} [CompactSpace M] [ConnectedSpace M]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace Y]
  (f : C(M,X)) (p : C(Y,X))

omit [CompactSpace M] in
theorem surj {k : ℕ} (hc : relativeConnected k (range (bottom f)))
    (hp : IsCoveringMap p) : Function.Surjective p := by
  let := (Covering.manifold M.model M).2.1
  let := (bottom_closedEmbedding f).isEmbedding.toHomeomorph.pathConnectedSpace
  intro x
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨a,ha⟩ := hc.1 (top f (p y))
  obtain ⟨b,hb⟩ := hc.1 (top f x)
  have h := (ha.trans (((PathConnectedSpace.joined a b).map continuous_subtype_val).trans hb.symm)).map (retract f).continuous
  obtain ⟨γ⟩ := h
  exact ⟨_,(congrFun (hp.liftPath_lifts γ.toContinuousMap y γ.source) 1).trans γ.target⟩

def liftedBottom : C(Pull f p,Pull (retract f) p) :=
  ⟨fun z => ⟨(bottom f z.val.1,z.val.2),(retract_bottom f z.val.1).trans z.property⟩,
    (((bottom f).continuous.comp (first f p).continuous).prodMk (second f p).continuous).subtype_mk _⟩

theorem liftProperties {k : ℕ} (hk : 3 ≤ k) (hc : relativeConnected k (range (bottom f)))
    (hp : IsCoveringMap p) :
    Topology.IsEmbedding (liftedBottom f p) ∧ SimplyConnectedSpace (Pull f p) ∧
    CompactlyGeneratedSpace (Pull f p) ∧ relativeConnected k (range (liftedBottom f p)) ∧
    ∃ F : ContinuousMap.HomotopyEquiv (Pull (retract f) p) Y, ∀ z, F z = z.val.2 := by
  have hp' := (coveringBridge _ _ p).mpr ⟨hp,surj f p hc hp⟩
  obtain ⟨hq,F,hF⟩ := Covering.transport (retractEquivalence f) p hp'
  let E := Pull (retract f) p
  let q : C(E,MappingCylinder.Space f) := ⟨fun z => z.val.1,continuous_fst.comp continuous_subtype_val⟩
  let A := range (bottom f)
  let := (Covering.manifold M.model M).2.1
  let := (bottom_closedEmbedding f).isEmbedding.toHomeomorph.pathConnectedSpace
  let : SimplyConnectedSpace E := F.simplyConnectedSpace
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  let : SimplyConnectedSpace (q ⁻¹' A : Set E) :=
    (Covering.restriction q hq A a (inclBij a (by omega) hc)).2
  have he : range (liftedBottom f p) = q ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w.val.1,rfl⟩
    · rintro ⟨m,hm⟩
      change bottom f m = z.val.1 at hm
      have hz := (congrArg (retract f) hm).trans z.property
      rw [retract_bottom] at hz
      exact ⟨⟨(m,z.val.2),hz⟩,Subtype.ext (Prod.ext hm rfl)⟩
  have hi : Topology.IsEmbedding (liftedBottom f p) :=
    Topology.IsEmbedding.of_comp (liftedBottom f p).continuous continuous_subtype_val
      (((bottom_closedEmbedding f).isEmbedding.prodMap Topology.IsEmbedding.id).comp
        Topology.IsEmbedding.subtypeVal)
  let : SimplyConnectedSpace (range (liftedBottom f p)) := by rw [he]; infer_instance
  refine ⟨hi,hi.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace,
    generatedCover (covering_to_library (Covering.pullCovering f hp')),?_,F,hF⟩
  rw [he]
  obtain ⟨w⟩ := (inferInstance : Nonempty (q ⁻¹' A : Set E))
  refine ⟨fun z => ⟨w,PathConnectedSpace.joined z w.val⟩,fun j hj b => ?_⟩
  let := hc.2 j hj ⟨q b.val,b.property⟩
  exact (KernelGenerators.relativeLift (p := q) (covering_to_library hq) b j).1.subsingleton

omit [SimplyConnectedSpace Y] in
theorem kernelOfEquiv {U Z : Type} [TopologicalSpace U] [TopologicalSpace Z]
    (i : C(U,Z)) (g : C(U,Y)) (F : ContinuousMap.HomotopyEquiv Z Y)
    (h : ∀ x, F (i x) = g x) {j : ℕ} (a : Absolute (TopCat.of U) (j+1))
    (ha : degreeOne (TopCat.ofHom g) a 0) : degreeOne (TopCat.ofHom i) a 0 := by
  let T := HDiskClass.Spec.H.{0} (j+1)
  let t := TopCat.ofHom F.toFun
  obtain ⟨l⟩ := F.left_inv
  obtain ⟨r⟩ := F.right_inv
  have : IsIso (T.map t) := (P202.PrismHomotopy.equivalence ℤ ℤ t
    (TopCat.ofHom F.invFun) l r _).1
  apply (degreeIff _ _ _).mpr
  apply (ModuleCat.mono_iff_injective (T.map t)).mp inferInstance
  rw [(compareAbsolute (TopCat.of Z) j).map_zero,map_zero]
  have he : TopCat.ofHom g = TopCat.ofHom i ≫ t :=
    TopCat.hom_ext (ContinuousMap.ext fun x => (h x).symm)
  have hn := (degreeIff _ _ _).mp ha
  rw [he,Functor.map_comp,ModuleCat.comp_apply,(compareAbsolute (TopCat.of Y) j).map_zero] at hn
  exact hn

theorem represent : MiddleSpec.represent := by
  intro k hk X _ A R _ hc Y _ _ p hp U g n a ha
  let := R.compact
  cases k with
  | zero => omega
  | succ j =>
    obtain ⟨hi,hs,hcg,hr,F,hF⟩ := liftProperties R.f p hk hc hp
    obtain ⟨z,hz,h⟩ := kernelEmbedding _ hi j hr (TopCat.of (Model.model (j+1)))
      (Model.boundaryEquiv (j+1))
    let S : MiddleSpec.Sphere (j+1) :=
      ⟨Model.model _,rfl,Model.closed _,Model.incl _,Model.embedded _,Model.image _,z,hz⟩
    choose c hdeg using fun l => h (a l)
      (kernelOfEquiv _ g F (fun x => hF _) _ (ha l))
    let d : Fin n → Core S.P U Y g := fun l =>
      ⟨(c l).u,F.toFun.comp (c l).disk,fun x y => congrArg F ((c l).centre x y),
        fun x => (congrArg F ((c l).rim x)).trans (hF _)⟩
    exact ⟨S,positionCores R.f p hk R.dim hp S a d hdeg⟩

end IndexGeometry.TOP08.MiddleImmersion
end

noncomputable section
open Filter Set ContinuousLinearMap
open scoped Topology unitInterval
namespace IndexGeometry.TOP08.MiddleImmersion.Motion
variable {B E D : Type} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
set_option maxHeartbeats 500000

/-- Lift a homotopy of injective tail columns by ambient automorphisms.
The lift stays at the identity over every stationary parameter. -/
theorem liftTail [CompactSpace B] [T2Space B] (a : I × B → D →L[ℝ] E)
    (ca : Continuous a) (hi : ∀ p, Function.Injective (a p)) :
    ∃ G : I × B → E →L[ℝ] E, Continuous G ∧ (∀ x, G (0,x) = 1) ∧
      ∀ t x, IsUnit (G (t,x)) ∧ (∀ w, G (t,x) (a (0,x) w) = a (t,x) w) ∧
        ((∀ s, a (s,x) = a (0,x)) → G (t,x) = 1) := by
  let T (p : I × B) := {b : E →L[ℝ] D | ∀ w, b (a p w) = w}
  have cv (p) : Convex ℝ (T p) := by
    intro b hb c hc u v _ _ huv w
    simp only [add_apply,smul_apply,hb w,hc w,← add_smul,huv,one_smul]
  have ex : ∃ L : C(I × B,E →L[ℝ] D), ∀ p, L p ∈ T p := by
    apply exists_continuous_forall_mem_convex_of_local cv
    intro p
    obtain ⟨W,hw,_,r,cr,hr⟩ := localRetraction a ca.continuousOn p univ_mem (hi p)
    exact ⟨W,hw,r,cr,hr⟩
  obtain ⟨L,hL⟩ := ex
  let R (s t : I) (x : B) (g : E →L[ℝ] E) :=
    (∀ v, g (a (s,x) v) = a (t,x) v) ∧ ((∀ u, a (u,x) = a (0,x)) → g = 1)
  let A (q : (I × I) × B) :=
    1 + (a (q.1.2,q.2) - a (q.1.1,q.2)).comp (L (q.1.1,q.2))
  refine integrate R (fun _ => ⟨fun _ => rfl,fun _ => rfl⟩) ?_ A ?_ ?_ ?_
  · intro s t u x b c hb hc
    refine ⟨fun w => (congrArg c (hb.1 w)).trans (hc.1 w),fun h => ?_⟩
    rw [hb.2 h,hc.2 h]; rfl
  · unfold A; fun_prop
  · intro t x
    simp [A]
  · intro s t x
    constructor
    · intro v
      simp only [A,add_apply,comp_apply,hL (s,x) v,sub_apply]
      exact add_sub_cancel _ _
    · intro h
      simp [A,h t,h s]


/-- Extend a prescribed full frame from a strong deformation retract,
with specified independent last columns on the entire space. -/
theorem relativeFrame [CompactSpace B] [T2Space B] (A : Set B)
    (r : C(I × B,B)) (r0 : ∀ x, r (0,x) ∈ A) (r1 : ∀ x, r (1,x) = x)
    (fix : ∀ t x, x ∈ A → r (t,x) = x)
    (tail : C(B,D →L[ℝ] E)) (hi : ∀ x, Function.Injective (tail x))
    (j : D →ₗ[ℝ] E) (H : A → E ≃ₗ[ℝ] E)
    (ch : Continuous (fun p : A × E => H p.1 p.2))
    (agree : ∀ x w, H x (j w) = tail x.val w) :
    ∃ K : B → E ≃ₗ[ℝ] E, Continuous (fun p : B × E => K p.1 p.2) ∧
      (∀ x w, K x (j w) = tail x w) ∧ ∀ x : A, K x.val = H x := by
  let a := tail.comp r
  obtain ⟨G,cg,_,hg⟩ := liftTail a a.continuous (fun p => hi (r p))
  let b : C(B,A) := ⟨fun x => ⟨r (0,x),r0 x⟩,
    (r.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨fun x => (H (b x)).trans (equiv (G (1,x)) (hg 1 x).1),?_,?_,?_⟩
  · exact (cg.comp (continuous_const.prodMk continuous_fst)).clm_apply
      (ch.comp ((b.continuous.comp continuous_fst).prodMk continuous_snd))
  · intro x w
    change G (1,x) (H (b x) (j w)) = _
    rw [agree]
    exact ((hg 1 x).2.1 w).trans (congrArg (fun z => tail z w) (r1 x))
  · intro x
    have hx : b x.val = x := Subtype.ext (fix 0 x.val x.property)
    have hh : G (1,x.val) = 1 := (hg 1 x.val).2.2 fun s =>
      congrArg tail ((fix s x.val x.property).trans (fix 0 x.val x.property).symm)
    apply LinearEquiv.ext
    intro v
    change G (1,x.val) (H (b x.val) v) = H x v
    rw [hx,hh]
    rfl

end IndexGeometry.TOP08.MiddleImmersion.Motion
end

noncomputable section
open Set Module Metric
namespace IndexGeometry.TOP08.MiddleImmersion.Extension
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An arbitrarily small translation of each column suffices. The bad choices
for the next translation lie in an image of dimension at most dim D + r - 1. -/
theorem perturb {r : ℕ} (f : D → Fin r → E) (hf : Differentiable ℝ f)
    (hd : finrank ℝ D + r ≤ finrank ℝ E) {ε : ℝ} (he : 0 < ε) :
    ∃ c : Fin r → E, (∀ i, ‖c i‖ < ε) ∧ ∀ x, LinearIndependent ℝ (f x + c) := by
  induction r with
  | zero => exact ⟨0,fun i => Fin.elim0 i,fun _ => linearIndependent_empty_type⟩
  | succ r ih =>
    let g (x : D) (i : Fin r) := f x i.succ
    have hg : Differentiable ℝ g := differentiable_pi.mpr fun i =>
      (differentiable_pi.mp hf i.succ)
    obtain ⟨c,hc,h⟩ := ih g hg (by omega)
    let b (z : D × (Fin r → ℝ)) := (∑ i, z.2 i • (g z.1 i + c i)) - f z.1 0
    have hb : Differentiable ℝ b := by
      have h1 := differentiable_pi.mp hf 0
      have h2 := differentiable_pi.mp hg
      unfold b
      exact (Differentiable.fun_sum fun i _ =>
        (show Differentiable ℝ (fun z : D × (Fin r → ℝ) => z.2 i) by fun_prop).smul
          (((h2 i).comp differentiable_fst).add_const _)).sub (h1.comp differentiable_fst)
    obtain ⟨v,hv,hdist⟩ := (hb.dense_compl_range_of_finrank_lt_finrank (by
      rw [Module.finrank_prod,finrank_pi,Fintype.card_fin]; omega)).exists_dist_lt 0 he
    refine ⟨Fin.cons v c,?_,fun x => ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hdist
      | succ i => simpa using hc i
    have eq : f x + (Fin.cons v c : Fin (r+1) → E) =
        Fin.cons (f x 0 + v) (g x + c) := by
      funext i
      cases i using Fin.cases <;> simp [g]
    rw [eq,linearIndependent_finCons]
    refine ⟨h x,fun hm => ?_⟩
    obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
    apply hv
    refine ⟨(x,w),?_⟩
    change (∑ i, w i • (g x + c) i) - f x 0 = v
    rw [hw,add_sub_cancel_left]

theorem extend {B : Type} [TopologicalSpace B] [CompactSpace B]
    {A : Set B} (hA : IsClosed A) (e : B → D) (he : Topology.IsEmbedding e)
    {r : ℕ} [TietzeExtension.{0,0} (Fin r → E)] (f : C(A,Fin r → E))
    (hi : ∀ x, LinearIndependent ℝ (f x)) (hd : finrank ℝ D + r ≤ finrank ℝ E) :
    ∃ g : C(B,Fin r → E), (∀ x, LinearIndependent ℝ (g x)) ∧ ∀ x : A, g x.val = f x := by
  let _ := he.t2Space
  let _ := isCompact_iff_compactSpace.mp hA.isCompact
  let j : A → D := fun x => e x.val
  have hj : Topology.IsClosedEmbedding j := (he.continuous.comp continuous_subtype_val).isClosedEmbedding (he.injective.comp Subtype.val_injective)
  obtain ⟨F,hF⟩ := f.exists_extension' hj
  let U := {p : B × (Fin r → E) | LinearIndependent ℝ (F (e p.1) + p.2)}
  have ho : IsOpen U := isOpen_setOfPred_linearIndependent.preimage
    ((F.continuous.comp (he.continuous.comp continuous_fst)).add continuous_snd)
  have eq (x : A) : F (e x.val) = f x := congrFun hF x
  obtain ⟨V,W,hv,hw,ha,hz,hs⟩ := generalized_tube_lemma hA.isCompact
    (isCompact_singleton (x := (0 : Fin r → E))) ho (by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      change y = 0 at hy
      change LinearIndependent ℝ (F (e x) + y)
      rw [hy,add_zero,eq ⟨x,hx⟩]
      exact hi _)
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hw 0 (hz rfl)
  have hp : 0 < δ/2 := by positivity
  obtain ⟨G,hg,hh,_⟩ := F.continuous.exists_contDiff_approx 1
    (ε := fun _ => δ/2) continuous_const (fun _ => hp)
  obtain ⟨c,hc,hl⟩ := perturb G (hg.differentiable (by simp)) hd hp
  obtain ⟨u,u0,u1,hu⟩ := exists_continuous_zero_one_of_isClosed hA hv.isClosed_compl
    (Set.disjoint_left.mpr fun x hx h => h (ha hx))
  let d (x : B) := G (e x) + c - F (e x)
  have cd : Continuous d := ((hg.continuous.comp he.continuous).add continuous_const).sub
    (F.continuous.comp he.continuous)
  refine ⟨⟨fun x => F (e x) + u x • d x,(F.continuous.comp he.continuous).add
    (u.continuous.smul cd)⟩,fun x => ?_,fun x => ?_⟩
  · change LinearIndependent ℝ (F (e x) + u x • d x)
    by_cases hx : x ∈ V
    · apply hs (show (x,u x • d x) ∈ V ×ˢ W from ⟨hx,hball ?_⟩)
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hu x).1]
      apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hu x).2)
      have h := dist_triangle (G (e x) + c) (G (e x)) (F (e x))
      rw [dist_eq_norm (G (e x) + c) (G (e x)),add_sub_cancel_left] at h
      have cn : ‖c‖ < δ/2 := by
        rw [← dist_zero_right,dist_pi_lt_iff hp]
        simpa using hc
      exact lt_of_le_of_lt (by simpa [d,dist_eq_norm] using h)
        (show ‖c‖ + ‖G (e x) - F (e x)‖ < δ by
          have := hh (e x); rw [dist_eq_norm] at this; linarith)
    · have h : u x = 1 := u1 hx
      rw [h,one_smul]
      simpa [d,add_sub_cancel] using hl (e x)
  · change F (e x.val) + u x.val • d x.val = f x
    rw [show u x.val = 0 from u0 x.property,zero_smul,add_zero,eq]

open scoped unitInterval
abbrev Vec (n : ℕ) := Fin n → ℝ
theorem extendMap {B : Type} [TopologicalSpace B] [CompactSpace B]
    {A : Set B} (hA : IsClosed A) (e : B → D) (he : Topology.IsEmbedding e)
    {r n : ℕ} (f : C(A,Vec r →L[ℝ] Vec n))
    (hi : ∀ x, Function.Injective (f x)) (hd : finrank ℝ D + r ≤ n) :
    ∃ g : C(B,Vec r →L[ℝ] Vec n), (∀ x, Function.Injective (g x)) ∧ ∀ x : A, g x.val = f x := by
  let b := Pi.basisFun ℝ (Fin r)
  let a : C(A,Fin r → Vec n) :=
    ⟨fun x i => f x (b i),continuous_pi fun i => f.continuous.clm_apply continuous_const⟩
  have ha (x) : LinearIndependent ℝ (a x) :=
    b.linearIndependent.map' (f x).toLinearMap (LinearMap.ker_eq_bot.mpr (hi x))
  obtain ⟨g,hg,h⟩ := extend hA e he a ha (by simpa [Vec] using hd)
  let G (x) := (b.constr ℝ (g x)).toContinuousLinearMap
  have eval (x i) : G x (b i) = g x i := b.constr_basis ℝ _ _
  have cg : Continuous G := by
    apply continuous_clm_apply.mpr
    intro v
    have eq : (fun x => G x v) = fun x => ∑ i, b.repr v i • g x i := by
      funext x
      conv => lhs; arg 2; rw [← b.sum_repr v]
      simp only [map_sum,map_smul,eval]
    rw [eq]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp g.continuous).const_smul (b.repr v i)
  refine ⟨⟨G,cg⟩,fun x => ?_,fun x => ?_⟩
  · exact b.injective_constr_of_linearIndependent (hg x)
  · have eq : (G x.val).toLinearMap = (f x).toLinearMap :=
      b.ext fun i => (eval _ _).trans (congrFun (h x) i)
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun eq v


variable {P : Type} [TopologicalSpace P]

def horn (Z : Set P) : Set (I × P) := {p | p.1 = 0 ∨ p.2 ∈ Z}
def ends (P : Type) : Set (I × P) := {p | p.1 = 0 ∨ p.1 = 1}

theorem hornClosed {Z : Set P} (hZ : IsClosed Z) : IsClosed (horn Z) :=
  (isClosed_eq continuous_fst continuous_const).union (hZ.preimage continuous_snd)

theorem endsClosed (P : Type) [TopologicalSpace P] : IsClosed (ends P) :=
  (isClosed_eq continuous_fst continuous_const).union (isClosed_eq continuous_fst continuous_const)

def Retracts (Z : Set P) : Prop :=
  ∃ r : C(I × (I × P),I × P), (∀ x, r (0,x) ∈ horn Z) ∧ (∀ x, r (1,x) = x) ∧
    ∀ t x, x ∈ horn Z → r (t,x) = x

theorem bottom (P : Type) [TopologicalSpace P] : Retracts (∅ : Set P) := by
  refine ⟨⟨fun z => (z.1 * z.2.1,z.2.2),by fun_prop⟩,fun x => Or.inl (zero_mul _),?_,?_⟩
  · rintro ⟨u,x⟩
    exact Prod.ext (one_mul u) rfl
  · rintro t ⟨u,x⟩ (hu|h)
    · change u = 0 at hu
      subst u
      exact Prod.ext (mul_zero _) rfl
    · exact h.elim

def clamp := projIcc (0:ℝ) 1 zero_le_one
def side (y : ℝ) : I × I := (clamp (max (-y) (y-1)),clamp y)
def spread (s t : I) : ℝ := t.val + s.val * (2*t.val-1)

theorem fixed (s t : I) (h : s = 0 ∨ t = 0 ∨ t = 1) : side (spread s t) = (s,t) := by
  have cl (x : I) : clamp x.val = x := projIcc_of_mem _ x.property
  rcases h with rfl|rfl|rfl
  · simp only [spread,show (0 : I).val = 0 from rfl,zero_mul,add_zero,side,cl]
    exact Prod.ext (projIcc_eq_zero.mpr (max_le (neg_nonpos.mpr t.property.1)
      (sub_nonpos.mpr t.property.2))) rfl
  · have hs : spread s 0 = -s.val := by simp [spread]
    rw [hs,side,neg_neg,max_eq_left (by linarith [s.property.1]),cl]
    exact Prod.ext rfl (projIcc_eq_zero.mpr (neg_nonpos.mpr s.property.1))
  · have hs : spread s 1 = 1 + s.val := by simp [spread]; ring
    rw [hs,side,add_sub_cancel_left,max_eq_right (by linarith [s.property.1]),cl]
    exact Prod.ext rfl (projIcc_eq_one.mpr (by linarith [s.property.1]))

theorem square (P : Type) [TopologicalSpace P] : Retracts (ends P) := by
  let q (z : I × I × P) := side (spread z.1 z.2.1)
  have cq : Continuous q := by unfold q side spread clamp; fun_prop
  let r (p : I × I × I × P) :=
    (Icc.convexComb (q p.2).1 p.2.1 p.1,Icc.convexComb (q p.2).2 p.2.2.1 p.1,p.2.2.2)
  have cr : Continuous r := by
    unfold r
    exact (Icc.continuous_convexComb_prod.comp
      ((cq.comp continuous_snd).fst.prodMk (continuous_snd.fst.prodMk continuous_fst))).prodMk
      ((Icc.continuous_convexComb_prod.comp
      ((cq.comp continuous_snd).snd.prodMk (continuous_snd.snd.fst.prodMk continuous_fst))).prodMk
      continuous_snd.snd.snd)
  refine ⟨⟨r,cr⟩,?_,?_,?_⟩
  · intro x
    change r (0,x) ∈ horn (ends P)
    simp only [r,Icc.convexComb_zero]
    let y := spread x.1 x.2.1
    change clamp (max (-y) (y-1)) = 0 ∨ clamp y = 0 ∨ clamp y = 1
    simp only [clamp,projIcc_eq_zero,projIcc_eq_one,max_le_iff]
    rcases le_total y 0 with h|h
    · exact Or.inr (Or.inl h)
    rcases le_total 1 y with g|g
    · exact Or.inr (Or.inr g)
    exact Or.inl ⟨neg_nonpos.mpr h,sub_nonpos.mpr g⟩
  · intro x
    change r (1,x) = x
    simp [r]
  · rintro t ⟨s,u,x⟩ h
    change r (t,s,u,x) = _
    have e : q (s,u,x) = (s,u) := fixed s u h
    simp [r,e]

end IndexGeometry.TOP08.MiddleImmersion.Extension
end

noncomputable section
open Set
open scoped unitInterval
namespace IndexGeometry.TOP08.MiddleImmersion.Extension
open TOP05.BordismSpec
variable {B D : Type} [TopologicalSpace B] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] {r n : ℕ}

def asOp (g : V n ≃ₗ[ℝ] V n) : V n →L[ℝ] V n :=
  g.toLinearMap.toContinuousLinearMap

/-- Extend full frames from the bottom and the prescribed sides. On the top
face only their last columns are specified. -/
theorem completeFrame [CompactSpace B] [T2Space B] {Z : Set B} (hZ : IsClosed Z)
    (ret : Retracts Z) (e : I × B → D) (he : Topology.IsEmbedding e)
    (hd : Module.finrank ℝ D + r ≤ n)
    (j : V r →ₗ[ℝ] V n) (hj : Function.Injective j)
    (N : B → V r →L[ℝ] V n) (cn : Continuous N) (hn : ∀ x, Function.Injective (N x))
    (H : I × B → V n ≃ₗ[ℝ] V n) (ch : ContinuousOn (fun p => asOp (H p)) (horn Z))
    (agree : ∀ x ∈ Z, ∀ w, H (1,x) (j w) = N x w) :
    ∃ K : I × B → V n ≃ₗ[ℝ] V n, Continuous (fun p : (I × B) × V n => K p.1 p.2) ∧
      (∀ x w, K (1,x) (j w) = N x w) ∧ ∀ p ∈ horn Z, K p = H p := by
  classical
  let top : Set (I × B) := {p | p.1 = 1}
  have ctop : IsClosed top := isClosed_eq continuous_fst continuous_const
  let A := horn Z ∪ top
  have hA : IsClosed A := (hornClosed hZ).union ctop
  let a (p : I × B) := if p.1 = 1 then N p.2 else (asOp (H p)).comp j.toContinuousLinearMap
  have up (x : B) : a (1,x) = N x := ite_eq_left rfl
  have side (p) (hp : p ∈ horn Z) : a p = (asOp (H p)).comp j.toContinuousLinearMap := by
    obtain ⟨s,x⟩ := p
    by_cases h : s = 1
    · subst s
      rw [up]
      exact ContinuousLinearMap.ext fun w => (agree x (hp.resolve_left one_ne_zero) w).symm
    · exact ite_eq_right h
  have ca : ContinuousOn a A := by
    apply ContinuousOn.union_of_isClosed _ _ (hornClosed hZ) ctop
    · exact (ch.clm_comp continuousOn_const).congr side
    · exact (cn.comp continuous_snd).continuousOn.congr fun p hp => ite_eq_left hp
  have ha (p : A) : Function.Injective (a p.val) := by
    unfold a
    split
    · exact hn _
    · exact (H p.val).injective.comp hj
  obtain ⟨g,hg,h⟩ := extendMap hA e he ⟨_,ca.domRestrict⟩ ha hd
  obtain ⟨ρ,h0,h1,hfix⟩ := ret
  obtain ⟨K,ck,tail,fixed⟩ := Motion.relativeFrame (horn Z) ρ h0 h1 hfix g hg j
    (fun p => H p.val) ((ch.domRestrict.comp continuous_fst).clm_apply continuous_snd)
    (fun p w => by
      have eq : g p.val = a p.val := h ⟨p.val,Or.inl p.property⟩
      rw [eq,side p.val p.property]
      rfl)
  refine ⟨K,ck,fun x w => ?_,fun p hp => fixed ⟨p,hp⟩⟩
  have eq : g (1,x) = a (1,x) := h ⟨(1,x),Or.inr rfl⟩
  rw [tail,eq,up]

end IndexGeometry.TOP08.MiddleImmersion.Extension
end

noncomputable section
open scoped unitInterval
open Set
namespace IndexGeometry.TOP08.MiddleImmersion
open TOP05.BordismSpec NormalSpec MiddleSpec Extension
open NormalMapSpec (Representative)
open private MiddleTangentAdjustment.block MiddleTangentAdjustment.block_apply
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleTangentAdjustment

variable {k : ℕ} {X : TopCat.{0}} {A : NormalSpec.Oriented X}
    {R : Representative (2*k) A} {B : Type} [TopologicalSpace B]
    {F : MiddleSpec.Family R B} {r : ℕ} {same : B → B → Prop}
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

set_option maxHeartbeats 1000000

/-- Rank descent, keeping the entire comparison homotopy on the fixed set. -/
theorem descend [CompactSpace B] [T2Space B] (hk : 3 ≤ k) (T : Triv R F r same)
    {Z : Set B} (hZ : IsClosed Z) (ret : Retracts Z)
    (e : I × B → D) (he : Topology.IsEmbedding e) (hd : Module.finrank ℝ D ≤ 2*k)
    (L : B → Columns R) (H : PathGL (B := B) R)
    (ch : ContinuousOn (fun p => asOp (H p)) {p | p.2 ∈ Z})
    (h0 : ∀ x ∈ Z, ∀ v, H (0,x) v = T.reference v)
    (h1 : ∀ x ∈ Z, ∀ v w, H (1,x) (resize T.size (Fin.append v w)) = L x v + T.tail x w)
    (hz : ∀ x ∈ Z, range (L x) = range (derivative R.M R.b.emb (F.u x))) :
    ∃ L' H', Actual R F L' ∧ Stable T L' H' ∧
      ∀ x ∈ Z, L' x = L x ∧ ∀ a, H' (a,x) = H (a,x) := by
  classical
  obtain ⟨cn,hn⟩ := MiddleNormalColumns.tailProperties hk R F r same T
  let G : PathGL (B := B) R := fun p => if p.1 = 0 then T.reference else H p
  have base (x : B) : G (0,x) = T.reference := ite_eq_left rfl
  have sides (a : I) (x) (hx : x ∈ Z) : G (a,x) = H (a,x) := by
    by_cases h : a = 0
    · subst a
      exact (base x).trans (LinearEquiv.ext (h0 x hx)).symm
    · exact ite_eq_right h
  have cg : ContinuousOn (fun p => asOp (G p)) (horn Z) := by
    apply ContinuousOn.union_of_isClosed _ _
      (isClosed_eq continuous_fst (continuous_const (y := (0 : I)))) (hZ.preimage continuous_snd)
    · exact (continuousOn_const (c := asOp T.reference)).congr fun p hp =>
        congrArg asOp (ite_eq_left hp)
    · exact ch.congr fun p hp => congrArg asOp (sides _ _ hp)
  let J := MiddleTangentAdjustment.block T.size
  let j := J.toLinearMap.comp (LinearMap.inr ℝ (V (2*k)) (V r))
  have hj : Function.Injective j := fun _ _ h => congrArg Prod.snd (J.injective h)
  have agree (x) (hx : x ∈ Z) (w) : G (1,x) (j w) = T.tail x w := by
    rw [sides _ x hx]
    change H (1,x) (J (0,w)) = _
    rw [show J (0,w) = _ from MiddleTangentAdjustment.block_apply T.size 0 w,
      h1 x hx,map_zero,zero_add]
  obtain ⟨K,ck,tail,fixed⟩ := completeFrame hZ ret e he
    (by rw [← T.size]; omega) j hj (fun x => (T.tail x).toContinuousLinearMap) cn
    (fun x => (hn x).1) G cg agree
  let i := J.toLinearMap.comp (LinearMap.inl ℝ (V (2*k)) (V r))
  let L₀ : B → Columns R := fun x => (K (1,x)).toLinearMap.comp i
  have boundary (a : I) (x) (hx : x ∈ Z) : K (a,x) = H (a,x) :=
    (fixed (a,x) (Or.inr hx)).trans (sides _ _ hx)
  have first (x) (hx : x ∈ Z) : L₀ x = L x := by
    apply LinearMap.ext
    intro v
    change K (1,x) (J (v,0)) = _
    rw [boundary _ x hx,show J (v,0) = _ from MiddleTangentAdjustment.block_apply T.size v 0,
      h1 x hx,map_zero,add_zero]
  have stable : Stable T L₀ K := by
    refine ⟨ck,fun x v => ?_,fun x v w => ?_⟩
    · rw [fixed (0,x) (Or.inl rfl),base]
    · have split : resize T.size (Fin.append v w) = i v + j w := by
        change _ = J (v,0) + J (0,w)
        rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
        exact (MiddleTangentAdjustment.block_apply T.size v w).symm
      rw [split,map_add,tail]
      rfl
  obtain ⟨L',H',act,st,h⟩ := MiddleTangentAdjustment.adjust hk R F r same T cn hn Z L₀ K
    stable (fun x hx => by rw [first x hx,hz x hx])
  exact ⟨L',H',act,st,fun x hx => ⟨(h x hx).1.trans (first x hx),fun a =>
    ((h x hx).2 a).trans (boundary a x hx)⟩⟩

theorem single : MiddleSpec.single := by
  intro k hk X A R S F h
  refine ⟨MiddleDiskFrames.diskFrames hk R S F h,?_⟩
  intro r T
  let : CompactSpace S.P := S.closed.1
  have emb : Topology.IsEmbedding (Prod.map (Subtype.val : I → ℝ) S.e) :=
    Topology.IsEmbedding.subtypeVal.prodMap S.smooth.2.1
  have dim : Module.finrank ℝ (ℝ × V (k+1)) ≤ 2*k := by
    simp [V,Module.finrank_prod]
    omega
  obtain ⟨L,H,a,s,_⟩ := descend hk T isClosed_empty (bottom S.P) _ emb dim
    (fun _ => 0) (fun _ => T.reference) continuousOn_const
    (fun _ hx => hx.elim) (fun _ hx => hx.elim) (fun _ hx => hx.elim)
  exact ⟨L,H,a,s⟩

theorem cylinder : MiddleSpec.cylinder := by
  intro k hk X A R S F h
  refine ⟨MiddleDiskFrames.familyFrames hk R S F h,?_⟩
  intro r T L H hEnds
  let : CompactSpace S.P := S.closed.1
  have emb : Topology.IsEmbedding
      (Prod.map (Subtype.val : I → ℝ) (Prod.map (Subtype.val : I → ℝ) S.e)) :=
    Topology.IsEmbedding.subtypeVal.prodMap (Topology.IsEmbedding.subtypeVal.prodMap S.smooth.2.1)
  have dim : Module.finrank ℝ (ℝ × ℝ × V (k+1)) ≤ 2*k := by
    simp [V,Module.finrank_prod]
    omega
  have side (t : I) (ht : t = 0 ∨ t = 1) :
      ContinuousOn (fun p => asOp (H p)) {p | p.2.1 = t} := by
    have c : Continuous (fun p : I × I × S.P => asOp (H (p.1,t,p.2.2))) := by
      apply continuous_clm_apply.mpr
      intro v
      exact (hEnds t ht).1.comp ((continuous_fst.prodMk continuous_snd.snd).prodMk continuous_const)
    apply c.continuousOn.congr
    rintro ⟨a,b,x⟩ hb
    change b = t at hb
    subst b
    rfl
  have ch : ContinuousOn (fun p => asOp (H p)) {p | p.2 ∈ Extension.ends S.P} :=
    (side 0 (Or.inl rfl)).union_of_isClosed (side 1 (Or.inr rfl))
      (isClosed_eq continuous_snd.fst continuous_const) (isClosed_eq continuous_snd.fst continuous_const)
  obtain ⟨L',H',a,s,fix⟩ := descend hk T (endsClosed S.P) (square S.P) _ emb dim L H ch
    (fun x hx => (hEnds x.1 hx).2.1 x.2)
    (fun x hx v w => ((hEnds x.1 hx).2.2 x.2 v w).1)
    (fun x hx => ((hEnds x.1 hx).2.2 x.2 0 0).2)
  exact ⟨L',H',a,s,fun t ht x => fix (t,x) ht⟩

end IndexGeometry.TOP08.MiddleImmersion
end

noncomputable section
open scoped Manifold unitInterval
open Set IndexGeometry.GEO12
namespace IndexGeometry.TOP08.MiddleImmersion
open TOP05.BordismSpec NormalSpec MiddleSpec
open NormalMapSpec (Representative)
open private MiddleTangentAdjustment.block MiddleTangentAdjustment.block_apply
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleTangentAdjustment

set_option maxHeartbeats 1000000
variable {k : ℕ} (S : Sphere k) (hk : 3 ≤ k)

/-- The derivative of the sphere equation kills the tangent image but
evaluates to two on the radius. -/
private theorem conormal (x : S.P) :
    ∃ l : V (k+1) →L[ℝ] ℝ, l (S.e x) = 2 ∧
      ∀ v, l (derivative S.P S.e x v) = 0 := by
  let q (y : V (k+1)) : ℝ := ∑ i, y i * y i
  have unit (z : S.P) : q (S.e z) = 1 := by
    have hz := mem_range_self (f := S.e) z
    rw [S.image] at hz
    exact hz
  let a (i : Fin (k+1)) : V (k+1) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let l := ∑ i, (S.e x i • a i + S.e x i • a i)
  have d : HasFDerivAt q l (S.e x) := by
    apply HasFDerivAt.fun_sum
    intro i _
    exact (a i).hasFDerivAt.mul (a i).hasFDerivAt
  refine ⟨l,?_,fun v => ?_⟩
  · unfold l
    rw [sum_apply]
    simp only [add_apply,smul_apply,
      a,ContinuousLinearMap.proj_apply,smul_eq_mul,Finset.sum_add_distrib]
    change q (S.e x) + q (S.e x) = 2
    rw [unit,one_add_one_eq_two]
  · have eq : q ∘ S.e = fun _ => 1 := funext unit
    have h : mfderiv S.P.model 𝓘(ℝ,ℝ) (q ∘ S.e) x = 0 := by
      rw [eq,mfderiv_const]
    rw [mfderiv_comp x d.differentiableAt.mdifferentiableAt
        (S.smooth.1.mdifferentiable (by simp) x),mfderiv_eq_fderiv,d.fderiv] at h
    exact DFunLike.congr_fun h v

/-- The ordered columns of the sphere thickening. -/
def thickening (x : S.P) : (Tangent S.P x × V k) →ₗ[ℝ] V (2*k) :=
  let a : V k →ₗ[ℝ] V (k+1) :=
    { toFun w := ((-1 : ℝ)^k * w ⟨0,by omega⟩) • S.e x
      map_add' := by intros; simp [mul_add,add_smul]
      map_smul' := by
        intro c w
        simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,← mul_smul]
        rw [mul_left_comm] }
  let b : V k →ₗ[ℝ] V (k-1) :=
    { toFun w i := w ⟨i.val+1,by omega⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let e : k+1+(k-1) = 2*k := by omega
  (MiddleTangentAdjustment.block e).toLinearMap.comp
    (((derivative S.P S.e x).coprod a).prod (b.comp (LinearMap.snd ℝ _ _)))

theorem thickening_apply (x : S.P) (v : Tangent S.P x) (w : V k) :
    thickening S hk x (v,w) = radial S hk x v w :=
  MiddleTangentAdjustment.block_apply (show k+1+(k-1) = 2*k by omega) _ _

theorem thickening_bijective (x : S.P) : Function.Bijective (thickening S hk x) := by
  have inj : Function.Injective (thickening S hk x) := by
    rintro ⟨v,w⟩ ⟨v',w'⟩ h
    rw [thickening_apply,thickening_apply] at h
    unfold radial at h
    obtain ⟨eq,tail⟩ := separate _ h
    obtain ⟨l,hl,zero⟩ := conormal S x
    have hh := congrArg l eq
    rw [map_add,map_add,zero,zero,map_smul,map_smul,hl,zero_add,zero_add,
      smul_eq_mul,smul_eq_mul] at hh
    have hw : w = w' := by
      funext ⟨i,hi⟩
      cases i with
      | zero =>
        exact mul_left_cancel₀ (by norm_num : (-1 : ℝ)^k ≠ 0)
          (mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hh)
      | succ i => exact congrFun tail ⟨i,by omega⟩
    subst w'
    have de : derivative S.P S.e x v = derivative S.P S.e x v' := add_right_cancel eq
    exact Prod.ext (S.smooth.2.2 x de) rfl
  refine ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩
  change Module.finrank ℝ (V S.P.dim × V k) = Module.finrank ℝ (V (2*k))
  simp [V,Module.finrank_prod,S.dim,two_mul]

theorem continuous_radial :
    Continuous fun p : TangentBundle S.P.model S.P × V k =>
      radial S hk p.1.1 p.1.2 p.2 := by
  have proj : Continuous (fun p : TangentBundle S.P.model S.P => p.1) :=
    FiberBundle.continuous_proj _ _
  have d : Continuous (fun p : TangentBundle S.P.model S.P =>
      derivative S.P S.e p.1 p.2) :=
    continuousOn_univ.mp (NormalBundles.derivCont S.smooth
      (fun p : TangentBundle S.P.model S.P => p.1) univ (fun p => p.2) continuousOn_id)
  let e : k+1+(k-1) = 2*k := by omega
  simp only [radial,← MiddleTangentAdjustment.block_apply]
  exact (MiddleTangentAdjustment.block e).toLinearMap.continuous_of_finiteDimensional.comp
    (((d.comp continuous_fst).add ((continuous_const.mul
        ((continuous_apply _).comp continuous_snd)).smul
      (S.smooth.2.1.continuous.comp (proj.comp continuous_fst)))).prodMk
    (continuous_pi fun _ => (continuous_apply _).comp continuous_snd))

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X} {R : Representative (2*k) A}

/-- Restrict an actual comparison to the sphere tangent summand. This is
also the restriction used on each slice of a cylinder of comparisons. -/
theorem prescription {F : MiddleSpec.Family R S.P} {L : S.P → Columns R}
    (act : Actual R F L) :
    ∃ J : ∀ x : S.P, Tangent S.P x →ₗ[ℝ] V R.b.ambient,
      Continuous (fun p : TangentBundle S.P.model S.P => J p.1 p.2) ∧
      ∀ x, (∀ v, J x v = L x (radial S hk x v 0)) ∧ Function.Injective (J x) ∧
        range (J x) ⊆ range (derivative R.M R.b.emb (F.u x)) := by
  let J := fun x => ((L x).comp (thickening S hk x)).comp
    (LinearMap.inl ℝ (Tangent S.P x) (V k))
  have h (x v) : J x v = L x (radial S hk x v 0) :=
    congrArg (L x) (thickening_apply S hk x v 0)
  refine ⟨J,?_,fun x => ⟨h x,?_,?_⟩⟩
  · have proj : Continuous (fun p : TangentBundle S.P.model S.P => p.1) :=
      FiberBundle.continuous_proj _ _
    exact (act.1.comp (proj.prodMk ((continuous_radial S hk).comp
      (continuous_id.prodMk continuous_const)))).congr fun p => (h p.1 p.2).symm
  · intro v w e
    exact congrArg Prod.fst ((thickening_bijective S hk x).1 ((act.2 x).1 e))
  · rw [← (act.2 x).2]
    rintro _ ⟨v,rfl⟩
    exact ⟨_,(h x v).symm⟩

/-- Read off the normal frame modulo the differential at the final time
of transport. The full comparison on the collar has the prescribed tail. -/
theorem normalFrame {F : MiddleSpec.Family R S.P} {r : ℕ}
    {T : Triv R F r (fun _ _ => True)} {L : S.P → Columns R} {H : PathGL (B := S.P) R}
    (act : Actual R F L) (stable : Stable T L H)
    (endpoint : ∀ x v, L x (radial S hk x v 0) = derivative R.M R.b.emb (F.u x)
      (mfderiv S.P.model R.M.model F.u x v)) :
    ∃ N : S.P → V k →ₗ[ℝ] V R.b.ambient,
      Continuous (fun p : S.P × V k => N p.1 p.2) ∧
      ∀ x,
        let d := (derivative R.M R.b.emb (F.u x)).comp
          (mfderiv S.P.model R.M.model F.u x).toLinearMap
        Function.Injective (d.coprod (N x)) ∧
        range (d.coprod (N x)) = range (derivative R.M R.b.emb (F.u x)) ∧
        ∀ v w z, H (1,x) (resize T.size (Fin.append (radial S hk x v w) z)) =
          d v + N x w + T.tail x z := by
  let N := fun x => ((L x).comp (thickening S hk x)).comp
    (LinearMap.inr ℝ (Tangent S.P x) (V k))
  have h (x w) : N x w = L x (radial S hk x 0 w) :=
    congrArg (L x) (thickening_apply S hk x 0 w)
  refine ⟨N,?_,fun x => ?_⟩
  · have c : Continuous (fun x : S.P => (⟨x,0⟩ : TangentBundle S.P.model S.P)) :=
      Bundle.Trivialization.continuous_zeroSection ℝ
    exact (act.1.comp (continuous_fst.prodMk ((continuous_radial S hk).comp
      ((c.comp continuous_fst).prodMk continuous_snd)))).congr fun p => (h p.1 p.2).symm
  intro d
  have split : d.coprod (N x) = (L x).comp (thickening S hk x) := by
    apply LinearMap.ext
    rintro ⟨v,w⟩
    have hv : d v = L x (thickening S hk x (v,0)) :=
      (endpoint x v).symm.trans (congrArg (L x) (thickening_apply S hk x v 0).symm)
    change d v + L x (thickening S hk x (0,w)) = L x (thickening S hk x (v,w))
    rw [hv,← map_add,← map_add,Prod.mk_add_mk,add_zero,zero_add]
  refine ⟨?_,?_,fun v w z => ?_⟩
  · rw [split]
    exact (act.2 x).1.comp (thickening_bijective S hk x).1
  · rw [split,← (act.2 x).2]
    exact (thickening_bijective S hk x).2.range_comp _
  · rw [stable.2.2,← thickening_apply]
    exact congrArg (· + T.tail x z) (LinearMap.congr_fun split (v,w)).symm

end IndexGeometry.TOP08.MiddleImmersion
end

noncomputable section
open scoped unitInterval
open Set P202.Topology.MappingCylinder JointTopology.Homotopy HRel.Spec
namespace IndexGeometry.TOP08.MiddleImmersion
open MiddleSpec CoveringSpec PDSpec
open NormalMapSpec (Representative)
open private KernelGenerators.pathOf from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A nonempty covering of a connected target is onto, even with the
convention allowing empty fibres. -/
theorem basePathConnected [ConnectedSpace X] [PathConnectedSpace Y]
    (p : C(Y,X)) (hp : IsCoveringMap p) : PathConnectedSpace X := by
  have closed : IsClosed (range p) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨_,U,hxU,hU,_,e,_⟩ := hp x
    refine ⟨U,?_,hU,hxU⟩
    rintro _ hy ⟨y,rfl⟩
    exact hx ⟨_,(e ⟨y,hy⟩).2.property⟩
  have h : range p = univ := IsClopen.eq_univ ⟨closed,hp.isOpenMap.isOpen_range⟩ (range_nonempty _)
  exact (range_eq_univ.mp h).pathConnectedSpace p.continuous

/-- The source connectivity in the covering argument follows already
from the component and relative degree-one clauses of connectivity. -/
theorem sourcePathConnected [PathConnectedSpace X] {M : Type} [TopologicalSpace M]
    (f : C(M,X)) {k : ℕ} (hk : 1 ≤ k) (hc : relativeConnected k (range (bottom f))) :
    PathConnectedSpace M := by
  let := KernelGenerators.pathOf (retractEquivalence f)
  obtain ⟨x,_⟩ := hc.1 (top f (Classical.arbitrary X))
  let A := range (bottom f)
  have path : PathConnectedSpace A := by
    refine ⟨⟨x⟩,fun a b => ?_⟩
    let γ := PathConnectedSpace.somePath a.val b.val
    have eq : ZerothHomotopy.mk b = ZerothHomotopy.mk a :=
      (HPairLow.end_rep (x := a) (a := b) γ).symm.trans
        (congrArg endpoint ((hc.2 0 hk a).elim _ (constantClass 0 A a)))
    exact Quotient.exact eq.symm
  exact (bottom_closedEmbedding f).isEmbedding.toHomeomorph.symm.pathConnectedSpace

variable {k : ℕ} {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
  (R : Representative (2*k) A) (p : C(Y,Z))

/-- Project the lifted disk and its rim together to obtain the family
to which the comparison construction applies. -/
def projectCore {P : Type} [TopologicalSpace P]
    (c : Core P (Pull R.f p) Y (second R.f p)) : Family R P :=
  ⟨(first R.f p).comp c.u,p.comp c.disk,
    fun x => (congrArg p (c.rim x)).trans (c.u x).property.symm⟩

set_option maxHeartbeats 1000000

theorem representWithData [ConnectedSpace Z] [SimplyConnectedSpace Y]
    (hk : 3 ≤ k) (hc : relativeConnected k (range (bottom R.f))) (hp : IsCoveringMap p)
    {n : ℕ} (a : Fin n → Absolute (TopCat.of (Pull R.f p)) k)
    (ha : ∀ i, degreeOne (TopCat.ofHom (second R.f p)) (a i) 0) :
    ∃ (S : Sphere k) (c : Fin n → Core S.P (Pull R.f p) Y (second R.f p)),
      (∀ i, degreeOne (TopCat.ofHom (c i).u) S.z (a i)) ∧
      MiddleSpec.Position S.P R.M (fun i => (projectCore R p (c i)).u) ∧
      ∀ i, ∃ r, ∃ T : Triv R (projectCore R p (c i)) r (fun _ _ => True), ∃ L H,
        Actual R (projectCore R p (c i)) L ∧ Stable T L H := by
  let := basePathConnected p hp
  let := sourcePathConnected R.f (k := k) (by omega) hc
  obtain ⟨S,c,deg,pos⟩ := represent k hk R hc Y p hp n a ha
  refine ⟨S,c,deg,pos,fun i => ?_⟩
  obtain ⟨⟨r,⟨T⟩⟩,h⟩ := single hk R S (projectCore R p (c i))
    (fun x y => congrArg p ((c i).centre x y))
  exact ⟨r,T,h r T⟩

end IndexGeometry.TOP08.MiddleImmersion
end

noncomputable section
open Set Module IndexGeometry.GEO12
open scoped unitInterval
namespace IndexGeometry.TOP08.MiddleImmersion
open TOP05.BordismSpec NormalSpec MiddleSpec
open NormalBundles (ord_change ord_nz nz pol_mul)
open NormalMapSpec (Representative)

set_option maxHeartbeats 1400000

private lemma pathPolarity {n : ℕ} (E : I → V n ≃ₗ[ℝ] V n)
    (c : Continuous (fun p : I × V n => E p.1 p.2)) :
    polarity (LinearMap.det (E 1).toLinearMap) = polarity (LinearMap.det (E 0).toLinearMap) := by
  let d := fun t => LinearMap.det (E t).toLinearMap
  have ce : Continuous (fun t => Extension.asOp (E t)) :=
    continuous_clm_apply.mpr fun v => c.comp (continuous_id.prodMk continuous_const)
  have cd : Continuous d := ContinuousLinearMap.continuous_det.comp ce
  have cl : IsClopen {t | 0 < d t} := by
    refine ⟨?_,isOpen_lt continuous_const cd⟩
    have e : {t | 0 < d t} = {t | 0 ≤ d t} := by
      ext t
      change 0 < d t ↔ 0 ≤ d t
      exact ⟨fun h => h.le,fun h => lt_of_le_of_ne h (TOP05.Transport.det_nonzero (E t)).symm⟩
    rw [e]
    exact isClosed_le continuous_const cd
  have eq : 0 < d 1 ↔ 0 < d 0 :=
    ⟨fun h => show (0:I) ∈ {t | 0 < d t} from (cl.eq_univ ⟨1,h⟩).symm ▸ mem_univ _,
     fun h => show (1:I) ∈ {t | 0 < d t} from (cl.eq_univ ⟨0,h⟩).symm ▸ mem_univ _⟩
  change polarity (d 1) = polarity (d 0)
  simp only [polarity,eq]

private lemma matrixColumns {a b m n : ℕ} (hm : m = a) (hn : a+b = n)
    (E : V n ≃ₗ[ℝ] V n) (L : V a →ₗ[ℝ] V n) (N : V b →ₗ[ℝ] V n)
    (he : ∀ v w, E (resize hn (Fin.append v w)) = L v + N w)
    (U : Fin m → V n) (W : Fin b → V n)
    (hu : ∀ i, U i = L (Pi.single (Fin.cast hm i) 1))
    (hw : ∀ i, N (Pi.single i 1) = W i) :
    LinearMap.toMatrix' E.toLinearMap = fun i j =>
      Fin.append U W (Fin.cast (show n = m+b by omega) j) i := by
  subst m
  subst n
  have hv (i : Fin a) (j : Fin b) : Fin.castAdd b i ≠ Fin.natAdd a j := by
    simp [Fin.ext_iff]
    omega
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change E (Pi.single j 1) i = Fin.append U W j i
  cases j using Fin.addCases
  · rename_i j
    have hj : (Pi.single (Fin.castAdd b j) 1 : V (a+b)) =
        resize rfl (Fin.append (Pi.single j 1) (0 : V b)) := by
      change _ = Fin.append _ _
      funext s
      cases s using Fin.addCases <;> simp [Pi.single_apply,fun i j => (hv i j).symm]
    rw [hj,he,map_zero,add_zero,Fin.append_left,hu]
    rfl
  · rename_i j
    have hj : (Pi.single (Fin.natAdd a j) 1 : V (a+b)) =
        resize rfl (Fin.append (0 : V a) (Pi.single j 1)) := by
      change _ = Fin.append _ _
      funext s
      cases s using Fin.addCases <;> simp [Pi.single_apply,hv]
    rw [hj,he,map_zero,zero_add,Fin.append_right,hw]

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X} {r k : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- Compare the ordered determinant first with the chart frame and then
with the given disk frame. In rank zero the reference carries the sign. -/
private lemma orientedBasis {M : Manifold} [CompactSpace M] {o : Orientation M} {f : C(M,X)}
    (B : Identification M o A f) (x : M) (b : Frame M x)
    (u : Basis (Fin r) ℝ ((stabilized A B.extra).Fiber (f x)))
    (hr : (A.bundle.part (A.bundle.rank (f x))).rank + B.extra = r)
    (h : B.ambient = M.dim + r) (s : ℝ)
    (hp : polarity (((blockFrame A B.extra (f x)).reindex
      (finSumFinEquiv.trans (finCongr hr))).toMatrix u).det * s = chartSign A (f x))
    (hs : polarity (ordered h (derivative M B.emb x) b (u.map (B.iso x).symm)).det = s) :
    o.sign x b = 1 := by
  subst r
  let a : Basis (Fin ((A.bundle.part (A.bundle.rank (f x))).rank + B.extra)) ℝ
      ((stabilized A B.extra).Fiber (f x)) := (blockFrame A B.extra (f x)).reindex finSumFinEquiv
  let g := (B.iso x).symm
  let D := derivative M B.emb x
  have er (m : ℕ) : finCongr (rfl : m = m) = Equiv.refl _ := by ext; rfl
  erw [er,Equiv.trans_refl] at hp
  have ht : o.sign x b * chartSign A (f x) =
      polarity (ordered h D b (a.map g)).det := by
    have eq : a.map g = ((blockFrame A B.extra (f x)).map g).reindex finSumFinEquiv := by
      apply DFunLike.ext
      intro i
      simp only [a,Basis.reindex_apply,Basis.map_apply]
      exact congrArg g ((blockFrame A B.extra (f x)).reindex_apply finSumFinEquiv i)
    rw [eq]
    exact B.tangentFirst x b
  obtain ⟨E,hE⟩ := ((NormalBundles.ambient M).2 _ _ B.regular).2 x
  have eq : (a.map g).toMatrix (u.map g) = a.toMatrix u := by
    ext i j
    simp [Basis.toMatrix_apply]
  let p := polarity (a.toMatrix u).det
  have hpol : s = o.sign x b * chartSign A (f x) * p := by
    erw [← hs,ord_change h D E hE b b (a.map g) (u.map g),Basis.toMatrix_self,Matrix.det_one,
      one_mul,eq,pol_mul (ord_nz h D E hE b (a.map g)) (nz a u),← ht]
  have pp : p * p = 1 := by unfold p polarity; split <;> norm_num
  have he : o.sign x b * chartSign A (f x) = chartSign A (f x) := by
    calc
      _ = o.sign x b * chartSign A (f x) * (p * p) := by rw [pp,mul_one]
      _ = p * (o.sign x b * chartSign A (f x) * p) := by ring
      _ = _ := by rw [← hpol]; exact hp
  have hn : chartSign A (f x) ≠ 0 := by
    dsimp only [chartSign]
    split <;> norm_num
  exact mul_right_cancel₀ hn (he.trans (one_mul _).symm)

variable {R : Representative (2*k) A} {B : Type} [TopologicalSpace B]
    {F : MiddleSpec.Family R B} {same : B → B → Prop}

/-- In the orientation of the original manifold the actual comparison
carries the ordered standard basis to a positive tangent frame. -/
theorem positiveFrame {T : Triv R F r same} {L : B → Columns R} {H : PathGL (B := B) R}
    (act : Actual R F L) (st : Stable T L H) (x : B) :
    ∃ b : Frame R.M (F.u x), R.o.sign (F.u x) b = 1 ∧
      ∀ i, derivative R.M R.b.emb (F.u x) (b i) = L x (Pi.single (Fin.cast R.dim i) 1) := by
  let := R.compact
  let D := derivative R.M R.b.emb (F.u x)
  have eq : LinearMap.range (L x) = LinearMap.range D := SetLike.coe_injective (act.2 x).2
  let l := LinearEquiv.ofInjective (L x) (act.2 x).1
  let d := LinearEquiv.ofInjective D (R.b.regular.2.2 (F.u x))
  let e := (l.trans (LinearEquiv.ofEq _ _ eq)).trans d.symm
  let b := ((Pi.basisFun ℝ (Fin (2*k))).map e).reindex (finCongr R.dim.symm)
  have hb (i) : D (b i) = L x (Pi.single (Fin.cast R.dim i) 1) := by
    simp only [b,Basis.reindex_apply,Basis.map_apply,Pi.basisFun_apply,e,LinearEquiv.trans_apply]
    exact congrArg Subtype.val (d.apply_symm_apply _)
  refine ⟨b,?_,hb⟩
  let Q := stabilized A R.b.extra
  have lift (y : X) (hy : F.disk (1,x) = y) :
      ∃ u : Basis (Fin r) ℝ (Q.Fiber y), (∀ i, HEq (u i) (T.basis (1,x) i)) ∧
        ∃ hr : (A.bundle.part (A.bundle.rank y)).rank + R.b.extra = r,
          polarity (((blockFrame A R.b.extra y).reindex
            (finSumFinEquiv.trans (finCongr hr))).toMatrix u).det *
            polarity (LinearMap.det T.reference.toLinearMap) = chartSign A y := by
    subst y
    exact ⟨T.basis (1,x),fun _ => HEq.rfl,T.positive (1,x)⟩
  obtain ⟨u,hu,hr,hp⟩ := lift _ (F.rim x)
  let c := u.map (R.b.iso (F.u x)).symm
  have hc (i) : T.tail x (Pi.single i 1) = (c i).val := by
    obtain ⟨v,hv,he⟩ := T.matchRim x i
    unfold c
    rw [he,eq_of_heq (hv.trans (hu i).symm),Basis.map_apply]
  have sz : R.b.ambient = R.M.dim + r := by rw [R.dim,T.size]
  refine orientedBasis R.b (F.u x) b u hr sz _ hp ?_
  have hm : LinearMap.toMatrix' (H (1,x)).toLinearMap = ordered sz D b c :=
    matrixColumns R.dim T.size (H (1,x)) (L x) (T.tail x) (st.2.2 x)
      (fun i => D (b i)) (fun i => (c i).val) hb hc
  have h0 : H (0,x) = T.reference := LinearEquiv.ext (st.2.1 x)
  change polarity (ordered sz D b c).det = _
  rw [← hm,LinearMap.det_toMatrix',← h0]
  exact pathPolarity (fun t => H (t,x))
    (st.1.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))

end IndexGeometry.TOP08.MiddleImmersion
end
