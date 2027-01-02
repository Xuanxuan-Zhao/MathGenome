import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Examples.SpheresAndTori
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RelativeCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import Mathlib.Analysis.Normed.Module.FiniteDimension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collars
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativePosition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ColumnRange
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Batteries.Tactic.OpenPrivate
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace IndexGeometry.TOP08.RelativeCore
open IndexGeometry.GEO12
open scoped Manifold ContDiff Topology
open Set JetSpec

lemma smoothInterior (P M : Manifold) [CompactSpace P] (e : C(P,M))
    (hi : ∀ x, e x ∈ M.model.interior M) :
    ∃ f : C(P,M), Smooth P M f ∧ (∀ x, f x ∈ M.model.interior M) ∧ e.Homotopic f := by
  obtain ⟨H,⟨hc,h0,_,ht⟩,hs⟩ := Position.smoothing P M e ∅
    (univ ×ˢ M.model.interior M) e.continuous isClosed_empty
    ⟨∅,isOpen_empty,Subset.rfl,by intro x hx; contradiction⟩
    (isOpen_univ.prod (M.model.isOpen_interior (n := ∞) (by simp))) (fun x => ⟨trivial,hi x⟩)
  exact ⟨⟨_,hs.continuous⟩,hs,fun x => (ht 1 x).2,⟨⟨⟨H,hc⟩,h0,fun _ => rfl⟩⟩⟩

lemma disjointEmbeddings {m : ℕ} (P M : Manifold) [CompactSpace P]
    (closed : P.model.boundary P = ∅) (dim : 2 * P.dim < M.dim)
    (e : Fin m → C(P,M)) (hi : ∀ i x, e i x ∈ M.model.interior M) :
    ∃ f : Fin m → C(P,M), Function.Injective (fun z : Fin m × P => f z.1 z.2) ∧
      ∀ i, Embedding P M (f i) ∧ (∀ x, f i x ∈ M.model.interior M) ∧ (e i).Homotopic (f i) := by
  choose g hs hg he using fun i => smoothInterior P M (e i) (hi i)
  let Q : Fin m → Manifold := fun _ => P
  let F : MapsAt Q M false := fun i z => g i z.2
  let K : Fixed Q false := fun _ => ∅
  have had : Admissible F := fun i =>
    ⟨((hs i).comp contMDiff_snd).contMDiffOn,fun _ _ => ⟨hs i,hg i⟩⟩
  have cu : cube false = univ := Set.eq_univ_of_forall fun _ =>
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have rel : Relative K := by
    intro i
    refine ⟨isClosed_empty,fun t _ x h => ?_⟩
    simp [Q,closed,cu] at h
  obtain ⟨H,h0,hsH,hA,ha⟩ := MultiJet.perturbation m Q M false F K had rel 2 0 Fin.elim0
  obtain ⟨a,hgen,_⟩ := ha.exists
  obtain ⟨hem,hin⟩ := MultiJet.embedding m Q M (H a) K (hA a).1 hgen
    (fun _ => dim) (fun _ _ h => False.elim h) (fun _ h => False.elim h)
  have hz : (0 : Time false) ∈ cube false := cu.symm ▸ mem_univ _
  refine ⟨fun i => ⟨fun x => H a i (0,x),(hem i).2.continuous⟩,?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    exact congrArg (fun z : Σ i, Q i => ((z.1,z.2) : Fin m × P)) (hin (a₁ := ⟨i,x⟩) (a₂ := ⟨j,y⟩) h)
  intro i
  refine ⟨hem i,((hA a).1 i).2 _ hz |>.2,(he i).trans ?_⟩
  have hc := (hsH i).continuousOn
  refine ⟨⟨⟨fun z => H (z.1.val * a) i (0,z.2),?_⟩,?_,?_⟩⟩
  · exact hc.comp_continuous ((continuous_fst.subtype_val.mul continuous_const).prodMk
      (continuous_const.prodMk continuous_snd)) (fun _ => ⟨trivial,hz,trivial⟩)
  · intro x
    change H ((0 : ℝ) * a) i (0,x) = _
    rw [zero_mul,h0]
  · intro x
    change H ((1 : ℝ) * a) i (0,x) = _
    rw [one_mul]
    rfl

open IndexGeometry.TOP05 IndexGeometry.TOP05.CollarSpec SmoothManifolds.CollarData
open scoped Classical
lemma pushInterior (M : Manifold) [CompactSpace M] :
    ∃ f : C(M,M), (ContinuousMap.id M).Homotopic f ∧ ∀ x, f x ∈ M.model.interior M := by
  obtain ⟨c⟩ := Collars.collars M
  have hb := SmoothManifolds.isClosed_intrinsicBoundary M.presentation
  obtain ⟨U,hu,hbu,hcl,_⟩ := exists_open_between_and_isCompact_closure hb.isCompact
    c.isOpen_neighborhood c.boundary_subset
  obtain ⟨ρ,hz,ho,hρ⟩ := exists_continuous_zero_one_of_isClosed hu.isClosed_compl hb
    (Set.disjoint_left.mpr fun _ hx hy => hx (hbu hy))
  let d := c.toHomeomorph.symm
  let height (z : unitInterval × c.neighborhood) : CollarTime :=
    ⟨max (d z.2).2.val (z.1.val * ρ z.2.val / 2),
      (d z.2).2.property.1.trans (le_max_left _ _),
      max_lt (d z.2).2.property.2 (by
        have h := (mul_le_of_le_one_left (hρ z.2.val).1 z.1.property.2).trans (hρ z.2.val).2
        linarith)⟩
  have hht : Continuous height := by unfold height; fun_prop
  let G (z : unitInterval × c.neighborhood) : M :=
    (c.toHomeomorph ((d z.2).1,height z)).val
  have hg : Continuous G := continuous_subtype_val.comp (c.toHomeomorph.continuous.comp
    ((d.continuous.comp continuous_snd).fst.prodMk hht))
  have same (t : unitInterval) (x : c.neighborhood) (h : t.val * ρ x.val = 0) :
      G (t,x) = x.val := by
    have eq : height (t,x) = (d x).2 := Subtype.ext (by
      change max _ (t.val * ρ x.val / 2) = _
      rw [h,zero_div,max_eq_left (d x).2.property.1])
    unfold G
    rw [eq]
    exact congrArg Subtype.val (c.toHomeomorph.apply_symm_apply x)
  let H (z : unitInterval × M) : M :=
    if h : z.2 ∈ c.neighborhood then G (z.1,⟨z.2,h⟩) else z.2
  have hc : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases h : z.2 ∈ c.neighborhood
    · have op := c.isOpen_neighborhood.preimage
        (continuous_snd : Continuous (Prod.snd : unitInterval × M → M))
      apply ContinuousOn.continuousAt _ (op.mem_nhds h)
      apply continuousOn_iff_continuous_domRestrict.mpr
      refine (hg.comp ((continuous_subtype_val.fst).prodMk
        (continuous_subtype_val.snd.subtype_mk fun w => w.property))).congr ?_
      intro w
      change G _ = H w.val
      simp only [H,dite_eq_left (show w.val.2 ∈ c.neighborhood from w.property)]
    · apply continuous_snd.continuousAt.congr
      filter_upwards [continuous_snd.continuousAt (isClosed_closure.isOpen_compl.mem_nhds
        (show z.2 ∉ closure U from fun hz => h (hcl hz)))] with w hw
      unfold H
      split
      · rename_i hmem
        exact (same w.1 ⟨w.2,hmem⟩ (mul_eq_zero_of_right _ (hz (show w.2 ∉ U from fun hu => hw (subset_closure hu))))).symm
      · rfl
  refine ⟨⟨fun x => H (1,x),hc.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨⟨⟨H,hc⟩,?_,fun _ => rfl⟩⟩,?_⟩
  · intro x
    change H (0,x) = x
    unfold H
    split
    · exact same _ _ (zero_mul _)
    · rfl
  intro x
  apply Collars.interior_coord
  change H (1,x) ∉ Boundary M
  by_cases hx : x ∈ c.neighborhood
  · rw [show H (1,x) = G (1,⟨x,hx⟩) from dite_eq_left hx]
    intro hy
    let y : Boundary M := ⟨G (1,⟨x,hx⟩),hy⟩
    let u : c.neighborhood := ⟨x,hx⟩
    have eq : (y,timeZero) = ((d u).1,height (1,u)) :=
      c.toHomeomorph.injective (Subtype.ext (c.zero_section y))
    have h0 : (0 : ℝ) = max (d u).2.val (1 * ρ x / 2) :=
      congrArg (fun p : CollarSource M.presentation => p.2.val) eq
    have he : (d u).2 = timeZero :=
      Subtype.ext (le_antisymm ((le_max_left _ _).trans_eq h0.symm) (d u).2.property.1)
    have hbx : x ∈ Boundary M := by
      have hh : x = (d u).1.val := by
        calc
          x = (c.toHomeomorph (d u)).val :=
            congrArg Subtype.val (c.toHomeomorph.apply_symm_apply u).symm
          _ = _ := by
            change (c.toHomeomorph ((d u).1,(d u).2)).val = _
            rw [he]; exact c.zero_section _
      rw [hh]
      exact (d u).1.property
    have h1 : ρ x = 1 := ho hbx
    linarith [le_max_right (d u).2.val (1 * ρ x / 2)]
  rw [show H (1,x) = x from dite_eq_right hx]
  exact fun h => hx (c.boundary_subset h)

lemma interiorEmbeddings {m : ℕ} (P M : Manifold) [CompactSpace P] [CompactSpace M]
    (closed : P.model.boundary P = ∅) (dim : 2 * P.dim < M.dim)
    (e : Fin m → C(P,M)) :
    ∃ f : Fin m → C(P,M), Function.Injective (fun z : Fin m × P => f z.1 z.2) ∧
      ∀ i, Embedding P M (f i) ∧ (∀ x, f i x ∈ M.model.interior M) ∧ (e i).Homotopic (f i) := by
  obtain ⟨p,⟨h⟩,hi⟩ := pushInterior M
  obtain ⟨f,hf,hg⟩ := disjointEmbeddings P M closed dim (fun i => p.comp (e i))
    (fun i x => hi (e i x))
  exact ⟨f,hf,fun i => ⟨(hg i).1,(hg i).2.1,
    ⟨(h.compContinuousMap (e i)).trans (hg i).2.2.some⟩⟩⟩
end IndexGeometry.TOP08.RelativeCore
end
noncomputable section
namespace IndexGeometry.TOP08.RelativeCore
open IndexGeometry.GEO12 IndexGeometry.TOP05 SmoothManifolds.ModelData CoreSpec
open scoped Manifold
def fullModel (d : ℕ) : ModelWithCorners ℝ (Euclidean d) (ModelSpace d .euclidean) :=
  let P : PartialEquiv (ModelSpace d .euclidean) (Euclidean d) := {
    toFun := Subtype.val
    invFun := fun x => ⟨x,trivial⟩
    source := Set.univ
    target := Set.univ
    map_source' := fun _ _ => trivial
    map_target' := fun _ _ => trivial
    left_inv' := fun _ _ => rfl
    right_inv' := fun _ _ => rfl }
  ModelWithCorners.ofConvexRange P rfl (convex_univ) continuous_subtype_val
    (continuous_id.subtype_mk _) (by change (interior (Set.univ : Set (Euclidean d))).Nonempty; simp)

def roundSphere (d : ℕ) : Manifold :=
  Collars.fromAtlas (fullModel d) (fun _ => rfl) _
    (SmoothManifolds.SphereTorus.sphereManifold d).2.1

def sphereCoordinates (d : ℕ) : Sphere (d+1) ≃ₜ (roundSphere d).carrier := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+1) => ℝ)).toHomeomorph
  refine L.subtype ?_
  intro x
  change x ∈ Metric.sphere (0 : E (d+1)) 1 ↔ (∑ i, (x i)^2) = 1
  rw [Metric.mem_sphere,dist_zero_right,← EuclideanSpace.real_norm_sq_eq]
  constructor
  · intro h; rw [h,one_pow]
  · intro h; nlinarith [norm_nonneg x]

lemma sphereEmbeddings {m d : ℕ} (M : Manifold) [CompactSpace M]
    (dim : 2*d < M.dim) (e : Fin m → C(Sphere (d+1),M)) :
    ∃ f : Fin m → C((roundSphere d).carrier,M),
      Function.Injective (fun z : Fin m × (roundSphere d).carrier => f z.1 z.2) ∧
      ∀ i, Embedding (roundSphere d) M (f i) ∧
        (∀ x, f i x ∈ M.model.interior M) ∧
        (e i).Homotopic ((f i).comp ⟨sphereCoordinates d,(sphereCoordinates d).continuous⟩) := by
  let L := sphereCoordinates d
  let P := roundSphere d
  have : CompactSpace P := isCompact_univ_iff.mp (by
    exact isCompact_range L.continuous |>.of_isClosed_subset isClosed_univ
      (fun x _ => L.surjective x))
  have closed : P.model.boundary P = ∅ := by
    have hr : Set.range P.model = Set.univ :=
      Set.eq_univ_of_forall fun x => ⟨⟨x,trivial⟩,rfl⟩
    ext x
    change extChartAt P.model x x ∈ frontier (Set.range P.model) ↔ False
    simp [hr]
  obtain ⟨f,hf,he⟩ := interiorEmbeddings P M closed dim
    (fun i => (e i).comp ⟨L.symm,L.symm.continuous⟩)
  refine ⟨f,hf,fun i => ⟨(he i).1,(he i).2.1,?_⟩⟩
  have eq : ((e i).comp ⟨L.symm,L.symm.continuous⟩).comp ⟨L,L.continuous⟩ = e i :=
    ContinuousMap.ext fun x => congrArg (e i) (L.symm_apply_apply x)
  have h := ((he i).2.2.some.compContinuousMap ⟨L,L.continuous⟩)
  rw [eq] at h
  exact ⟨h⟩
end IndexGeometry.TOP08.RelativeCore
end

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.RelativeCore
open NormalSpec NormalMapSpec CoreSpec
variable {n q r k : ℕ} {X : TopCat.{0}} {A : Oriented X} {R : Representative n A}
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
variable {B : PlaneBundle ℝ X} {g : Y → X}

def reindex (D : Triv B g k) (p : Z → Y) (hp : Continuous p) :
    Triv B (fun z => g (p z)) k where
  coord z := D.coord (p z)
  cont := D.cont.comp ((hp.comp continuous_fst).prodMk continuous_snd)

lemma replaceBase (D : Triv B g k) (h : Y → X) (e : ∀ y, g y = h y) :
    ∃ D' : Triv B h k, ∀ y v, B.point _ (D'.coord y v) = B.point _ (D.coord y v) := by
  cases funext e
  exact ⟨D, fun _ _ => rfl⟩

lemma extendFrame [CompactSpace Y] [T2Space Y] (D : Triv B g k)
    (H : C(Time × Y,X)) (e : ∀ y, g y = H (0,y)) :
    ∃ D' : Triv B H k, ∀ y v, B.point _ (D'.coord (0,y) v) = B.point _ (D.coord y v) := by
  obtain ⟨d,hd⟩ := replaceBase D (fun y => H (0,y)) e
  let f : C(Y × Time,X) := ⟨fun z => H z.swap,H.continuous.comp continuous_swap⟩
  let W := B.pullback f
  let T := fun j => (Transport.moves W j).some
  refine ⟨⟨fun z => (d.coord z.2).trans (Transport.travel W T z.2 0 z.1),?_⟩,?_⟩
  · apply (Transport.pull_cont B f (fun z : (Time × Y) × V k => z.1.swap)
      (continuous_swap.comp continuous_fst) _).mp
    apply Transport.travel_cont W T (fun z : (Time × Y) × V k => z.1.2) (fun _ => 0) (fun z => z.1.1)
      (fun z => d.coord z.1.2 z.2) continuous_fst.snd continuous_const continuous_fst.fst
    exact (Transport.pull_cont B f (fun z : (Time × Y) × V k => (z.1.2,0))
      (continuous_fst.snd.prodMk continuous_const) _).mpr
      (d.cont.comp (continuous_fst.snd.prodMk continuous_snd))
  · intro y v
    exact (congrArg (B.point (H (0,y))) (Transport.travel_same W T y 0 (d.coord y v))).trans
      (hd y v)

lemma constantFrame (B : PlaneBundle ℝ X) (x : X) :
    Nonempty (Triv B (fun _ : Y => x) (B.rank x)) := by
  let b : Level B.rank (B.rank x) := ⟨x,rfl⟩
  let P := B.part (B.rank x)
  let L := (PlaneBundle.coordinates P _ (B.dimension (B.rank x))).symm.trans
    (VectorBundle.continuousLinearEquivAt ℝ P.F P.E b).symm
  refine ⟨⟨fun _ => L.toLinearEquiv, ?_⟩⟩
  exact continuous_sigmaMk.comp ((FiberBundle.continuous_totalSpaceMk P.F P.E b).comp
    (L.continuous.comp continuous_snd))

def shrink (j : ℕ) : C(Time × Disk j, Disk j) where
  toFun z := ⟨z.1.val • z.2.val, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg z.1.property.1]
    have h := z.2.property
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact (mul_le_of_le_one_left (norm_nonneg _) z.1.property.2).trans h⟩
  continuous_toFun := (continuous_fst.subtype_val.smul continuous_snd.subtype_val).subtype_mk _

lemma diskFrame (B : PlaneBundle ℝ X) (g : C(Disk q,X)) :
    ∃ k, Nonempty (Triv B g k) := by
  obtain ⟨D⟩ := constantFrame (Y := Disk q) B (g (center q))
  obtain ⟨F,_⟩ := extendFrame D (g.comp (shrink q)) (fun y => by
    change g _ = g _
    exact congrArg g (Subtype.ext (zero_smul ℝ y.val).symm))
  obtain ⟨L,_⟩ := replaceBase (reindex F (fun y : Disk q => (1,y))
    (continuous_const.prodMk continuous_id)) g (fun y => by
      change g _ = g _
      exact congrArg g (Subtype.ext (one_smul ℝ y.val)))
  exact ⟨_,⟨L⟩⟩

lemma shrink_zero (y : Disk r) : shrink r (0,y) = center r :=
  Subtype.ext (zero_smul ℝ y.val)
lemma shrink_one (y : Disk r) : shrink r (1,y) = y :=
  Subtype.ext (one_smul ℝ y.val)

def core {M : Manifold} (a : Tube M q r) : C(Sphere q,M) :=
  ⟨fun x => attach a (x,center r),
    a.embedded.continuous.comp (continuous_id.prodMk continuous_const)⟩

def collar (c : ClassData R q) (a : Tube R.M q r)
    (h : c.e.Homotopy (core a)) :
    (c.e.comp (ContinuousMap.fst : C(Face q r,Sphere q))).Homotopy
      (⟨attach a,a.embedded.continuous⟩ : C(Face q r,R.M)) := by
  let m := (core a).comp (ContinuousMap.fst : C(Face q r,Sphere q))
  refine ContinuousMap.Homotopy.trans (f₁ := m) ?_ ?_
  · exact ⟨⟨fun z => h (z.1,z.2.1), h.continuous.comp
      (continuous_fst.prodMk continuous_snd.fst)⟩,fun p => h.apply_zero p.1,
        fun p => h.apply_one p.1⟩
  · refine ⟨⟨fun z => attach a (z.2.1,shrink r (z.1,z.2.2)),
      a.embedded.continuous.comp (continuous_snd.fst.prodMk
        ((shrink r).continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩,?_,?_⟩
    · intro p
      change attach a (_, shrink r (0,_)) = _
      rw [shrink_zero]
      rfl
    · intro p
      change attach a (_, shrink r (1,_)) = _
      rw [shrink_one]
      rfl

lemma collarFrames (c : ClassData R q) (D : Triv (target R) c.g k)
    (a : Tube R.M q r) (h : c.e.Homotopy (core a)) :
    ∃ (T : Triv (target R) (fun z => R.f (collar c a h z)) k)
      (F : Triv (target R) (fun p => R.f (attach a p)) k),
      (∀ p w, (target R).point _ (T.coord (0,p) w) =
        (target R).point _ (D.coord (rim p.1) w)) ∧
      ∀ p w, (target R).point _ (T.coord (1,p) w) =
        (target R).point _ (F.coord p w) := by
  let H := collar c a h
  let d := reindex D (fun p : Face q r => rim p.1)
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
  obtain ⟨T,hT⟩ := extendFrame d (R.f.comp H.toContinuousMap)
    (fun p => (c.matchesRim p.1).trans (congrArg R.f (H.apply_zero p).symm))
  obtain ⟨F,hF⟩ := replaceBase (reindex T (fun p : Face q r => (1,p))
    (continuous_const.prodMk continuous_id)) (fun p => R.f (attach a p))
    (fun p => congrArg R.f (H.apply_one p))
  exact ⟨T,F,hT,fun p w => (hF p w).symm⟩

lemma avoidBoundary {m : ℕ} {M : Manifold} (a : Fin m → Tube M q r) :
    ∃ U : Set M, IsOpen U ∧ bd M ⊆ U ∧ ∀ i p, attach (a i) p ∉ U := by
  let K := ⋃ i, Set.range (attach (a i))
  have hc : IsCompact K := isCompact_iUnion fun i => isCompact_range (a i).embedded.continuous
  refine ⟨Kᶜ,hc.isClosed.isOpen_compl,?_,fun i p hp =>
    hp (Set.mem_iUnion.mpr ⟨i,p,rfl⟩)⟩
  intro x hx h
  obtain ⟨i,p,rfl⟩ := Set.mem_iUnion.mp h
  exact (M.model.isBoundaryPoint_iff_not_isInteriorPoint _).mp hx ((a i).inside p)

def zeroSection (q r : ℕ) : C(Sphere q,Face q r) :=
  ⟨fun x => (x,center r),continuous_id.prodMk continuous_const⟩

/-- Any null homotopy over the core suffices. Append the fiber contraction
in reverse to recover the exact prescribed values over the full face. -/
def expand (L : C(Face q r,Y)) (l : Y)
    (h : (ContinuousMap.const _ l).Homotopy (L.comp (zeroSection q r))) :
    (ContinuousMap.const _ l).Homotopy L := by
  refine (h.compContinuousMap ContinuousMap.fst).trans ?_
  refine ⟨⟨fun z => L (z.2.1,shrink r (z.1,z.2.2)),
    L.continuous.comp (continuous_snd.fst.prodMk
      ((shrink r).continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩,?_,?_⟩
  · intro p
    change L (_,shrink r (0,_)) = _
    rw [shrink_zero]
    rfl
  · intro p
    change L (_,shrink r (1,_)) = _
    rw [shrink_one]

open scoped Manifold ContDiff InnerProductSpace
abbrev Comparison (R : Representative n A) (q r k : ℕ) :=
  {L : ((E q × E r) × V k) →L[ℝ] (ℝ × V R.b.ambient) // Function.Bijective L}

def Compatible (a : Tube R.M q r)
    (F : Triv (target R) (fun p => R.f (attach a p)) k)
    (L : C(Face q r,Comparison R q r k)) : Prop :=
  ∀ p u v w, let s := inner ℝ p.1.val u
    (L p).val ((u,v),w) = (-s,
      derivative R.M R.b.emb (attach a p)
        (mfderiv 𝓘(ℝ,E q × E r) R.M.model a.ext (p.1.val,p.2.val)
          (u - s • p.1.val,v)) +
      ((R.b.iso (attach a p)).symm (F.coord p w)).val)

lemma extensionOfCore (c : ClassData R q) (D : Triv (target R) c.g k)
    (a : Tube R.M q r) (h : c.e.Homotopy (core a))
    (T : Triv (target R) (fun z => R.f (collar c a h z)) k)
    (F : Triv (target R) (fun p => R.f (attach a p)) k)
    (initial : ∀ p w, (target R).point _ (T.coord (0,p) w) =
      (target R).point _ (D.coord (rim p.1) w))
    (terminal : ∀ p w, (target R).point _ (T.coord (1,p) w) =
      (target R).point _ (F.coord p w))
    (L : C(Face q r,Comparison R q r k)) (hl : Compatible a F L)
    (l : Comparison R q r k)
    (null : (ContinuousMap.const _ l).Homotopy (L.comp (zeroSection q r))) :
    Nonempty (Extension c D a) := by
  let G := expand L l null
  refine ⟨⟨(collar c a h).toContinuousMap, (collar c a h).apply_zero,
    (collar c a h).apply_one, T,initial,F,terminal,
    fun t p => LinearEquiv.ofBijective (G (t,p)).val.toLinearMap (G (t,p)).property,
    ?_,?_,?_⟩⟩
  · exact ((G.continuous.comp continuous_fst).subtype_val).clm_apply continuous_snd
  · intro p p'
    apply LinearEquiv.ext
    intro z
    exact congrArg (fun b : Comparison R q r k => b.val z)
      ((G.apply_zero p).trans (G.apply_zero p').symm)
  · intro p u v w
    exact (congrArg (fun b : Comparison R q r k => b.val ((u,v),w))
      (G.apply_one p)).trans (hl p u v w)

set_option maxHeartbeats 1000000
def radial {M : Manifold} (a : Tube M q r) (p : Face q r) :
    (E q × E r) →ₗ[ℝ] ℝ × Tangent M (attach a p) where
  toFun z := let s := inner ℝ p.1.val z.1
    (-s, mfderiv 𝓘(ℝ,E q × E r) M.model a.ext (p.1.val,p.2.val)
      (z.1 - s • p.1.val,z.2))
  map_add' z w := by
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right, neg_add, add_smul]
    rw [add_sub_add_comm]
    exact Prod.ext rfl (map_add _ (_,_) (_,_))
  map_smul' t z := by
    simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_right, RingHom.id_apply,
      mul_smul, ← smul_sub]
    exact Prod.ext (mul_neg t _).symm (map_smul (mfderiv 𝓘(ℝ,E q × E r) M.model a.ext (p.1.val,p.2.val)) t (z.1 - inner ℝ p.1.val z.1 • p.1.val,z.2))

lemma radialBijective {M : Manifold} (a : Tube M q r) (p : Face q r)
    (dim : q + r = 1 + M.dim) : Function.Bijective (radial a p) := by
  have hd : Module.finrank ℝ (E q × E r) =
      Module.finrank ℝ (ℝ × Tangent M (attach a p)) := by
    change _ = Module.finrank ℝ (ℝ × (Fin M.dim → ℝ))
    simpa [E,Module.finrank_prod] using dim
  suffices h : Function.Injective (radial a p) from
    ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp h⟩
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,v⟩ hz
  have hu : inner ℝ p.1.val u = 0 := neg_eq_zero.mp (congrArg Prod.fst hz)
  have hv := congrArg Prod.snd hz
  change mfderiv 𝓘(ℝ,E q × E r) M.model a.ext (p.1.val,p.2.val)
    (u - inner ℝ p.1.val u • p.1.val,v) = 0 at hv
  rw [hu,zero_smul,sub_zero] at hv
  obtain ⟨rfl,rfl⟩ := a.immersion p u v hu hv
  rfl


lemma normalColumns (a : Tube R.M q r)
    (F : Triv (target R) (fun p => R.f (attach a p)) k) (w : V k) :
    Continuous fun p => ((R.b.iso (attach a p)).symm (F.coord p w)).val := by
  have hc := (Transport.pull_cont (target R) R.f (attach a) a.embedded.continuous
    (fun p => F.coord p w)).mpr (F.cont.comp (continuous_id.prodMk continuous_const))
  exact R.b.inverse.comp hc

lemma tangentColumns (a : Tube R.M q r) (u : E q) (v : E r) :
    Continuous fun p => derivative R.M R.b.emb (attach a p) (radial a p (u,v)).2 := by
  let f := R.b.emb ∘ a.ext
  let i := fun p : Face q r => (p.1.val,p.2.val)
  have hi : Continuous i := continuous_fst.subtype_val.prodMk continuous_snd.subtype_val
  have hd : Continuous fun p => fderiv ℝ f (i p) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (((R.b.regular.1 _).comp (i p) (a.regular p)).contDiffAt.continuousAt_fderiv
      (by simp)).comp hi.continuousAt
  have hs : Continuous fun p : Face q r => inner ℝ p.1.val u :=
    continuous_fst.subtype_val.inner continuous_const
  apply (hd.clm_apply ((continuous_const.sub (hs.smul continuous_fst.subtype_val)).prodMk
    (continuous_const (y := v)))).congr
  intro p
  have he := mfderiv_comp (i p) (R.b.regular.1.mdifferentiable (by simp) _)
    ((a.regular p).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  exact congrArg (fun L : (E q × E r) →L[ℝ] V R.b.ambient =>
    L (u - inner ℝ p.1.val u • p.1.val,v)) he

lemma comparisonExists (a : Tube R.M q r)
    (F : Triv (target R) (fun p => R.f (attach a p)) k)
    (dim : q + r = 1 + R.M.dim) :
    ∃ L, Compatible a F L := by
  let := R.compact
  choose J hJ using ((NormalBundles.ambient R.M).2 _ _ R.b.regular).2
  let L (p : Face q r) :=
    (((LinearEquiv.ofBijective (radial a p) (radialBijective a p dim)).prodCongr
      ((F.coord p).trans (R.b.iso (attach a p)).symm)).trans
      (LinearEquiv.prodAssoc ℝ _ _ _)).trans
      ((LinearEquiv.refl ℝ ℝ).prodCongr (J (attach a p)))
  let C (p : Face q r) := (L p).toLinearMap.toContinuousLinearMap
  have hC : Continuous C := by
    apply continuous_clm_apply.mpr
    rintro ⟨⟨u,v⟩,w⟩
    have hs : Continuous fun p : Face q r => inner ℝ p.1.val u :=
      continuous_fst.subtype_val.inner continuous_const
    apply (hs.neg.prodMk ((tangentColumns a u v).add (normalColumns a F w))).congr
    intro p
    exact Prod.ext rfl (hJ _ _ _).symm
  refine ⟨⟨fun p => ⟨C p,(L p).bijective⟩,hC.subtype_mk _⟩,?_⟩
  intro p u v w
  exact Prod.ext rfl (hJ _ _ _)

/-- The only framing test needed is on the zero section. The comparison
is determined by the derivative and the transported frame. -/
def CoreFramed (c : ClassData R q) (D : Triv (target R) c.g k)
    (a : Tube R.M q r) (h : c.e.Homotopy (core a)) : Prop :=
  ∀ (T : Triv (target R) (fun z => R.f (collar c a h z)) k)
    (F : Triv (target R) (fun p => R.f (attach a p)) k),
    (∀ p w, (target R).point _ (T.coord (0,p) w) =
      (target R).point _ (D.coord (rim p.1) w)) →
    (∀ p w, (target R).point _ (T.coord (1,p) w) =
      (target R).point _ (F.coord p w)) →
    ∀ L, Compatible a F L →
      ∃ l, (ContinuousMap.const _ l).Homotopic (L.comp (zeroSection q r))

lemma extendFramed (c : ClassData R q) (D : Triv (target R) c.g k)
    (a : Tube R.M q r) (h : c.e.Homotopy (core a)) (dim : q + r = 1 + R.M.dim)
    (hf : CoreFramed c D a h) : Nonempty (Extension c D a) := by
  obtain ⟨T,F,ht,hf'⟩ := collarFrames c D a h
  obtain ⟨L,hl⟩ := comparisonExists a F dim
  obtain ⟨l,⟨H⟩⟩ := hf T F ht hf' L hl
  exact extensionOfCore c D a h T F ht hf' L hl l H

lemma realizationOfFramedTubes
    (make : ∀ {X : TopCat.{0}} {A : Oriented X} {n : ℕ} (R : Representative n A)
      (q : ℕ), 1 ≤ q → 2 * (q-1) < n →
      ∀ m (c : Fin m → ClassData R q) (k : Fin m → ℕ)
        (D : ∀ i, Triv (target R) (c i).g (k i)),
      ∃ a : Fin m → Tube R.M q (n-(q-1)),
        Function.Injective (fun z : Fin m × Face q (n-(q-1)) => attach (a z.1) z.2) ∧
        ∀ i, ∃ h, CoreFramed (c i) (D i) (a i) h) : CoreSpec.realization := by
  intro X A n R q hq hn m c
  refine ⟨fun i => diskFrame (target R) (c i).g,?_⟩
  intro k D
  obtain ⟨a,ha,hf⟩ := make R q hq hn m c k D
  obtain ⟨U,hu,hb,hd⟩ := avoidBoundary a
  refine ⟨a,U,hu,hb,hd,ha,fun i => ?_⟩
  obtain ⟨h,hh⟩ := hf i
  exact extendFramed _ _ _ h (by rw [R.dim]; omega) hh


open scoped Topology Function

lemma separateImages {m : ℕ} {P M : Manifold} [CompactSpace P] [CompactSpace M]
    (f : Fin m → C(P,M)) (hf : Function.Injective (fun z : Fin m × P => f z.1 z.2)) :
    ∃ U : Fin m → Set M, (∀ i, IsOpen (U i) ∧ Set.range (f i) ⊆ U i) ∧
      Pairwise (Disjoint on U) := by
  have hc (i : Fin m) := (isCompact_range (f i).continuous).isClosed
  have hd : Pairwise (Disjoint on fun i => 𝓝ˢ (Set.range (f i))) := by
    intro i j hij
    apply disjoint_nhdsSet_nhdsSet (hc i) (hc j)
    rw [Set.disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    exact hij (congrArg Prod.fst (hf (a₁ := (i,x)) (a₂ := (j,y)) hy.symm))
  exact hd.exists_mem_filter_basis_of_disjoint (fun i => hasBasis_nhdsSet (Set.range (f i)))

/-- Remaining local construction, with an already embedded core.
The neighborhood is arbitrary, so simultaneous choices can be disjoint. -/
def SingleTube : Prop :=
  ∀ {X : TopCat.{0}} {A : Oriented X} {n : ℕ} (R : Representative n A)
    (d : ℕ), 2 * d < n →
    ∀ (c : ClassData R (d+1)) (k : ℕ) (D : Triv (target R) c.g k)
      (f : C((roundSphere d).carrier,R.M)),
    Embedding (roundSphere d) R.M f →
    (∀ x, f x ∈ R.M.model.interior R.M) →
    c.e.Homotopic (f.comp ⟨sphereCoordinates d,(sphereCoordinates d).continuous⟩) →
    ∀ U : Set R.M, IsOpen U → Set.range f ⊆ U →
    ∃ a : Tube R.M (d+1) (n-d), (∀ p, attach a p ∈ U) ∧
      ∃ h, CoreFramed c D a h

lemma realizationOfSingleTube (single : SingleTube) : CoreSpec.realization := by
  apply realizationOfFramedTubes
  intro X A n R q hq hn m c k D
  cases q with
  | zero => omega
  | succ d =>
    have : CompactSpace R.M := R.compact
    have : CompactSpace (roundSphere d) :=
      isCompact_univ_iff.mp ((isCompact_range (sphereCoordinates d).continuous).of_isClosed_subset
        isClosed_univ (fun x _ => (sphereCoordinates d).surjective x))
    obtain ⟨f,hf,he⟩ := sphereEmbeddings R.M (d := d) (by rw [R.dim]; exact hn)
      (fun i => (c i).e)
    obtain ⟨U,hu,hd⟩ := separateImages (P := roundSphere d) (M := R.M) f hf
    choose a ha hh using fun i =>
      single R d hn (c i) (k i) (D i) (f i) (he i).1 (he i).2.1 (he i).2.2
        (U i) (hu i).1 (hu i).2
    refine ⟨a,?_,hh⟩
    rintro ⟨i,p⟩ ⟨j,s⟩ h
    change attach (a i) p = attach (a j) s at h
    by_cases eq : i = j
    · subst j
      exact congrArg (Prod.mk i) ((a i).embedded.injective h)
    exact False.elim (Set.disjoint_left.mp (hd eq) (ha i p) (h.symm ▸ ha j s))

end IndexGeometry.TOP08.RelativeCore
end

noncomputable section
namespace IndexGeometry.TOP08.RelativeCore.Completion
open JointTopology.Bundles.Stages P202Specs.Topology P202.Topology
open P202.Topology.DiskBoundaryFilling
open scoped InnerProductSpace unitInterval
open private move from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ColumnRange
variable {d n b : ℕ} {X : Type} [TopologicalSpace X]
set_option maxHeartbeats 800000

lemma zeroDiscrete : DiscreteTopology (UnitSphere 1) := by
  let f : UnitSphere 1 → ℝ := fun x => x.val 0
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    ext i
    rw [Subsingleton.elim i 0]
    exact h
  have h : (Set.range f).Finite := by
    apply (Set.finite_singleton (1:ℝ) |>.insert (-1)).subset
    rintro _ ⟨x,rfl⟩
    have e := EuclideanSpace.real_norm_sq_eq x.val
    rw [mem_sphere_zero_iff_norm.mp x.property, one_pow, Fin.sum_univ_one] at e
    rcases sq_eq_one_iff.mp e.symm with h|h
    · exact Or.inr h
    · exact Or.inl h
  have : Finite (Set.range f) := h
  have : Finite (UnitSphere 1) := Finite.of_injective (Set.rangeFactorization f)
    (fun _ _ h => hf (congrArg Subtype.val h))
  infer_instance

lemma nullStiefel (hd : d < n-b) (a : C(UnitSphere (d+1),V ℝ n b)) :
    a.Nullhomotopic := by
  have hc := Columns.prove_stiefel n b (by omega)
  cases d with
  | zero =>
    let := zeroDiscrete
    let := hc.2.1 hd
    obtain ⟨v⟩ := hc.1
    let p := fun x => (PathConnectedSpace.joined (a x) v).some
    have hp : Continuous (fun x => (p x : C(I,V ℝ n b))) := continuous_of_discreteTopology
    exact ⟨v,⟨⟨⟨fun z => p z.2 z.1,(hp.comp continuous_snd).eval continuous_fst⟩,
      fun x => (p x).source,fun x => (p x).target⟩⟩⟩
  | succ d =>
    let q := cubeSpherePresentation d
    let m : CubeMap (d+1) (a q.pole) :=
      ⟨a.comp q.map, fun z hz => congrArg a (q.boundary z hz)⟩
    exact sphere_null_of_cube_null q a m (fun _ => rfl)
      ((P202.Topology.higherClassEquality _ _ _ m GenLoop.const).mp
        ((hc.2.2 d hd (a q.pole)).elim _ _)).some

open InnerProductSpace
abbrev Mono (n b : ℕ) := {f : Fin b → Columns.E n // LinearIndependent ℝ f}
def normalize (f : Mono n b) : V ℝ n b :=
  ⟨gramSchmidtNormed ℝ f.val,gramSchmidtNormed_orthonormal f.property⟩

lemma normalize_cont : Continuous (normalize (n := n) (b := b)) := by
  have h (i : Fin b) : Continuous fun f : Mono n b => gramSchmidt ℝ f.val i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      simp_rw [show ∀ f : Mono n b, gramSchmidt ℝ f.val i = _ from
        fun f => eq_sub_of_add_eq (gramSchmidt_def'' ℝ f.val i).symm]
      have c : Continuous fun f : Mono n b => f.val i :=
        (continuous_apply i).comp continuous_subtype_val
      refine c.sub (continuous_finsetSum _ fun j hj => ?_)
      have t := ih j (Finset.mem_Iio.mp hj)
      exact ((t.inner (𝕜 := ℝ) c).div ((RCLike.continuous_ofReal.comp t.norm).pow 2)
        (fun f => pow_ne_zero _ (RCLike.ofReal_ne_zero.mpr
          (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j f.property))))).smul t
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  simp only [gramSchmidtNormed,RCLike.ofReal_real_eq_id,id_eq]
  exact ((h i).norm.inv₀ (fun f => norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i f.property))).smul (h i)


def mix (f : Mono n b) (t : I) (i : Fin b) :=
  (1-t.val) • f.val i + t.val • (normalize f).val i

lemma mix_diag (f : Mono n b) (t : I) (j : Fin b) :
    0 < inner ℝ (gramSchmidt ℝ f.val j) (mix f t j) := by
  let g := gramSchmidt ℝ f.val
  have hv : inner ℝ (g j) (f.val j) = ‖g j‖^2 := by
    conv_lhs => rhs; rw [gramSchmidt_def'' ℝ f.val j]
    rw [inner_add_right, inner_sum, Finset.sum_eq_zero, add_zero, real_inner_self_eq_norm_sq]
    intro i hi
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ f.val (Finset.mem_Iio.mp hi).ne',mul_zero]
  have hp := norm_pos_iff.mpr (gramSchmidt_ne_zero j f.property)
  change 0 < ‖g j‖ at hp
  change 0 < inner ℝ (g j) ((1-t.val) • f.val j + t.val • ((‖g j‖ : ℝ)⁻¹ • g j))
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, hv,
    real_inner_self_eq_norm_sq]
  rcases t.property.2.eq_or_lt with ht|ht
  · rw [ht]; simp only [sub_self,zero_mul,zero_add,one_mul]; positivity
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) (by positivity))
    (mul_nonneg t.property.1 (by positivity))

lemma mix_independent (f : Mono n b) (t : I) : LinearIndependent ℝ (mix f t) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  by_contra hi
  let S := Finset.univ.filter fun j => g j ≠ 0
  have ne : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := S.max' ne
  have hj := (Finset.mem_filter.mp (S.max'_mem ne)).2
  apply mul_ne_zero hj (mix_diag f t j).ne'
  have eq := congrArg (inner ℝ (gramSchmidt ℝ f.val j)) h
  rw [inner_sum,inner_zero_right,Finset.sum_eq_single j] at eq
  · rwa [inner_smul_right] at eq
  · intro l _ hl
    by_cases h0 : g l = 0
    · simp [h0]
    have lt : l < j := lt_of_le_of_ne (Finset.le_max' S l
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩)) hl
    simp only [mix,normalize,gramSchmidtNormed,inner_add_right,inner_smul_right,
      gramSchmidt_inv_triangular ℝ f.val lt,gramSchmidt_orthogonal ℝ f.val hl.symm,
      mul_zero,add_zero]
  · simp

def forget : C(V ℝ n b,Mono n b) :=
  ⟨fun a => ⟨a.val,a.property.linearIndependent⟩, continuous_subtype_val.subtype_mk _⟩

lemma nullMono (hd : d < n-b) (a : C(UnitSphere (d+1),Mono n b)) :
    a.Nullhomotopic := by
  let u : C(UnitSphere (d+1),V ℝ n b) := ⟨_,normalize_cont.comp a.continuous⟩
  obtain ⟨v,⟨h⟩⟩ := nullStiefel hd u
  refine ⟨forget v,⟨ContinuousMap.Homotopy.trans (f₁ := forget.comp u) ?_
    ((ContinuousMap.Homotopy.refl forget).comp h)⟩⟩
  refine ⟨⟨fun z => ⟨mix (a z.2) z.1,mix_independent _ _⟩,?_⟩,?_,?_⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have c : Continuous fun z : I × UnitSphere (d+1) => (a z.2).val i :=
      (continuous_apply i).comp (a.continuous.comp continuous_snd).subtype_val
    have e : Continuous fun z : I × UnitSphere (d+1) => (u z.2).val i :=
      (continuous_apply i).comp (u.continuous.comp continuous_snd).subtype_val
    exact ((continuous_const.sub continuous_fst.subtype_val).smul c).add
      (continuous_fst.subtype_val.smul e)
  · intro x
    exact Subtype.ext (funext fun i => show mix (a x) 0 i = _ by simp [mix])
  · intro x
    exact Subtype.ext (funext fun i => show mix (a x) 1 i = _ by simp [mix]; rfl)

lemma liftPath [CompactSpace X] (a : C(I × X,V ℝ n b)) (v : V ℝ n b)
    (h0 : ∀ x, a (0,x) = v) :
    ∃ T : C(I × X,Columns.Orth n), (∀ x w, Columns.iso (T (0,x)) w = w) ∧
      ∀ z i, Columns.iso (T z) (v.val i) = (a z).val i := by
  have h : (ContinuousMap.const _ v).HomotopicRel a {z | z.1 = 0} := by
    refine ⟨⟨⟨⟨fun p => a (p.1 * p.2.1,p.2.2),
      a.continuous.comp ((continuous_fst.mul continuous_snd.fst).prodMk continuous_snd.snd)⟩,
      ?_,?_⟩,?_⟩⟩
    · intro z
      change a (0 * z.1,z.2) = v
      rw [zero_mul,h0]
    · intro z
      change a (1 * z.1,z.2) = _
      rw [one_mul]
    · intro t z hz
      change a (t * z.1,z.2) = v
      rw [show z.1 = 0 from hz,mul_zero,h0]
  obtain ⟨T,_,fixed,last⟩ := move h
  exact ⟨⟨fun z => T (1,z),T.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun x => fixed 1 (0,x) rfl,last⟩


variable {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

open Submodule

lemma complementPath [CompactSpace X]
    (a : C(I × X,Mono n b)) (v : Mono n b) (h0 : ∀ x, a (0,x) = v)
    (dim : Module.finrank ℝ H = n-b) :
    ∃ B : I × X → H →ₗ[ℝ] Columns.E n,
      (∀ w, Continuous fun z => B z w) ∧ (∀ x y, B (0,x) = B (0,y)) ∧
      ∀ z, Function.Injective (B z) ∧
        ∀ w, B z w ∈ (span ℝ (Set.range (a z).val))ᗮ := by
  let g : C(I × X,V ℝ n b) := ⟨_,normalize_cont.comp a.continuous⟩
  obtain ⟨T,hT,he⟩ := liftPath g (normalize v) (fun x => congrArg normalize (h0 x))
  obtain ⟨W,hW,⟨L⟩⟩ := Columns.perpendicularCoordinates (normalize v)
  let J := (LinearEquiv.ofFinrankEq H (Columns.E (n-b))
    (dim.trans finrank_euclideanSpace_fin.symm)).trans L.symm.toLinearEquiv
  let B (z : I × X) := (Columns.iso (T z)).toLinearEquiv.toLinearMap.comp
    (W.subtype.comp J.toLinearMap)
  refine ⟨B,?_,?_,?_⟩
  · intro w
    have ct : Continuous (Columns.op ∘ T) := continuous_induced_rng.mp T.continuous
    exact ct.clm_apply (continuous_const (y := (J w).val))
  · intro x y
    exact LinearMap.ext fun w => (hT x (J w).val).trans (hT y (J w).val).symm
  intro z
  refine ⟨(Columns.iso (T z)).injective.comp (Subtype.val_injective.comp J.injective),?_⟩
  intro w
  have eq : span ℝ (Set.range (g z).val) = span ℝ (Set.range (a z).val) :=
    (span_gramSchmidtNormed_range (𝕜 := ℝ) (a z).val).trans (span_gramSchmidt ℝ _)
  rw [← eq]
  have hh : (J w).val ∈ Columns.perp (normalize v) := hW ▸ (J w).property
  intro u hu
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    rw [← he z i]
    exact ((Columns.iso (T z)).inner_map_map _ _).trans (hh i)
  | zero => simp
  | add x y _ _ hx hy => simp [inner_add_left,hx,hy]
  | smul r x _ hx => simp [inner_smul_left,hx]

omit [FiniteDimensional ℝ F] in
lemma constrCont (p : Module.Basis (Fin b) ℝ F) (a : C(X,Mono n b)) (w : F) :
    Continuous fun z => p.constr ℝ (a z).val w := by
  simp_rw [Module.Basis.constr_apply, Finsupp.sum]
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
    a.continuous.subtype_val).const_smul ((p.repr w) i)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
lemma jointInjective (p : Module.Basis (Fin b) ℝ F) (a : Mono n b)
    (B : H →ₗ[ℝ] Columns.E n) (hb : Function.Injective B)
    (hp : ∀ w, B w ∈ (span ℝ (Set.range a.val))ᗮ) :
    Function.Injective ((p.constr ℝ a.val).coprod B) := by
  let L := p.constr ℝ a.val
  have hi : Function.Injective L := by
    apply LinearMap.injective_of_linearIndependent p.span_eq
    simpa only [Function.comp_def,L,Module.Basis.constr_basis] using a.property
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,w⟩ h
  change L u + B w = 0 at h
  have hm : B w ∈ span ℝ (Set.range a.val) := by
    rw [← p.constr_range ℝ,eq_neg_of_add_eq_zero_right h]
    exact (LinearMap.range L).neg_mem ⟨u,rfl⟩
  have hw : B w = 0 := inner_self_eq_zero.mp (hp w _ hm)
  rw [hw,add_zero] at h
  exact Prod.ext (hi (h.trans (map_zero L).symm)) (hb (hw.trans (map_zero B).symm))

/-- Complete a prescribed partial frame over the sphere to a full frame
which is homotopic through isomorphisms to one constant matrix. -/
theorem complete (A : C(UnitSphere (d+1), F →L[ℝ] G))
    (hi : ∀ x, Function.Injective (A x))
    (dim : Module.finrank ℝ F + Module.finrank ℝ H = Module.finrank ℝ G)
    (hd : d < Module.finrank ℝ H) :
    ∃ L : C(I × UnitSphere (d+1), (F × H) →L[ℝ] G),
      (∀ z, Function.Bijective (L z)) ∧
      (∀ x y, L (0,x) = L (0,y)) ∧ ∀ x u, L (1,x) (u,0) = A x u := by
  let n := Module.finrank ℝ G
  let b := Module.finrank ℝ F
  let J : G ≃L[ℝ] Columns.E n := ContinuousLinearEquiv.ofFinrankEq
    (finrank_euclideanSpace_fin.symm)
  let p := Module.finBasis ℝ F
  let a : C(UnitSphere (d+1),Mono n b) := ⟨fun x =>
    ⟨fun i => J (A x (p i)),p.linearIndependent.map'
      (J.toLinearEquiv.toLinearMap.comp (A x).toLinearMap)
        (LinearMap.ker_eq_bot.mpr (J.injective.comp (hi x)))⟩,
    (continuous_pi fun i => J.continuous.comp
      (A.continuous.clm_apply (continuous_const (y := p i)))).subtype_mk _⟩
  have dim' : Module.finrank ℝ H = n-b := by unfold n b; omega
  obtain ⟨v,⟨h⟩⟩ := nullMono (hd.trans_eq dim') a
  let k := h.symm
  obtain ⟨B,cB,hB,iB⟩ := complementPath k.toContinuousMap v k.apply_zero dim'
  let D z := (p.constr ℝ (k z).val).coprod (B z)
  let L z := (J.symm.toLinearEquiv.toLinearMap.comp (D z)).toContinuousLinearMap
  have cL : Continuous L := by
    apply continuous_clm_apply.mpr
    rintro ⟨u,w⟩
    exact J.symm.continuous.comp ((constrCont p k.toContinuousMap u).add (cB w))
  refine ⟨⟨L,cL⟩,?_,?_,?_⟩
  · intro z
    have inj : Function.Injective (L z).toLinearMap :=
      J.symm.injective.comp (jointInjective p (k z) (B z) (iB z).1 (iB z).2)
    exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Module.finrank_prod.trans dim)).mp inj⟩
  · intro x y
    change L (0,x) = L (0,y)
    unfold L D
    rw [k.apply_zero,k.apply_zero,hB x y]
    rfl
  · intro x u
    have eq : p.constr ℝ (a x).val =
        J.toLinearEquiv.toLinearMap.comp (A x).toLinearMap := by
      apply p.ext
      intro i
      rw [Module.Basis.constr_basis]
      rfl
    change J.symm (p.constr ℝ (k (1,x)).val u + B (1,x) 0) = _
    rw [k.apply_one,map_zero,add_zero,eq]
    exact J.symm_apply_apply _
end IndexGeometry.TOP08.RelativeCore.Completion
end

noncomputable section
namespace IndexGeometry.TOP08.RelativeCore.Completion
open scoped Manifold ContDiff Topology unitInterval
variable {d : ℕ} {F G H V : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

open Set Filter

omit [FiniteDimensional ℝ F] in
lemma ambientSelection {S : Set V} (hS : IsClosed S)
    (T : S → Set F) (conv : ∀ x, Convex ℝ (T x))
    (loc : ∀ x, ∃ v, ∀ᶠ y in 𝓝 x, v ∈ T y) :
    ∃ g : V → F, ContDiff ℝ ∞ g ∧ ∀ x : S, g x.val ∈ T x := by
  let U (x : V) := {w | ∀ hx : x ∈ S, w ∈ T ⟨x,hx⟩}
  have hU (x : V) : Convex ℝ (U x) := by
    intro a ha b hb s t hs ht hst h
    exact conv ⟨x,h⟩ (ha h) (hb h) hs ht hst
  have hl (x : V) : ∃ w, ∀ᶠ y in 𝓝 x, w ∈ U y := by
    by_cases h : x ∈ S
    · obtain ⟨v,hv⟩ := loc ⟨x,h⟩
      obtain ⟨W,hw,hw'⟩ := (mem_nhds_subtype S ⟨x,h⟩ _).mp hv
      refine ⟨v,?_⟩
      filter_upwards [hw] with y hy
      exact fun h => hw' (a := ⟨y,h⟩) hy
    refine ⟨0,?_⟩
    filter_upwards [hS.isOpen_compl.mem_nhds h] with y hy
    exact fun h => (hy h).elim
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (n := ⊤) 𝓘(ℝ,V) hU hl
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,fun x => hg x.val x.property⟩


variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
open ContinuousLinearMap
set_option maxHeartbeats 600000

/-- Smoothly choose parameters producing the required complementary columns
modulo the prescribed columns. Only the response in the quotient matters. -/
lemma selectParameters {S : Set Z} (hS : IsClosed S) [CompactSpace S]
    (A : C(S,F →L[ℝ] G)) (R : C(S,V →L[ℝ] G)) (B : C(S,H →L[ℝ] G))
    (full : ∀ x, Function.Injective ((A x).coprod (B x)))
    (onto : ∀ x, Function.Surjective ((A x).coprod (R x))) :
    ∃ P : Z → H →L[ℝ] V, ContDiff ℝ ∞ P ∧ ∀ (x : S) (t : I),
      Function.Injective ((A x).coprod
        ((1-t.val) • B x + t.val • ((R x).comp (P x.val)))) := by
  let L x := (A x).coprod (B x)
  have cL : Continuous L := continuous_clm_apply.mpr fun w =>
    (A.continuous.clm_apply continuous_const).add (B.continuous.clm_apply continuous_const)
  obtain ⟨δ,hδ,hth⟩ := (isCompact_range cL).exists_thickening_subset_open
    ContinuousLinearMap.isOpen_injective (Set.range_subset_iff.mpr full)
  let π := ContinuousLinearMap.snd ℝ F H
  let D x := (A x).coprod (R x)
  have cD : Continuous D := continuous_clm_apply.mpr fun w =>
    (A.continuous.clm_apply continuous_const).add (R.continuous.clm_apply continuous_const)
  let test (x : S) : (H →L[ℝ] F × V) →ₗ[ℝ] (F × H →L[ℝ] G) :=
    { toFun := fun p => ((D x).comp p).comp π
      map_add' := by intros; apply ContinuousLinearMap.ext; intro; simp
      map_smul' := by intros; apply ContinuousLinearMap.ext; intro; simp }
  let T (x : S) := test x ⁻¹' Metric.ball ((B x).comp π) δ
  have loc (x : S) : ∃ p, ∀ᶠ y in 𝓝 x, p ∈ T y := by
    obtain ⟨J,hJ⟩ := (D x).toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (onto x))
    let p := J.toContinuousLinearMap.comp (B x)
    have e : test x p = (B x).comp π := by
      apply ContinuousLinearMap.ext
      intro z
      exact DFunLike.congr_fun hJ (B x z.2)
    have c : Continuous fun y => test y p := (cD.clm_comp continuous_const).clm_comp continuous_const
    refine ⟨p, (isOpen_lt (c.dist (B.continuous.clm_comp (continuous_const (y := π))))
      (continuous_const (y := δ))).eventually_mem ?_⟩
    change dist (test x p) ((B x).comp π) < δ
    rwa [e,dist_self]
  obtain ⟨p,cp,hp⟩ := ambientSelection hS T
    (fun x => (convex_ball _ _).linear_preimage (test x)) loc
  let pr := ContinuousLinearMap.snd ℝ F V
  refine ⟨fun z => pr.comp (p z),
    ((ContinuousLinearMap.compL ℝ H (F × V) V pr).contDiff.comp cp),?_⟩
  intro x t
  let E := test x (p x.val) - (B x).comp π
  have he : ‖E‖ < δ := by
    have h : dist (test x (p x.val)) ((B x).comp π) < δ := hp x
    rwa [dist_eq_norm_sub] at h
  have inj : Function.Injective (L x + t.val • E) := by
    apply hth
    apply Metric.mem_thickening_iff.mpr
    refine ⟨L x,Set.mem_range_self x,?_⟩
    rw [dist_eq_norm_sub,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.property.2) he
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,w⟩ h
  have hz : (L x + t.val • E) (u - t.val • (p x.val w).1,w) = 0 := by
    change A x (u - t.val • (p x.val w).1) + B x w +
      t.val • ((A x (p x.val w).1 + R x (p x.val w).2) - B x w) = 0
    change A x u + ((1 - t.val) • B x w + t.val • R x (p x.val w).2) = 0 at h
    rw [map_sub,map_smul,smul_sub,smul_add]
    rw [sub_smul,one_smul] at h
    exact (by abel : _ = A x u + (B x w - t.val • B x w + t.val • R x (p x.val w).2)).trans h
  have e := inj (hz.trans (map_zero _).symm)
  have ew : w = 0 := congrArg Prod.snd e
  subst w
  simpa using e

open P202.Topology.DiskBoundaryFilling

abbrev IsoSpace (U W : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  {L : U →L[ℝ] W // Function.Bijective L}

/-- For any continuous surjective response modulo the prescribed columns,
smooth parameters give a complement with exactly the prescribed stable class. -/
theorem smoothCompletion (A : C(UnitSphere (d+1),F →L[ℝ] G))
    (R : C(UnitSphere (d+1),V →L[ℝ] G))
    (hi : ∀ x, Function.Injective (A x))
    (onto : ∀ x, Function.Surjective ((A x).coprod (R x)))
    (dim : Module.finrank ℝ F + Module.finrank ℝ H = Module.finrank ℝ G)
    (hd : d < Module.finrank ℝ H) :
    ∃ P : EuclideanSpace ℝ (Fin (d+1)) → H →L[ℝ] V, ContDiff ℝ ∞ P ∧
      ∃ Q : C(UnitSphere (d+1), IsoSpace (F × H) G), Q.Nullhomotopic ∧
        ∀ x u w, (Q x).val (u,w) = A x u + R x (P x.val w) := by
  obtain ⟨L,hL,h0,h1⟩ := complete A hi dim hd
  let B : C(UnitSphere (d+1),H →L[ℝ] G) :=
    ⟨fun x => (L (1,x)).comp (inr ℝ F H),
      (L.continuous.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const⟩
  have e (x) : (A x).coprod (B x) = L (1,x) := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,w⟩
    change A x u + L (1,x) (0,w) = _
    rw [← h1,← map_add]
    simp
  obtain ⟨P,cP,hP⟩ := selectParameters Metric.isClosed_sphere A R B
    (fun x => (e x).symm ▸ (hL (1,x)).1) onto
  let M (z : I × UnitSphere (d+1)) := (A z.2).coprod
    ((1-z.1.val) • B z.2 + z.1.val • ((R z.2).comp (P z.2.val)))
  have cM : Continuous M := by
    apply continuous_clm_apply.mpr
    intro z
    simp only [M,coprod_apply,add_apply,smul_apply,comp_apply]
    have c : Continuous fun p : I × UnitSphere (d+1) => P p.2.val :=
      cP.continuous.comp continuous_snd.subtype_val
    fun_prop
  have bij (z) : Function.Bijective (M z) := by
    have i : Function.Injective (M z).toLinearMap := hP z.2 z.1
    exact ⟨i,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Module.finrank_prod.trans dim)).mp i⟩
  let J : C(I × UnitSphere (d+1),IsoSpace (F × H) G) :=
    ⟨fun z => ⟨M z,bij z⟩,cM.subtype_mk _⟩
  let Q := J.comp (⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩ :
    C(UnitSphere (d+1), I × UnitSphere (d+1)))
  refine ⟨P,cP,Q,?_,?_⟩
  · have : Nonempty (UnitSphere (d+1)) := by
      exact (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
    obtain ⟨x⟩ := this
    let f : C(UnitSphere (d+1),IsoSpace (F × H) G) :=
      ⟨fun y => ⟨L (1,y),hL _⟩,(L.continuous.comp
        (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    refine ⟨⟨L (0,x),hL _⟩,ContinuousMap.Homotopic.symm
      (ContinuousMap.Homotopic.trans (g := f) ?_ ?_)⟩
    · exact ⟨⟨⟨fun z => ⟨L z,hL z⟩,L.continuous.subtype_mk _⟩,
        fun y => Subtype.ext (h0 y x), fun _ => rfl⟩⟩
    · refine ⟨⟨J,?_,fun _ => rfl⟩⟩
      intro y
      apply Subtype.ext
      change M (0,y) = L (1,y)
      simpa [M] using e y
  · intro x u w
    change M (1,x) (u,w) = _
    simp [M]
end IndexGeometry.TOP08.RelativeCore.Completion
end

noncomputable section
namespace IndexGeometry.TOP08.RelativeCore
open Set Filter CoreSpec IndexGeometry.GEO12 NormalMapSpec NormalSpec
open scoped ContDiff Manifold Topology InnerProductSpace
set_option maxHeartbeats 650000
section
variable {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

lemma injNear {f : D → G} {x : D} (h : ContDiffAt ℝ ∞ f x)
    (hi : Function.Injective (fderiv ℝ f x)) :
    ∃ U ∈ 𝓝 x, InjOn f U := by
  obtain ⟨j,hj⟩ := (fderiv ℝ f x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let J := j.toContinuousLinearMap
  have h' : HasStrictFDerivAt (J ∘ f) (ContinuousLinearEquiv.refl ℝ D :
      D →L[ℝ] D) x := by
    have e : J.comp (fderiv ℝ f x) = (ContinuousLinearEquiv.refl ℝ D : D →L[ℝ] D) :=
      ContinuousLinearMap.ext fun w => DFunLike.congr_fun hj w
    rw [← e]
    exact J.hasStrictFDerivAt.comp x (h.hasStrictFDerivAt (by simp))
  let e := h'.toOpenPartialHomeomorph (J ∘ f)
  exact ⟨e.source,e.open_source.mem_nhds h'.mem_toOpenPartialHomeomorph_source,
    fun _ hy _ hz he => e.injOn hy hz (congrArg J he)⟩

lemma compactImmersion {f : D → G} {K : Set D} (hk : IsCompact K) (hi : InjOn f K)
    (hd : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hr : ∀ x ∈ K, Function.Injective (fderiv ℝ f x)) :
    ∃ U ∈ 𝓝ˢ K, InjOn f U ∧ ∀ x ∈ U, Function.Injective (fderiv ℝ f x) := by
  let R := {z : D × D | f z.1 = f z.2 → z.1 = z.2}
  have sub : K ×ˢ K ⊆ interior R := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases e : f x = f y
    · obtain rfl : x = y := hi hx hy e
      obtain ⟨U,hU,h⟩ := injNear (hd x hx) (hr x hx)
      exact mem_of_superset (prod_mem_nhds hU hU) fun p hp => h hp.1 hp.2
    · have h₁ : ContinuousAt (fun z : D × D => f z.1) (x,y) :=
        (hd x hx).continuousAt.comp continuousAt_fst
      have h₂ : ContinuousAt (fun z : D × D => f z.2) (x,y) :=
        (hd y hy).continuousAt.comp continuousAt_snd
      filter_upwards [(h₁.prodMk_nhds h₂) (isClosed_diagonal.isOpen_compl.mem_nhds
        (show (f x,f y) ∉ diagonal G from e))] with p hp
      exact fun he => (hp he).elim
  obtain ⟨U,V,hu,hv,su,sv,h⟩ := generalized_tube_lemma hk hk isOpen_interior sub
  have reg : {x | Function.Injective (fderiv ℝ f x)} ∈ 𝓝ˢ K := by
    apply mem_nhdsSet_iff_forall.mpr
    intro x hx
    exact (hd x hx).continuousAt_fderiv (by simp)
      (ContinuousLinearMap.isOpen_injective.mem_nhds (hr x hx))
  exact ⟨_,inter_mem (inter_mem (hu.mem_nhdsSet.mpr su) (hv.mem_nhdsSet.mpr sv)) reg,
    fun x hx y hy => interior_subset (h (a := (x,y)) ⟨hx.1.1,hy.1.2⟩),fun _ hx => hx.2⟩
end

open IndexGeometry.TOP05.BordismSpec
variable {n q r d : ℕ} {M : Manifold}

def withRadius (f : E q × E r → V d) (z : E q × E r) := (‖z.1‖^2,f z)

lemma radiusDerivative {f : E q × E r → V d} {z : E q × E r}
    (h : ContDiffAt ℝ ∞ f z) (u : E q) (v : E r) :
    fderiv ℝ (withRadius f) z (u,v) =
      (2 * inner ℝ z.1 u,fderiv ℝ f z (u,v)) := by
  have a := (hasStrictFDerivAt_norm_sq z.1).hasFDerivAt.comp z
    (ContinuousLinearMap.fst ℝ (E q) (E r)).hasFDerivAt
  have b := a.prodMk (h.differentiableAt (by simp)).hasFDerivAt
  rw [show fderiv ℝ (withRadius f) z = _ from b.fderiv]
  exact Prod.ext (by simp [two_smul,two_mul]) rfl

lemma ambientDeriv {e : M → V d} (he : Embedded M e)
    {a : E q × E r → M} {z : E q × E r}
    (h : ContMDiffAt 𝓘(ℝ,E q × E r) M.model ∞ a z) (v : E q × E r) :
    fderiv ℝ (e ∘ a) z v = derivative M e (a z)
      (mfderiv 𝓘(ℝ,E q × E r) M.model a z v) := by
  have eq := mfderiv_comp z (he.1.mdifferentiable (by simp) _)
    (h.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at eq
  exact DFunLike.congr_fun eq v

def scale (q r : ℕ) (s : ℝ) : E q × E r →L[ℝ] E q × E r :=
  (ContinuousLinearMap.fst ℝ (E q) (E r)).prod (s • ContinuousLinearMap.snd ℝ (E q) (E r))

/-- A local thickness at the zero section can be made uniform. The
extra norm coordinate detects the one radial direction lost on the sphere. -/
lemma shrinkTube {e : M → V d} (he : Embedded M e)
    (a : E q × E r → M) (U : Set M) (hu : IsOpen U)
    (smooth : ∀ x : Sphere q, ∀ᶠ z in 𝓝 (x.val,(0 : E r)),
      ContMDiffAt 𝓘(ℝ,E q × E r) M.model ∞ a z)
    (inside : ∀ x : Sphere q, a (x.val,0) ∈ U ∩ M.model.interior M)
    (inj : Function.Injective fun x : Sphere q => a (x.val,0))
    (imm : ∀ x : Sphere q, ∀ u : E q, ∀ v : E r, inner ℝ x.val u = 0 →
      fderiv ℝ (e ∘ a) (x.val,0) (u,v) = 0 → u = 0 ∧ v = 0) :
    ∃ (t : Tube M q r) (s : ℝ), 0 < s ∧ t.ext = a ∘ scale q r s ∧
      ∀ p, attach t p ∈ U := by
  let j (x : Sphere q) := (x.val,(0 : E r))
  let K := range j
  have hk : IsCompact K := isCompact_range (continuous_subtype_val.prodMk continuous_const)
  let f := e ∘ a
  have df (z) (hz : ContMDiffAt 𝓘(ℝ,E q × E r) M.model ∞ a z) :
      ContDiffAt ℝ ∞ f z := ((he.1 _).comp z hz).contDiffAt
  have hi : InjOn (withRadius f) K := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    exact congrArg j (inj (he.2.1.injective (congrArg Prod.snd h)))
  have hr (z) (hz : z ∈ K) : Function.Injective (fderiv ℝ (withRadius f) z) := by
    obtain ⟨x,rfl⟩ := hz
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,v⟩ h
    rw [radiusDerivative (df _ (smooth x).self_of_nhds)] at h
    have h₁ : (2:ℝ) * inner ℝ x.val u = 0 := congrArg Prod.fst h
    obtain ⟨rfl,rfl⟩ := imm x u v (by simpa using h₁) (congrArg Prod.snd h)
    rfl
  have hs (z) (hz : z ∈ K) : ContDiffAt ℝ ∞ (withRadius f) z := by
    obtain ⟨x,rfl⟩ := hz
    exact (contDiffAt_fst.norm_sq ℝ).prodMk (df _ (smooth x).self_of_nhds)
  obtain ⟨W,hw,hw1,hw2⟩ := compactImmersion hk hi hs hr
  let good := {z | ContMDiffAt 𝓘(ℝ,E q × E r) M.model ∞ a z ∧
    a z ∈ U ∩ M.model.interior M}
  have H : W ∩ good ∈ 𝓝ˢ K := by
    refine inter_mem hw (mem_nhdsSet_iff_forall.mpr ?_)
    rintro _ ⟨x,rfl⟩
    exact inter_mem (smooth x) ((smooth x).self_of_nhds.continuousAt
      ((hu.inter (M.model.isOpen_interior (n := ∞) (by simp))).mem_nhds (inside x)))
  obtain ⟨O,ho,hko,hos⟩ := mem_nhdsSet_iff_exists.mp H
  obtain ⟨δ,hδ,hth⟩ := hk.exists_thickening_subset_open ho hko
  let s := δ/2
  have hpos : 0 < s := half_pos hδ
  let L := scale q r s
  let p (y : Face q r) := (y.1.val,y.2.val)
  have near (y : Face q r) : L (p y) ∈ W ∩ good := by
    apply hos
    apply hth
    refine Metric.mem_thickening_iff.mpr ⟨j y.1,Set.mem_range_self _,?_⟩
    change dist (y.1.val,s • y.2.val) (y.1.val,(0 : E r)) < δ
    rw [Prod.dist_eq,dist_self,dist_zero_right,max_lt_iff,norm_smul,Real.norm_eq_abs,
      abs_of_pos hpos]
    have h := y.2.property
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact ⟨hδ,(mul_le_of_le_one_right hpos.le h).trans_lt (half_lt_self hδ)⟩
  have reg (y : Face q r) : ContMDiffAt 𝓘(ℝ,E q × E r) M.model ∞ (a ∘ L) (p y) :=
    (near y).2.1.comp _ L.contMDiff.contMDiffAt
  have inj' : Function.Injective (fun y : Face q r => a (L (p y))) := by
    intro x y h
    have hh : L (p x) = L (p y) := hw1 (near x).1 (near y).1
      (Prod.ext (by change ‖x.1.val‖^2 = ‖y.1.val‖^2
                    rw [mem_sphere_zero_iff_norm.mp x.1.property,
                      mem_sphere_zero_iff_norm.mp y.1.property]) (congrArg e h))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh))
      (Subtype.ext (smul_right_injective (E r) hpos.ne' (congrArg Prod.snd hh)))
  have cp : Continuous p := continuous_fst.subtype_val.prodMk continuous_snd.subtype_val
  have ca : Continuous (fun y => a (L (p y))) :=
    continuous_iff_continuousAt.mpr fun y => (reg y).continuousAt.comp cp.continuousAt
  refine ⟨⟨a ∘ L,reg,(ca.isClosedEmbedding inj').isEmbedding,fun y => (near y).2.2.2,?_⟩,
    s,hpos,rfl,fun y => (near y).2.2.1⟩
  intro y u v hu hv
  have hz := ambientDeriv he (reg y) (u,v)
  rw [hv,map_zero] at hz
  have hf := df _ (near y).2.1
  change fderiv ℝ (f ∘ L) (p y) (u,v) = 0 at hz
  rw [fderiv_comp _ (hf.differentiableAt (by simp)) L.differentiableAt,
    L.hasFDerivAt.fderiv] at hz
  have hzero : fderiv ℝ (withRadius f) (L (p y)) (u,s • v) = 0 := by
    rw [radiusDerivative hf]
    exact Prod.ext (by change 2 * inner ℝ y.1.val u = 0; rw [hu,mul_zero]) hz
  have eq := hw2 _ (near y).1 (hzero.trans (map_zero _).symm)
  exact ⟨congrArg Prod.fst eq,(smul_eq_zero.mp (show s • v = 0 from congrArg Prod.snd eq)).resolve_left hpos.ne'⟩
end IndexGeometry.TOP08.RelativeCore
end
noncomputable section
namespace IndexGeometry.TOP08.RelativeCore
open IndexGeometry.GEO12 IndexGeometry.TOP05 SmoothManifolds.ModelData CoreSpec
open scoped Manifold
open scoped ContDiff InnerProductSpace Topology Classical
open Set Filter SmoothManifolds.SphereTorusData
variable {d : ℕ}
set_option maxHeartbeats 900000

def unitVec (x : E (d+1)) := ‖x‖⁻¹ • x

def radialPoint (d : ℕ) (x : E (d+1)) : (roundSphere d).carrier :=
  sphereCoordinates d (if h : x ≠ 0 then
    ⟨unitVec x,mem_sphere_zero_iff_norm.mpr (by
      simp [unitVec,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])⟩
    else (show Nonempty (CoreSpec.Sphere (d+1)) from
      (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort).some)

lemma radialPoint_eq (x : CoreSpec.Sphere (d+1)) :
    radialPoint d x.val = sphereCoordinates d x := by
  have h := mem_sphere_zero_iff_norm.mp x.property
  have hn : x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  unfold radialPoint
  rw [dite_eq_left hn]
  exact congrArg (sphereCoordinates d) (Subtype.ext (by simp [unitVec,h]))

def dropCoord (i : Fin (d+1)) : E (d+1) →L[ℝ] Euclidean d :=
  LinearMap.toContinuousLinearMap (show E (d+1) →ₗ[ℝ] Euclidean d from
    { toFun := fun x => omitCoordinate i (WithLp.ofLp x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl })

lemma unitVec_smooth {x : E (d+1)} (h : x ≠ 0) : ContDiffAt ℝ ∞ unitVec x :=
  ((contDiffAt_id.norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul contDiffAt_id

lemma radialPoint_cont {x : E (d+1)} (h : x ≠ 0) : ContinuousAt (radialPoint d) x := by
  let g (x : E (d+1)) := (sphereCoordinates d).symm (radialPoint d x)
  have hg : ContinuousAt g x := by
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    apply (unitVec_smooth h).continuousAt.congr
    filter_upwards [eventually_ne_nhds h] with y hy
    simp only [Function.comp_apply,g,radialPoint,dite_eq_left hy,Homeomorph.symm_apply_apply]
  simpa only [Function.comp_def,g,Homeomorph.apply_symm_apply] using
    (sphereCoordinates d).continuous.continuousAt.comp hg

lemma radialChart {x : E (d+1)} (h : x ≠ 0) :
    ∃ i : Fin (d+1), x i ≠ 0 ∧
      extChartAt (roundSphere d).model (radialPoint d x) ∘ radialPoint d =ᶠ[𝓝 x]
        dropCoord i ∘ unitVec := by
  let p := radialPoint d x
  let c := chartAt (ModelSpace (roundSphere d).dim (roundSphere d).kind) p
  have hc : c ∈ hemisphereAtlas d := chart_mem_atlas (ModelSpace (roundSphere d).dim (roundSphere d).kind) p
  obtain ⟨i,b,hs,_,valc,_⟩ := hc
  have eq (y : E (d+1)) (hy : y ≠ 0) :
      (show SmoothManifolds.SphereTorusData.Sphere d from radialPoint d y).val =
        WithLp.ofLp (unitVec y) := by
    unfold radialPoint
    rw [dite_eq_left hy]
    rfl
  refine ⟨i,?_,?_⟩
  · have hp : p ∈ c.source := mem_chart_source (ModelSpace (roundSphere d).dim (roundSphere d).kind) p
    rw [hs] at hp
    change (if b then 0 < (radialPoint d x).val i else (radialPoint d x).val i < 0) at hp
    rw [eq x h] at hp
    intro hz
    simp [unitVec,hz] at hp
  · filter_upwards [eventually_ne_nhds h,(radialPoint_cont h)
      (c.open_source.mem_nhds (mem_chart_source (ModelSpace (roundSphere d).dim (roundSphere d).kind) p))] with y hy hcy
    change (c (radialPoint d y)).val = _
    exact (valc _ hcy).trans (congrArg (omitCoordinate i) (eq y hy))

lemma radialPoint_smooth {x : E (d+1)} (h : x ≠ 0) :
    ContMDiffAt 𝓘(ℝ,E (d+1)) (roundSphere d).model ∞ (radialPoint d) x := by
  obtain ⟨i,_,e⟩ := radialChart h
  exact contMDiffAt_iff_target.mpr ⟨radialPoint_cont h,
    e.contMDiffAt_iff.mpr (((dropCoord i).contDiff.contDiffAt.comp x
      (unitVec_smooth h)).contMDiffAt)⟩


lemma unitVec_deriv (x : CoreSpec.Sphere (d+1)) (u : E (d+1))
    (hu : inner ℝ x.val u = 0) : fderiv ℝ unitVec x.val u = u := by
  have h := mem_sphere_zero_iff_norm.mp x.property
  have hn : x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  let N := fun z : E (d+1) => ‖z‖
  have dh : DifferentiableAt ℝ N x.val := (contDiffAt_id.norm ℝ hn).differentiableAt
    (n := ∞) (by simp)
  have H : N * N = fun z => ‖z‖ ^ 2 := funext fun z => (sq _).symm
  have eq := fderiv_mul dh dh
  rw [H,fderiv_norm_sq_apply,show N x.val = 1 from h,one_smul] at eq
  have hz : fderiv ℝ N x.val u = 0 := by
    have e := DFunLike.congr_fun eq u
    simp only [two_smul,add_apply,innerSL_apply_apply,hu] at e
    linarith
  have he : N • (unitVec (d := d)) = id := by
    funext z
    by_cases h : z = 0
    · simp [h,unitVec]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) z
  have e := fderiv_smul dh ((unitVec_smooth hn).differentiableAt (by simp))
  rw [he, fderiv_id, show N x.val = 1 from h,one_smul] at e
  simpa [hz] using (DFunLike.congr_fun e u).symm

lemma radialPoint_injective (x : CoreSpec.Sphere (d+1)) (u : E (d+1))
    (hu : inner ℝ x.val u = 0)
    (h0 : mfderiv 𝓘(ℝ,E (d+1)) (roundSphere d).model (radialPoint d) x.val u = 0) :
    u = 0 := by
  have hn : x.val ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp x.property]; exact one_ne_zero)
  obtain ⟨i,hi,e⟩ := radialChart hn
  have he := mfderiv_comp x.val (g := extChartAt (roundSphere d).model (radialPoint d x.val))
    ((contMDiffAt_extChartAt' (n := ∞) (mem_chart_source _ _)).mdifferentiableAt (by simp))
    ((radialPoint_smooth hn).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,e.fderiv_eq] at he
  have hv := DFunLike.congr_fun he u
  have hv' : fderiv ℝ ((dropCoord i) ∘ unitVec) x.val u = 0 := by
    refine hv.trans ?_
    let L := mfderiv (roundSphere d).model 𝓘(ℝ,Euclidean (roundSphere d).dim)
      (extChartAt (roundSphere d).model (radialPoint d x.val)) (radialPoint d x.val)
    exact (congrArg L h0).trans (map_zero L)
  rw [fderiv_comp _ (dropCoord i).differentiableAt ((unitVec_smooth hn).differentiableAt (by simp)),
    (dropCoord i).hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,unitVec_deriv x u hu] at hv'
  have hz (j : Fin (d+1)) (hj : j ≠ i) : u j = 0 := by
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun hv' k
  ext j
  by_cases hj : j = i
  · subst j
    rw [PiLp.inner_apply,Finset.sum_eq_single i] at hu
    · simpa [Real.inner_apply,hi] using hu
    · intro j _ hj; simp [hz j hj]
    · simp
  exact hz j hj

lemma coreSmooth {M : Manifold} {f : (roundSphere d).carrier → M}
    (hf : Embedding (roundSphere d) M f) (x : CoreSpec.Sphere (d+1)) :
    ∀ᶠ y in 𝓝 x.val, ContMDiffAt 𝓘(ℝ,E (d+1)) M.model ∞ (f ∘ radialPoint d) y := by
  have hn : x.val ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp x.property]; exact one_ne_zero)
  filter_upwards [eventually_ne_nhds hn] with y hy
  exact (hf.1.1 _).comp y (radialPoint_smooth hy)

lemma coreInj {M : Manifold} {f : (roundSphere d).carrier → M}
    (hf : Embedding (roundSphere d) M f) (x : CoreSpec.Sphere (d+1)) (u : E (d+1))
    (hu : inner ℝ x.val u = 0)
    (h0 : mfderiv 𝓘(ℝ,E (d+1)) M.model (f ∘ radialPoint d) x.val u = 0) : u = 0 := by
  have hn : x.val ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp x.property]; exact one_ne_zero)
  rw [mfderiv_comp x.val (hf.1.1.mdifferentiable (by simp) _)
    ((radialPoint_smooth hn).mdifferentiableAt (by simp))] at h0
  exact radialPoint_injective x u hu (hf.1.2 _ (h0.trans (map_zero _).symm))
end IndexGeometry.TOP08.RelativeCore
end


noncomputable section
namespace IndexGeometry.TOP08.RelativeCore
open Set Filter CoreSpec IndexGeometry.GEO12 NormalMapSpec NormalSpec
open IndexGeometry.TOP05.BordismSpec MultiJet
open scoped Manifold ContDiff Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000
variable {M : Manifold} {d q r : ℕ} {e : M → V d} {b : E q → M}

def response (a : Motion M) (e : M → V d) (y : M) :=
  fderiv ℝ (fun v => e (a.move (v,y))) (0 : a.V)

lemma response_surj (a : Motion M) (he : Embedded M e) {y : M}
    (hy : a.Regular (0,y)) (w : Tangent M y) :
    ∃ v, response a e y v = derivative M e y w := by
  let f := fun v => a.move (v,y)
  have d : ContMDiffAt 𝓘(ℝ,a.V) M.model ∞ f 0 :=
    hy.1.comp 0 (contMDiffAt_id.prodMk contMDiffAt_const)
  have eq := mfderiv_comp (0 : a.V) (he.1.mdifferentiable (by simp) _)
    (d.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at eq
  have hh : ∃ u : Tangent M (f 0), derivative M e (f 0) u = derivative M e y w := by
    rw [show f 0 = y from a.zero y]
    exact ⟨w,rfl⟩
  obtain ⟨u,hu⟩ := hh
  obtain ⟨v,hv⟩ := Motion.vertical hy u
  refine ⟨v,(DFunLike.congr_fun eq v).trans ?_⟩
  exact (congrArg (derivative M e (f 0)) hv).trans hu

lemma response_cont (a : Motion M) (he : Embedded M e)
    (hb : ∀ x : Sphere q, ContMDiffAt 𝓘(ℝ,E q) M.model ∞ b x.val) :
    Continuous (fun x : Sphere q => response a e (b x.val)) := by
  let g (z : E q × a.V) := e (a.move (z.2,b z.1))
  let j (x : Sphere q) := (x.val, (0 : a.V))
  have hg (x : Sphere q) : ContDiffAt ℝ ∞ g (j x) := by
    have ds : ContMDiffAt 𝓘(ℝ,E q × a.V) (𝓘(ℝ,a.V).prod M.model) ∞
        (fun z => (z.2,b z.1)) (j x) :=
      contDiffAt_snd.contMDiffAt.prodMk ((hb x).comp (j x) contDiffAt_fst.contMDiffAt)
    exact ((he.1 _).comp (j x) (((a.smooth (b x.val)).self_of_nhds).comp (j x) ds)).contDiffAt
  have hc : Continuous fun x => fderiv ℝ g (j x) :=
    continuous_iff_continuousAt.mpr fun x => ((hg x).continuousAt_fderiv (by simp)).comp
      ((continuous_subtype_val.prodMk continuous_const : Continuous j).continuousAt)
  apply (hc.clm_comp (continuous_const (y := ContinuousLinearMap.inr ℝ (E q) a.V))).congr
  intro x
  have hd := (hasFDerivAt_const (𝕜 := ℝ) x.val (0 : a.V)).prodMk (hasFDerivAt_id _)
  exact ((hg x).differentiableAt (by simp) |>.hasFDerivAt.comp (0 : a.V) hd).fderiv.symm

def thicken (a : Motion M) (b : E q → M) (P : E q → E r →L[ℝ] a.V)
    (z : E q × E r) : M := a.move (P z.1 z.2,b z.1)

lemma thicken_zero (a : Motion M) (P : E q → E r →L[ℝ] a.V) (x : E q) :
    thicken a b P (x,0) = b x := by simp [thicken,a.zero]

lemma thicken_smooth (a : Motion M) {P : E q → E r →L[ℝ] a.V} (hp : ContDiff ℝ ∞ P)
    {x : E q} (hb : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,E q) M.model ∞ b y) :
    ∀ᶠ z in 𝓝 (x,(0 : E r)), ContMDiffAt 𝓘(ℝ,E q × E r) M.model ∞ (thicken a b P) z := by
  let F (z : E q × E r) := (P z.1 z.2,b z.1)
  have dd : ContDiff ℝ ∞ (fun z : E q × E r => P z.1 z.2) :=
    (hp.comp contDiff_fst).clm_apply contDiff_snd
  have hh (z : E q × E r) (h : ContMDiffAt 𝓘(ℝ,E q) M.model ∞ b z.1) :
      ContMDiffAt 𝓘(ℝ,E q × E r) (𝓘(ℝ,a.V).prod M.model) ∞ F z :=
    dd.contMDiff.contMDiffAt.prodMk (h.comp z contDiffAt_fst.contMDiffAt)
  have hf : Tendsto F (𝓝 (x,0)) (𝓝 (0,b x)) := by
    simpa [F] using (hh (x,0) hb.self_of_nhds).continuousAt.tendsto
  filter_upwards [hf.eventually (a.smooth (b x)),continuousAt_fst.tendsto.eventually hb]
    with z hz hz'
  exact hz.comp z (hh z hz')

lemma thicken_deriv (a : Motion M) (he : Embedded M e) {P : E q → E r →L[ℝ] a.V}
    {x : E q} (h : ContMDiffAt 𝓘(ℝ,E q × E r) M.model ∞ (thicken a b P) (x,0))
    (u : E q) (w : E r) :
    fderiv ℝ (e ∘ thicken a b P) (x,0) (u,w) =
      fderiv ℝ (e ∘ b) x u + response a e (b x) (P x w) := by
  let g := e ∘ thicken a b P
  have dg : DifferentiableAt ℝ g (x,0) :=
    ((he.1 _).comp _ h).contDiffAt.differentiableAt (by simp)
  have eq : g ∘ ContinuousLinearMap.inl ℝ (E q) (E r) = e ∘ b :=
    funext fun y => congrArg e (thicken_zero a P y)
  have h₁ := dg.hasFDerivAt.comp x (ContinuousLinearMap.inl ℝ (E q) (E r)).hasFDerivAt
  rw [eq] at h₁
  have h₂ := dg.hasFDerivAt.comp (0 : E r)
    ((hasFDerivAt_const (𝕜 := ℝ) x (0 : E r)).prodMk (hasFDerivAt_id _))
  have d : ContMDiffAt 𝓘(ℝ,a.V) M.model ∞ (fun v => a.move (v,b x)) 0 :=
    (a.smooth (b x)).self_of_nhds.comp (0 : a.V) (contMDiffAt_id.prodMk contMDiffAt_const)
  have dy := ((he.1 _).comp _ d).contDiffAt.differentiableAt (by simp)
  have dd : HasFDerivAt (e ∘ fun v => a.move (v,b x)) (response a e (b x)) (P x 0) := by
    rw [map_zero]; exact dy.hasFDerivAt
  have h₃ := dd.comp (0 : E r) (P x).hasFDerivAt
  have hv : fderiv ℝ g (x,0) (0,w) = response a e (b x) (P x w) :=
    DFunLike.congr_fun (h₂.unique h₃) w
  rw [h₁.fderiv,← hv]
  exact (map_add (fderiv ℝ g (x,0)) (u,0) (0,w)).symm.trans (by simp [g]) |>.symm

variable {k : ℕ}
def slice (x : Sphere q) (u : E q) := u - inner ℝ x.val u • x.val

lemma slice_orth (x : Sphere q) (u : E q) : inner ℝ x.val (slice x u) = 0 := by
  rw [slice, inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp x.property]
  ring

def prescribed (b : E q → M) (e : M → V d)
    (N : C(Sphere q,V k →L[ℝ] V d)) (x : Sphere q) :
    E q × V k →L[ℝ] ℝ × V d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (-inner ℝ x.val z.1, fderiv ℝ (e ∘ b) x.val (slice x z.1) + N x z.2)
    map_add' := by
      intro z w
      simp only [slice,Prod.fst_add,Prod.snd_add,inner_add_right,neg_add,add_smul,
        add_sub_add_comm,map_add,Prod.mk_add_mk]
      abel
    map_smul' := by
      intro t z
      simp [slice,inner_smul_right,mul_smul,← smul_sub,smul_add] }

lemma prescribed_cont (he : Embedded M e) (N : C(Sphere q,V k →L[ℝ] V d))
    (hb : ∀ x : Sphere q, ContMDiffAt 𝓘(ℝ,E q) M.model ∞ b x.val) :
    Continuous (prescribed b e N) := by
  have h : Continuous fun x : Sphere q => fderiv ℝ (e ∘ b) x.val :=
    continuous_iff_continuousAt.mpr fun x =>
      (((he.1 _).comp _ (hb x)).contDiffAt.continuousAt_fderiv (by simp)).comp
        continuous_subtype_val.continuousAt
  apply continuous_clm_apply.mpr
  rintro ⟨u,w⟩
  have hs : Continuous fun x : Sphere q => inner ℝ x.val u :=
    continuous_subtype_val.inner continuous_const
  exact hs.neg.prodMk ((h.clm_apply (continuous_const.sub (hs.smul continuous_subtype_val))).add
    (N.continuous.clm_apply continuous_const))

def verticalMap (a : Motion M) (b : E q → M) (e : M → V d) (x : Sphere q) :
    a.V →L[ℝ] ℝ × V d := (0 : a.V →L[ℝ] ℝ).prod (response a e (b x.val))

lemma frameData (he : Embedded M e) (N : C(Sphere q,V k →L[ℝ] V d))
    (hN : ∀ x : Sphere q, ∃ J : (Tangent M (b x.val) × V k) ≃ₗ[ℝ] V d, ∀ u w,
      J (u,w) = derivative M e (b x.val) u + N x w)
    (hb : ∀ x : Sphere q, ContMDiffAt 𝓘(ℝ,E q) M.model ∞ b x.val)
    (hi : ∀ x : Sphere q, ∀ u : E q, inner ℝ x.val u = 0 →
      mfderiv 𝓘(ℝ,E q) M.model b x.val u = 0 → u = 0)
    (a : Motion M) (ha : ∀ x : Sphere q, a.Regular (0,b x.val)) :
    (∀ x, Function.Injective (prescribed b e N x)) ∧
      ∀ x, Function.Surjective ((prescribed b e N x).coprod (verticalMap a b e x)) := by
  have heq (x : Sphere q) (u) : fderiv ℝ (e ∘ b) x.val u =
      derivative M e (b x.val) (mfderiv 𝓘(ℝ,E q) M.model b x.val u) := by
    have h := mfderiv_comp x.val (he.1.mdifferentiable (by simp) _)
      ((hb x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h u
  constructor
  · intro x
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,w⟩ h
    obtain ⟨J,hJ⟩ := hN x
    have hz : inner ℝ x.val u = 0 := neg_eq_zero.mp (congrArg Prod.fst h)
    have hw : fderiv ℝ (e ∘ b) x.val (slice x u) + N x w = 0 := congrArg Prod.snd h
    erw [slice,hz,zero_smul,sub_zero,heq,← hJ] at hw
    have eq := J.injective (hw.trans (map_zero J).symm)
    have ew : w = 0 := congrArg Prod.snd eq
    exact Prod.ext (hi x u hz (congrArg Prod.fst eq)) ew
  · rintro x ⟨s,y⟩
    obtain ⟨J,hJ⟩ := hN x
    obtain ⟨⟨u,w⟩,hu⟩ := J.surjective y
    obtain ⟨v,hv⟩ := response_surj a he (ha x) u
    refine ⟨(((-s) • x.val,w),v),?_⟩
    have hx : inner ℝ x.val ((-s) • x.val) = -s := by
      rw [inner_smul_right,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp x.property]
      ring
    change (-inner ℝ x.val ((-s) • x.val),
      fderiv ℝ (e ∘ b) x.val (slice x ((-s) • x.val)) + N x w) +
        ((0 : ℝ),response a e (b x.val) v) = _
    rw [slice,hx,sub_self,map_zero,zero_add,hv,Prod.mk_add_mk,neg_neg,add_zero,
      add_comm,← hJ,hu]
end IndexGeometry.TOP08.RelativeCore
end


noncomputable section
namespace IndexGeometry.TOP08.RelativeCore
open Set Filter CoreSpec IndexGeometry.GEO12 NormalMapSpec NormalSpec
open IndexGeometry.TOP05.BordismSpec MultiJet Completion
open scoped Manifold ContDiff Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1800000
variable {M : Manifold} {d q r k : ℕ} {e : M → V d} {b : E q → M}

abbrev BoundarySpace (q r k d : ℕ) :=
  IsoSpace ((E q × E r) × V k) (ℝ × V d)

def permuteScale (q r k : ℕ) (s : ℝ) :
    ((E q × E r) × V k) →L[ℝ] ((E q × V k) × E r) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => ((z.1.1,z.2),s • z.1.2)
    map_add' := by intros; simp [smul_add]
    map_smul' := by intro t z; exact Prod.ext rfl (smul_comm s t z.1.2) }

lemma permute_bijective (s : ℝ) (hs : 0 < s) :
    Function.Bijective (permuteScale q r k s) := by
  let g (z : (E q × V k) × E r) := ((z.1.1,s⁻¹ • z.2),z.1.2)
  exact ⟨Function.LeftInverse.injective (g := g) (fun z =>
    Prod.ext (Prod.ext rfl (inv_smul_smul₀ hs.ne' z.1.2)) rfl),
    fun z => ⟨g z, Prod.ext rfl (smul_inv_smul₀ hs.ne' z.2)⟩⟩

def resized (s : ℝ) (hs : 0 < s) :
    C(IsoSpace ((E q × V k) × E r) (ℝ × V d),BoundarySpace q r k d) :=
  ⟨fun L => ⟨L.val.comp (permuteScale q r k s), L.property.comp (permute_bijective s hs)⟩,
   (continuous_subtype_val.clm_comp continuous_const).subtype_mk _⟩

lemma scaled_deriv (s : ℝ) {g : E q × E r → M} (he : Embedded M e) (x : E q)
    (h : ContMDiffAt 𝓘(ℝ,E q × E r) M.model ∞ g (x,0)) (u : E q) (v : E r) :
    fderiv ℝ (e ∘ g ∘ scale q r s) (x,0) (u,v) = fderiv ℝ (e ∘ g) (x,0) (u,s • v) := by
  have eh : scale q r s (x,0) = (x,0) := Prod.ext rfl (smul_zero s)
  have hd : DifferentiableAt ℝ (e ∘ g) (scale q r s (x,0)) := by
    rw [eh]
    exact ((he.1 _).comp _ h).contDiffAt.differentiableAt (by simp)
  change fderiv ℝ ((e ∘ g) ∘ scale q r s) (x,0) (u,v) = _
  rw [fderiv_comp _ hd (scale q r s).differentiableAt, (scale q r s).hasFDerivAt.fderiv,eh]
  rfl

def atCore (e : M → V d) (t : Tube M q r) (N : C(Sphere q,V k →L[ℝ] V d))
    (x : Sphere q) (u : E q) (v : E r) (w : V k) :=
  (-inner ℝ x.val u, fderiv ℝ (e ∘ t.ext) (x.val,0) (slice x u,v) + N x w)

lemma buildTube (he : Embedded M e) (N : C(Sphere q,V k →L[ℝ] V d))
    (hN : ∀ x : Sphere q, ∃ J : (Tangent M (b x.val) × V k) ≃ₗ[ℝ] V d, ∀ u w,
      J (u,w) = derivative M e (b x.val) u + N x w)
    (hb : ∀ x : Sphere q, ∀ᶠ y in 𝓝 x.val, ContMDiffAt 𝓘(ℝ,E q) M.model ∞ b y)
    (hi : ∀ x : Sphere q, ∀ u : E q, inner ℝ x.val u = 0 →
      mfderiv 𝓘(ℝ,E q) M.model b x.val u = 0 → u = 0)
    (inj : Function.Injective (fun x : Sphere q => b x.val))
    (U : Set M) (hu : IsOpen U)
    (inside : ∀ x : Sphere q, b x.val ∈ U ∩ M.model.interior M)
    (dim : q + k + r = 1 + d) (hd : q-1 < r) (hq : 1 ≤ q) :
    ∃ t : Tube M q r, (∀ p, attach t p ∈ U) ∧
      (∀ x, core t x = b x.val) ∧
      ∃ L : C(Sphere q,BoundarySpace q r k d), L.Nullhomotopic ∧
        ∀ x u v w, (L x).val ((u,v),w) = atCore e t N x u v w := by
  cases q with
  | zero => omega
  | succ j =>
    let q := j+1
    have db := fun x => (hb x).self_of_nhds
    have cb : Continuous (fun x : Sphere q => b x.val) :=
      continuous_iff_continuousAt.mpr fun x => (db x).continuousAt.comp
        continuous_subtype_val.continuousAt
    obtain ⟨a,ha⟩ := Motion.of_compact (M := M) (isCompact_range cb)
      (Set.range_subset_iff.mpr fun x => (inside x).2)
    have reg (x : Sphere q) := (a.regular_near (inside x).2
      (ha _ (mem_range_self x))).self_of_nhds
    obtain ⟨ia,oa⟩ := frameData he N hN db hi a reg
    let A := (⟨prescribed b e N,prescribed_cont he N db⟩ :
      C(Sphere q,E q × V k →L[ℝ] ℝ × V d))
    let R := (⟨verticalMap a b e,continuous_clm_apply.mpr fun w =>
      continuous_const.prodMk ((response_cont a he db).clm_apply continuous_const)⟩ :
      C(Sphere q,a.V →L[ℝ] ℝ × V d))
    have sz : Module.finrank ℝ (E q × V k) + Module.finrank ℝ (E r) =
        Module.finrank ℝ (ℝ × V d) := by simpa [E,V,Module.finrank_prod,q] using dim
    obtain ⟨P,hP,Q,hQ,qe⟩ := smoothCompletion (d := j) A R ia oa sz
      (by simpa [E] using hd)
    let g := thicken a b P
    have hg (x : Sphere q) := thicken_smooth a hP (hb x)
    have gz (x : Sphere q) : g (x.val,0) = b x.val := thicken_zero a P _
    have gi : Function.Injective fun x : Sphere q => g (x.val,0) :=
      fun x y h => inj ((gz x).symm.trans (h.trans (gz y)))
    have imm (x : Sphere q) (u : E q) (v : E r) (hu : inner ℝ x.val u = 0)
        (h : fderiv ℝ (e ∘ g) (x.val,0) (u,v) = 0) : u = 0 ∧ v = 0 := by
      have hz : (Q x).val ((u,0),v) = 0 := by
        rw [qe]
        change (-inner ℝ x.val u,fderiv ℝ (e ∘ b) x.val (slice x u) + N x 0) +
          ((0 : ℝ),response a e (b x.val) (P x.val v)) = _
        rw [slice,hu,zero_smul,sub_zero,map_zero,add_zero,Prod.mk_add_mk,neg_zero,add_zero]
        exact Prod.ext rfl ((thicken_deriv a he (hg x).self_of_nhds u v).symm.trans h)
      have he' := (Q x).property.1 (hz.trans (map_zero _).symm)
      exact ⟨congrArg (fun z => z.1.1) he',congrArg Prod.snd he'⟩
    obtain ⟨t,s,hs,ht,htU⟩ := shrinkTube he g U hu hg (fun x => (gz x).symm ▸ inside x) gi imm
    let p := resized (q := q) (r := r) (k := k) (d := d) s hs
    refine ⟨t,htU,?_,p.comp Q,?_,?_⟩
    · intro x
      change t.ext (x.val,0) = _
      rw [ht, Function.comp_apply, show scale q r s (x.val,0) = (x.val,0) from
        Prod.ext rfl (smul_zero s)]
      exact gz x
    · obtain ⟨l,⟨h⟩⟩ := hQ
      exact ⟨p l,⟨(ContinuousMap.Homotopy.refl p).comp h⟩⟩
    · intro x u v w
      change (Q x).val ((u,w),s • v) = _
      rw [qe,atCore,ht,scaled_deriv s he _ (hg x).self_of_nhds,
        thicken_deriv a he (hg x).self_of_nhds]
      change (-inner ℝ x.val u,fderiv ℝ (e ∘ b) x.val (slice x u) + N x w) +
        ((0 : ℝ),response a e (b x.val) (P x.val (s • v))) = _
      rw [Prod.mk_add_mk,add_zero,add_right_comm]
end IndexGeometry.TOP08.RelativeCore
end

noncomputable section
namespace IndexGeometry.TOP08.RelativeCore
open Set Filter CoreSpec IndexGeometry.GEO12 NormalMapSpec NormalSpec
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open scoped Manifold ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable {X : TopCat.{0}} {A : Oriented X} {B : PlaneBundle ℝ X}
  {Y : Type} [TopologicalSpace Y] {n q r k : ℕ} {R : Representative n A}

lemma point_inj (B : PlaneBundle ℝ X) (x : X) : Function.Injective (B.point x) := by
  intro v w h
  have hh := eq_of_heq (Sigma.mk.inj h).2
  exact (Bundle.TotalSpace.mk_injective (E := (B.part (B.rank x)).E) ⟨x,rfl⟩) hh

lemma carry [CompactSpace Y] [T2Space Y] {g f : Y → X} (D : Triv B g k)
    (H : C(Time × Y,X)) (h0 : ∀ y, g y = H (0,y)) (h1 : ∀ y, H (1,y) = f y) :
    ∃ F : Triv B f k, ∀ T : Triv B H k,
      (∀ y w, B.point _ (T.coord (0,y) w) = B.point _ (D.coord y w)) →
      ∃ S : Triv B (fun z : Time × Y => f z.2) k,
        (∀ y w, S.coord (0,y) w = F.coord y w) ∧
        ∀ y w, B.point _ (S.coord (1,y) w) = B.point _ (T.coord (1,y) w) := by
  obtain ⟨d,hd⟩ := replaceBase D (fun y => H (0,y)) h0
  let p : C(Y × Time,X) := ⟨fun z => H z.swap,H.continuous.comp continuous_swap⟩
  let W := B.pullback p
  let m := fun j => (Transport.moves W j).some
  let L (y : Y) (t : Time) := Transport.travel W m y t 1
  let F : Triv B (fun y => H (1,y)) k := {
    coord := fun y => (d.coord y).trans (L y 0)
    cont := by
      apply (Transport.pull_cont B p (fun z : Y × V k => (z.1,1))
        (continuous_fst.prodMk continuous_const) _).mp
      apply Transport.travel_cont W m (fun z : Y × V k => z.1) (fun _ => 0) (fun _ => 1)
        (fun z => d.coord z.1 z.2) continuous_fst continuous_const continuous_const
      exact (Transport.pull_cont B p (fun z : Y × V k => (z.1,0))
        (continuous_fst.prodMk continuous_const) _).mpr d.cont }
  obtain ⟨F',hF⟩ := replaceBase F f h1
  refine ⟨F',fun T hT => ?_⟩
  let S : Triv B (fun z : Time × Y => H (1,z.2)) k := {
    coord := fun z => (T.coord z).trans (L z.2 z.1)
    cont := by
      apply (Transport.pull_cont B p (fun z : (Time × Y) × V k => (z.1.2,1))
        (continuous_fst.snd.prodMk continuous_const) _).mp
      apply Transport.travel_cont W m (fun z : (Time × Y) × V k => z.1.2)
        (fun z => z.1.1) (fun _ => 1) (fun z => T.coord z.1 z.2)
        continuous_fst.snd continuous_fst.fst continuous_const
      exact (Transport.pull_cont B p (fun z : (Time × Y) × V k => z.1.swap)
        (continuous_swap.comp continuous_fst) _).mpr T.cont }
  obtain ⟨S',hS⟩ := replaceBase S (fun z => f z.2) (fun z => h1 z.2)
  refine ⟨S',?_,?_⟩
  · intro y w
    have e := point_inj B (H (0,y)) ((hT y w).trans (hd y w).symm)
    apply point_inj B (f y)
    exact (hS (0,y) w).trans ((congrArg (B.point (H (1,y)))
      (congrArg (L y 0) e)).trans (hF y w).symm)
  · intro y w
    exact (hS (1,y) w).trans (congrArg (B.point (H (1,y)))
      (Transport.travel_same W m y 1 (T.coord (1,y) w)))

lemma collar_axis (c : ClassData R q) (a : Tube R.M q r)
    {f : C(Sphere q,R.M)} (h : c.e.Homotopy f)
    (e : ∀ x, core a x = f x) :
    ∃ h' : c.e.Homotopy (core a), ∀ t x,
      collar c a h' (t,(x,center r)) = (h.trans (.refl f)) (t,x) := by
  obtain rfl := ContinuousMap.ext e
  refine ⟨h,fun t x => ?_⟩
  unfold collar
  rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
  split
  · rfl
  · have eq (s : Time) : shrink r (s,center r) = center r :=
      Subtype.ext (smul_zero s.val)
    exact congrArg (fun y => attach a (x,y)) (eq _)

lemma normalFamily (p : Y → R.M) (hp : Continuous p)
    (F : Triv (target R) (fun y => R.f (p y)) k) :
    ∃ N : C(Y,V k →L[ℝ] V R.b.ambient),
      (∀ y w, N y w = ((R.b.iso (p y)).symm (F.coord y w)).val) ∧
      (∀ y, ∃ J : (Tangent R.M (p y) × V k) ≃ₗ[ℝ] V R.b.ambient,
        ∀ u w, J (u,w) = derivative R.M R.b.emb (p y) u + N y w) := by
  let N (y : Y) := ((normal R.M R.b.emb (p y)).subtype.comp
    ((F.coord y).trans (R.b.iso (p y)).symm).toLinearMap).toContinuousLinearMap
  have hc : Continuous N := by
    apply continuous_clm_apply.mpr
    intro w
    have hv := (Transport.pull_cont (target R) R.f p hp
      (fun y => F.coord y w)).mpr (F.cont.comp (continuous_id.prodMk continuous_const))
    exact R.b.inverse.comp hv
  let := R.compact
  refine ⟨⟨N,hc⟩,fun _ _ => rfl,?_⟩
  intro y
  obtain ⟨J,hJ⟩ := ((NormalBundles.ambient R.M).2 _ _ R.b.regular).2 (p y)
  exact ⟨((LinearEquiv.refl ℝ _).prodCongr
    ((F.coord y).trans (R.b.iso (p y)).symm)).trans J,fun u w => hJ _ _⟩

end IndexGeometry.TOP08.RelativeCore
end

noncomputable section
namespace IndexGeometry.TOP08.RelativeCore
open Set Filter CoreSpec IndexGeometry.GEO12 NormalMapSpec NormalSpec
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open scoped Manifold ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable {X : TopCat.{0}} {A : Oriented X} {B : PlaneBundle ℝ X}
  {Y : Type} [TopologicalSpace Y] {n q r k : ℕ} {R : Representative n A}

lemma normal_eq {x y : R.M} (eq : x = y) {u : (target R).Fiber (R.f x)}
    {v : (target R).Fiber (R.f y)}
    (hu : (target R).point _ u = (target R).point _ v) :
    ((R.b.iso x).symm u).val = ((R.b.iso y).symm v).val := by
  subst y
  rw [point_inj _ _ hu]

lemma normalHomotopy (f : C(Sphere q,R.M))
    (F : Triv (target R) (fun y => R.f (f y)) k)
    (S : Triv (target R) (fun z : Time × Sphere q => R.f (f z.2)) k)
    (hS : ∀ y w, S.coord (0,y) w = F.coord y w)
    (N : C(Sphere q,V k →L[ℝ] V R.b.ambient))
    (hN : ∀ y w, N y w = ((R.b.iso (f y)).symm (F.coord y w)).val)
    (a : Tube R.M q r) (L L' : C(Sphere q,Comparison R q r k))
    (hL : ∀ x u v w, (L x).val ((u,v),w) = atCore R.b.emb a N x u v w)
    (hL' : ∀ x u v w, (L' x).val ((u,v),w) = (-inner ℝ x.val u,
      fderiv ℝ (R.b.emb ∘ a.ext) (x.val,0) (slice x u,v) +
        ((R.b.iso (f x)).symm (S.coord (1,x) w)).val)) :
    L.Homotopic L' := by
  obtain ⟨K,hK,_⟩ := normalFamily (R:=R) (fun z : Time × Sphere q => f z.2)
    (f.continuous.comp continuous_snd) S
  let P (z : Time × Sphere q) := (LinearEquiv.refl ℝ (E q × E r)).prodCongr
    ((S.coord z).trans (F.coord z.2).symm)
  let J (z : Time × Sphere q) := (L z.2).val.comp (P z).toLinearMap.toContinuousLinearMap
  have corr (z : Time × Sphere q) (u : E q) (v : E r) (w : V k) :
      J z ((u,v),w) = (L z.2).val ((u,v),0) + (0,K z w) := by
    change (L z.2).val ((u,v),(F.coord z.2).symm (S.coord z w)) = _
    rw [hL,hL]
    unfold atCore
    rw [map_zero,add_zero,hN,LinearEquiv.apply_symm_apply,hK]
    exact Prod.ext (add_zero _).symm rfl
  have hc : Continuous J := by
    apply continuous_clm_apply.mpr
    rintro ⟨⟨u,v⟩,w⟩
    simp_rw [corr]
    exact ((L.continuous.comp continuous_snd).subtype_val.clm_apply continuous_const).add
      (continuous_const.prodMk (K.continuous.clm_apply continuous_const))
  refine ⟨⟨⟨fun z => ⟨J z,(L z.2).property.comp (P z).bijective⟩,hc.subtype_mk _⟩,?_,?_⟩⟩
  · intro x
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    rintro ⟨⟨u,v⟩,w⟩
    change (L x).val ((u,v),(F.coord x).symm (S.coord (0,x) w)) = _
    rw [hS,LinearEquiv.symm_apply_apply]
  · intro x
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    rintro ⟨⟨u,v⟩,w⟩
    change J (1,x) ((u,v),w) = (L' x).val ((u,v),w)
    rw [corr,hL,hL',hK]
    unfold atCore
    rw [map_zero,add_zero]
    exact Prod.ext (add_zero _) rfl

end IndexGeometry.TOP08.RelativeCore
end

noncomputable section
namespace IndexGeometry.TOP08.RelativeCore
open Set Filter CoreSpec IndexGeometry.GEO12 NormalMapSpec NormalSpec
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open scoped Manifold ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable {X : TopCat.{0}} {A : Oriented X} {B : PlaneBundle ℝ X}
  {Y : Type} [TopologicalSpace Y] {n q r k : ℕ} {R : Representative n A}
set_option maxHeartbeats 2600000

lemma singleTube : SingleTube := by
  intro X A n R d hd c k D f emb inside hom U hu hU
  let b := f ∘ radialPoint d
  let f₀ := f.comp (⟨sphereCoordinates d,(sphereCoordinates d).continuous⟩ :
    C(Sphere (d+1),(roundSphere d).carrier))
  have be (x : Sphere (d+1)) : b x.val = f₀ x := congrArg f (radialPoint_eq x)
  obtain ⟨h⟩ := hom
  let H := h.trans (.refl f₀)
  let d0 := reindex D (@rim (d+1)) (continuous_subtype_val.subtype_mk _)
  obtain ⟨F0,carryF⟩ := carry d0 (R.f.comp H.toContinuousMap)
    (f := fun x => R.f (f₀ x))
    (fun x => (c.matchesRim x).trans (congrArg R.f (H.apply_zero x).symm))
    (fun x => congrArg R.f (H.apply_one x))
  obtain ⟨N,hN,hJ⟩ := normalFamily (R := R) f₀ f₀.continuous F0
  have dim : d+1 + k + (n-d) = 1 + R.b.ambient := by
    obtain ⟨x⟩ : Nonempty (Sphere (d+1)) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
    obtain ⟨J,_⟩ := hJ x
    have sz := J.finrank_eq
    change Module.finrank ℝ ((Fin R.M.dim → ℝ) × (Fin k → ℝ)) =
      Module.finrank ℝ (Fin R.b.ambient → ℝ) at sz
    simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,R.dim] at sz
    omega
  have inj : Function.Injective (fun x : Sphere (d+1) => b x.val) :=
    fun x y eq => (sphereCoordinates d).injective
      (emb.2.injective ((be x).symm.trans (eq.trans (be y))))
  have sub (x : Sphere (d+1)) : b x.val ∈ U ∩ R.M.model.interior R.M :=
    ⟨hU (Set.mem_range_self (radialPoint d x.val)),inside _⟩
  obtain ⟨a,ha,eq,L0,hnul,heq⟩ := buildTube (b:=b) (r:=n-d) R.b.regular N
    (fun x => by rw [be]; exact hJ x) (coreSmooth emb) (coreInj emb)
    inj U hu sub dim (by omega) (by omega)
  have e (x : Sphere (d+1)) : core a x = f₀ x := (eq x).trans (be x)
  obtain ⟨h',hh⟩ := collar_axis c a h e
  refine ⟨a,ha,h',?_⟩
  intro T F initial terminal L hl
  obtain ⟨T',ht⟩ := replaceBase
    (reindex T (fun z : Time × Sphere (d+1) => (z.1,(z.2,center (n-d))))
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
    (R.f.comp H.toContinuousMap) (fun z => congrArg R.f (hh z.1 z.2))
  obtain ⟨S,hS0,hS1⟩ := carryF T'
    (fun x w => (ht (0,x) w).trans (initial (x,center (n-d)) w))
  have hend x w : (target R).point _ (S.coord (1,x) w) =
      (target R).point _ (F.coord (x,center (n-d)) w) :=
    (hS1 x w).trans ((ht (1,x) w).trans (terminal (x,center (n-d)) w))
  obtain ⟨l,hnull⟩ := hnul
  refine ⟨l,hnull.symm.trans (normalHomotopy (R:=R) f₀ F0 S hS0 N hN a L0
    (L.comp (zeroSection (d+1) (n-d))) heq ?_)⟩
  intro x u v w
  refine (hl (x,center (n-d)) u v w).trans ?_
  exact Prod.ext rfl (congrArg₂ (· + ·)
    (ambientDeriv R.b.regular (a.regular (x,center (n-d))) (slice x u,v)).symm
    (normal_eq (R:=R) (e x) (hend x w).symm))

theorem realization : CoreSpec.realization := realizationOfSingleTube singleTube

end IndexGeometry.TOP08.RelativeCore
end
