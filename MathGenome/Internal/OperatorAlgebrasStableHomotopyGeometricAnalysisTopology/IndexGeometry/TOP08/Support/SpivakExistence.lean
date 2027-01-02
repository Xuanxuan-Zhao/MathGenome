import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CutPL
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThomFamilies
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCubeSphere
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RegularNeighborhood
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ThickFibre
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Compactification.OnePoint.Sphere
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SimplicialApproximation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SpivakExistence
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLift

noncomputable section
open scoped unitInterval
open ContinuousMap P202.Cellular JointTopology.Homotopy
namespace IndexGeometry.TOP08.Spivak
open RegularNeighborhood ThickFibre SpivakSpec
set_option maxHeartbeats 800000

section Correction
variable {m d : ℕ} {A : Set (E m)} {B : Set (E d)}
  (R : Neighborhood A) (S : Neighborhood B) (g : C(A,B)) (b : B)

abbrev Ambient (m d : ℕ) := E m × C(I,E d)
abbrev initial (d : ℕ) (R : Neighborhood A) : Set (Ambient m d) :=
  Prod.fst ⁻¹' R.domain

def start : C(initial d R,A) :=
  R.proj.comp ⟨fun z => ⟨z.val.1,z.property⟩, continuous_subtype_val.fst.subtype_mk _⟩

def adjust : C(initial d R,C(I,E d)) :=
  ContinuousMap.curry (⟨fun p =>
    let γ := p.1.val.2
    γ p.2 + (1 - (p.2 : ℝ)) • ((g (start R p.1)).val - γ 0) +
      (p.2 : ℝ) • (b.val - γ 1), by
        dsimp
        fun_prop⟩ : C(initial d R × I,E d))

lemma adjust_zero (z : initial d R) : adjust R g b z 0 = (g (start R z)).val := by
  simp [adjust, add_comm]

lemma adjust_one (z : initial d R) : adjust R g b z 1 = b.val := by
  simp [adjust, add_comm]

def valid : Set (initial d R) :=
  {z | Set.MapsTo (adjust R g b z) Set.univ S.domain}

lemma open_valid : IsOpen (valid R S g b) :=
  (isOpen_setOfPred_mapsTo isCompact_univ S.op).preimage (adjust R g b).continuous

def restore : C(valid R S g b,C(I,B)) :=
  ContinuousMap.curry (S.proj.comp
    (⟨fun p => ⟨adjust R g b p.1.val p.2,p.1.property (Set.mem_univ _)⟩,by
      apply Continuous.subtype_mk
      fun_prop⟩ : C(valid R S g b × I,S.domain)))

lemma restored (z : valid R S g b) (t : I) (y : B)
    (h : adjust R g b z.val t = y.val) : restore R S g b z t = y :=
  (congrArg S.proj (Subtype.ext h : (⟨_,z.property (Set.mem_univ t)⟩ : S.domain) =
    ⟨y.val,S.inc y.property⟩)).trans (S.fixes y)

def retract : C(valid R S g b,Fibre g b) where
  toFun z := ⟨⟨(start R z.val,restore R S g b z),
    restored R S g b z 0 _ (adjust_zero R g b _)⟩,
    restored R S g b z 1 _ (adjust_one R g b _)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact ((start R).continuous.comp continuous_subtype_val).prodMk (restore R S g b).continuous

def original (z : Fibre g b) : initial d R :=
  ⟨embed g b z,R.inc z.val.val.1.property⟩

lemma start_original (z : Fibre g b) : start R (original R g b z) = z.val.val.1 :=
  R.fixes _

lemma adjust_original (z : Fibre g b) (t : I) :
    adjust R g b (original R g b z) t = (z.val.val.2 t).val := by
  have h : z.val.val.2 1 = b := z.property
  change (z.val.val.2 t).val + (1 - (t : ℝ)) •
    ((g (start R (original R g b z))).val - (z.val.val.2 0).val) +
    (t : ℝ) • (b.val - (z.val.val.2 1).val) = _
  rw [start_original,z.val.property,h]
  simp

lemma valid_original (z : Fibre g b) : original R g b z ∈ valid R S g b := by
  intro t _
  rw [adjust_original]
  exact S.inc (z.val.val.2 t).property

end Correction

theorem pathNeighborhood : SpivakSpec.pathNeighborhood := by
  intro m d A B R S g b
  have ho : IsOpen (initial d R) := R.op.preimage continuous_fst
  let V := Subtype.val '' valid R S g b
  have hV : ∀ z, embed g b z ∈ V := fun z =>
    ⟨original R g b z,valid_original R S g b z,rfl⟩
  have hi (v : V) : v.val ∈ initial d R := by
    obtain ⟨y,_,hy⟩ := v.property
    exact hy ▸ y.property
  have hv (v : V) : (⟨v.val,hi v⟩ : initial d R) ∈ valid R S g b := by
    obtain ⟨y,hy,he⟩ := v.property
    exact (Subtype.ext he : y = ⟨v.val,hi v⟩) ▸ hy
  let lift : C(V,valid R S g b) := ⟨fun v => ⟨⟨v.val,hi v⟩,hv v⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  refine ⟨V,ho.isOpenMap_subtype_val _ (open_valid R S g b),?_,hV,
    (retract R S g b).comp lift,?_⟩
  · unfold embed
    exact continuous_subtype_val.subtype_val.fst.subtype_val.prodMk
      ((continuous_postcomp _).comp continuous_subtype_val.subtype_val.snd)
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (start_original R g b z) ?_
    apply ContinuousMap.ext
    intro t
    exact restored R S g b (lift ⟨_,hV z⟩) t _ (adjust_original R g b z t)


section Weak
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (p : C(X,Y)) (hp : HPi.Spec.weakEquivalence p)
include hp

lemma dominatedLift (h : Dominated Y) :
    ∃ g : C(Y,X), (p.comp g).Homotopic (.id _) := by
  obtain ⟨W,inst,s,r,hr⟩ := h
  obtain ⟨F,hF,act⟩ := HWeakLift.free p hp W
  obtain ⟨q,hq⟩ := hF.2 (Quotient.mk (HWeakLift.Spec.freeSetoid W Y) r)
  obtain ⟨a,rfl⟩ := Quotient.exists_rep q
  rw [act] at hq
  have ha : (p.comp a).Homotopic r := Quotient.exact hq
  exact ⟨a.comp s,(ha.comp (Homotopic.refl s)).trans hr⟩

lemma dominatedReflect (h : Dominated X) (u v : C(X,X))
    (hu : (p.comp u).Homotopic (p.comp v)) : u.Homotopic v := by
  obtain ⟨W,inst,s,r,hr⟩ := h
  obtain ⟨F,hF,act⟩ := HWeakLift.free p hp W
  have huv : (u.comp r).Homotopic (v.comp r) := by
    apply Quotient.exact (s := HWeakLift.Spec.freeSetoid W X)
    apply hF.1
    rw [act,act]
    exact Quotient.sound (hu.comp (Homotopic.refl r))
  exact ((Homotopic.refl u).comp hr.symm).trans
    ((huv.comp (Homotopic.refl s)).trans ((Homotopic.refl v).comp hr))

theorem inverseOfDominated (hx : Dominated X) (hy : Dominated Y) :
    ∃ e : HomotopyEquiv X Y, e.toFun = p := by
  obtain ⟨g,hg⟩ := dominatedLift p hp hy
  exact ⟨⟨p,g,dominatedReflect p hp hx _ _ (hg.comp (Homotopic.refl p)),hg⟩,rfl⟩

end Weak

open JointGeometry.Spectra.Specs
open scoped Topology
section Exterior
variable {N : Type} [TopologicalSpace N] {m : ℕ}

theorem quotientExists (A : Set N) (h : A.Nonempty) :
    ∃ (Q : BasedSpace.{0}) (q : C(N,Q)), Topology.IsQuotientMap q ∧
      (∀ x, q x = Q.point ↔ x ∈ A) ∧ Set.InjOn q Aᶜ := by
  obtain ⟨a,ha⟩ := h
  let R : Setoid N := {
    r := fun x y => x = y ∨ x ∈ A ∧ y ∈ A
    iseqv := {
      refl := fun x => Or.inl rfl
      symm := fun h => h.imp Eq.symm And.symm
      trans := by
        rintro x y z (rfl|⟨hx,hy⟩) h
        · exact h
        rcases h with rfl|⟨_,hz⟩
        · exact Or.inr ⟨hx,hy⟩
        exact Or.inr ⟨hx,hz⟩ } }
  refine ⟨based (Quotient R) (Quotient.mk R a),
    ⟨Quotient.mk R,continuous_quotient_mk'⟩,isQuotientMap_quotient_mk',?_,?_⟩
  · intro x
    change Quotient.mk R x = Quotient.mk R a ↔ x ∈ A
    rw [Quotient.eq]
    exact ⟨fun h => Or.elim h (fun e => e.symm ▸ ha) And.left,
      fun hx => Or.inr ⟨hx,ha⟩⟩
  · intro x hx y _ e
    exact Or.resolve_right (Quotient.exact (s := R) e) (fun h => hx h.1)

theorem exteriorMap (M : Model m) (c : ℝ) (h : OrientedDomain M c)
    (Q : BasedSpace.{0}) (q : C(cut M c,Q))
    (hq : ∀ x, q x = Q.point ↔ x ∈ boundarySet M c) :
    ∃ a : BasedMap (sourceSphere m) Q,
      (∀ x : cut M c, a.hom (x.val : OnePoint (E m)) = q x) ∧
      (∀ x : E m, x ∉ cut M c → a.hom (x : OnePoint (E m)) = Q.point) := by
  classical
  let D := cut M c
  let f : E m → Q := fun x => if hx : x ∈ D then q ⟨x,hx⟩ else Q.point
  have hf : ContinuousOn f (closure D) := by
    rw [h.1.isClosed.closure_eq,continuousOn_iff_continuous_domRestrict]
    have he : (cut M c).domRestrict f = q := by
      funext x
      exact dite_eq_left x.property
    rw [he]
    exact q.continuous
  have hb (x : E m) (hx : x ∈ frontier D) : f x = Q.point := by
    have hd : x ∈ D := (h.1.isClosed.frontier_subset hx)
    rw [show f x = q ⟨x,hd⟩ from dite_eq_left hd]
    exact (hq _).2 (h.2.2.1 ▸ hx : x ∈ level M c)
  let F : C(E m,Q) := ⟨D.piecewise f (fun _ => Q.point),
    continuous_piecewise hb hf continuousOn_const⟩
  have out (x : E m) (hx : x ∉ D) : F x = Q.point := Set.piecewise_eq_of_notMem D f (fun _ => Q.point) hx
  have ht : Filter.Tendsto F (Filter.coclosedCompact (E m)) (𝓝 Q.point) := by
    apply tendsto_const_nhds.congr'
    have hc : Dᶜ ∈ Filter.coclosedCompact (E m) := by
      rw [Filter.compl_mem_coclosedCompact,h.1.isClosed.closure_eq]
      exact h.1
    exact Filter.eventually_of_mem hc fun x hx => (out x hx).symm
  refine ⟨⟨OnePoint.continuousMapMk F Q.point ht,rfl⟩,?_,out⟩
  intro x
  change F x.val = q x
  exact (Set.piecewise_eq_of_mem D f (fun _ => Q.point) x.property).trans (dite_eq_left x.property)

end Exterior

namespace Nerve
open P202.Topology Set Convexity Classical
open private restrictVertices restrictVertices_finite from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SimplicialApproximation
variable {Y : Type} [TopologicalSpace Y] {J : Type}

def nerve (U : J → Set Y) : P202.Cellular.AbstractSimplicialComplex J where
  simplices := {s | s.Nonempty ∧ ∃ y, ∀ i ∈ s, y ∈ U i}
  nonempty _ h := h.1
  face h sub hn := ⟨hn,h.2.imp fun _ hy i hi => hy i (sub hi)⟩

variable (ρ : PartitionOfUnity J Y univ) {U : J → Set Y} (hρ : ρ.IsSubordinate U)

def coords (y : Y) : StdSimplex ℝ J where
  weights := ⟨ρ.finsupport y, fun j => ρ j y, fun _ => ρ.mem_finsupport y⟩
  nonneg j := ρ.nonneg j y
  total := ρ.sum_finsupport (mem_univ y)

include hρ in
lemma member (y : Y) {j : J} (hj : j ∈ (coords ρ y).weights.support) : y ∈ U j :=
  hρ j (subset_tsupport _ (Finsupp.mem_support_iff.mp hj : ρ j y ≠ 0))

def toNerve (hρ : ρ.IsSubordinate U) (y : Y) : (nerve U).Realization :=
  ⟨coords ρ y,StdSimplex.support_weights_nonempty _,y,fun _ hj => member ρ hρ y hj⟩

theorem toNerve_continuous : Continuous (toNerve ρ hρ) := by
  rw [continuous_iff_continuousAt]
  intro y
  let F := ρ.fintsupport y
  let V := {z | ρ.finsupport z ⊆ F}
  have hv : V ∈ 𝓝 y := ρ.eventually_finsupport_subset y
  let K := restrictVertices (nerve U) F
  let f : V → K.Realization := fun z =>
    ⟨coords ρ z.val,(toNerve ρ hρ z.val).property,z.property⟩
  have hf : Continuous f := by
    apply (finiteRealization_coordinateEmbedding K (restrictVertices_finite _ _)).continuous_iff.mpr
    apply continuous_pi
    intro j
    exact (ρ j).continuous.comp continuous_subtype_val
  have hi : K.simplices ⊆ (nerve U).simplices := fun _ h => h.1
  have hc : ContinuousOn (toNerve ρ hρ) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (inclusionRealization_continuous hi).comp hf
  exact hc.continuousAt hv

variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
def center (a : J → L) (p : (nerve U).Realization) : L :=
  p.val.weights.sum (fun i t => t • a i)

omit [TopologicalSpace Y] in
theorem center_continuous (a : J → L) :
    Continuous (center (U := U) a) := by
  rw [realization_continuous_iff]
  intro s
  have he (p : (nerve U).GeometricSimplex s) :
      center a ((nerve U).simplexChart s p) = ∑ i : s.val, p.weights i • a i.val := by
    change (p.weights.mapDomain Subtype.val).sum (fun i t => t • a i) = _
    rw [Finsupp.sum_mapDomain_index (fun i => zero_smul ℝ (a i))
      (fun i x y => add_smul x y (a i))]
    exact Finsupp.sum_fintype _ _ (fun _ => zero_smul _ _)
  simp only [Function.comp_def,he]
  exact continuous_finsetSum _ fun i _ =>
    (StdSimplex.continuous_weights_apply ℝ i).smul continuous_const

open Metric AffineMap
variable {V : Set L}

def cover (r : V → ℝ) (v : V) : Set V := Subtype.val ⁻¹' ball v.val (r v)

/-- The largest radius in a finite intersecting family suffices. -/
lemma segment_mem (r : V → ℝ) (h : ∀ v : V, ball v.val (2 * r v) ⊆ V)
    (p : (nerve (cover r)).Realization) (x : V)
    (hx : ∀ i ∈ p.val.weights.support, x ∈ cover r i) (t : I) :
    lineMap (center Subtype.val p) x.val t.val ∈ V := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image p.val.weights.support r p.property.1
  have hi' : dist x.val i.val < r i := hx i hi
  have ht : ∀ j ∈ p.val.weights.support, j.val ∈ ball i.val (2 * r i) := by
    intro j hj
    have hj' : dist x.val j.val < r j := hx j hj
    rw [mem_ball]
    linarith [dist_triangle j.val x.val i.val,dist_comm j.val x.val,hmax j hj]
  have cv := convex_ball i.val (2 * r i)
  exact h i (cv.lineMap_mem
    (cv.sum_mem (fun j _ => p.val.weights_nonneg j) p.val.total ht)
    (mem_ball.mpr (by linarith [dist_nonneg (x := x.val) (y := i.val)])) t.property)

theorem dominatedOpen (hV : IsOpen V) : Dominated V := by
  have radii (v : V) : ∃ r : ℝ, 0 < r ∧ ball v.val (2 * r) ⊆ V := by
    obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hV v.val v.property
    exact ⟨ε / 2,by linarith,by rwa [show 2 * (ε / 2) = ε by ring]⟩
  choose r hr h using radii
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (cover r)
    (fun _ => isOpen_ball.preimage continuous_subtype_val)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (hr x)⟩)
  let K := nerve (cover r)
  obtain ⟨cw,_⟩ := simplicialRealizationCW K
  let f : C(V,K.Realization) := ⟨toNerve ρ hρ,toNerve_continuous ρ hρ⟩
  have hm (p : K.Realization) : center Subtype.val p ∈ V := by
    obtain ⟨x,hx⟩ := p.property.2
    simpa using segment_mem r h p x hx 0
  let g : C(K.Realization,V) := ⟨fun p => ⟨_,hm p⟩,(center_continuous _).subtype_mk _⟩
  have ht (z : I × V) : lineMap (g (f z.2)).val z.2.val z.1.val ∈ V :=
    segment_mem r h (f z.2) z.2 (fun _ hj => member ρ hρ z.2 hj) z.1
  refine ⟨TopCat.of K.Realization,cw,f,g,⟨{
    toFun := fun z => ⟨_,ht z⟩
    continuous_toFun := ?_
    map_zero_left := fun x => Subtype.ext (lineMap_apply_zero _ _)
    map_one_left := fun x => Subtype.ext (lineMap_apply_one _ _) }⟩⟩
  apply Continuous.subtype_mk
  simp only [lineMap_apply_module]
  fun_prop

end Nerve

lemma retractDominated {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X,Y)) (r : C(Y,X)) (h : ∀ x, r (i x) = x) (d : Dominated Y) :
    Dominated X := by
  obtain ⟨W,cw,f,g,hg⟩ := d
  have e : r.comp ((ContinuousMap.id Y).comp i) = ContinuousMap.id X :=
    ContinuousMap.ext h
  refine ⟨W,cw,f.comp i,r.comp g,?_⟩
  rw [← e]
  exact (Homotopic.refl r).comp (hg.comp (Homotopic.refl i))

theorem dominatedFibre {m d : ℕ} {A : Set (E m)} {B : Set (E d)}
    (R : Neighborhood A) (S : Neighborhood B) (g : C(A,B)) (b : B) :
    Dominated (Fibre g b) := by
  obtain ⟨V,ho,hc,hi,r,hr⟩ := pathNeighborhood R S g b
  exact retractDominated ⟨fun z => ⟨_,hi z⟩,hc.subtype_mk _⟩ r hr (Nerve.dominatedOpen ho)


section Orientation
open DualCells ThickCap LocalSpec
variable {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
  [CWStructure X] [ConnectedSpace X] {k : ℕ}

theorem fibreOrientation (hf : Finite (Σ i, Cell X i)) (r : HomotopyEquiv N X)
    (A : Set N) (b : X) (U : Co (integers N) k)
    (hc : cocycle (integers N) A U) (hu : shiftedIso r.toFun A U (regular b)) :
    (∃ j : C(ThickFibre.Disk r.toFun A b,Fibre r.toFun b),
      Extends r.toFun A b j ∧
      Presents (relCycle (ThickFibre.rim (BoundaryFibre r.toFun A b)))
        (relZero (ThickFibre.rim (BoundaryFibre r.toFun A b))) (fibreValue r.toFun A b U j)) ∧
    ∃ H : ZChain (BoundaryFibre r.toFun A b) (k-1) → ℤ,
      (0 < k → Presents reduced (relZero ∅) H) ∧
      ∀ q, q+1 ≠ k → ∀ z : ZChain (BoundaryFibre r.toFun A b) q, reduced z → relZero ∅ z := by
  obtain ⟨_,j,D,hj,⟨R⟩,_,h⟩ := thickFibre hf r A b k U hc hu
  obtain ⟨_,hoff,hs,hz⟩ := dualGenerator R hu
  refine ⟨⟨j,hj,?_,hz,hs⟩,?_⟩
  · intro x y _ _
    unfold fibreValue
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ a b => add_mul a b _)
  · cases k with
    | zero => exact ⟨fun _ => 0, fun h => False.elim (by omega),hoff⟩
    | succ n =>
      let e : D.E 0 (n+1) ≃+ ℤ := (AddEquiv.ofBijective _ h.2.1).trans D.aug
      refine ⟨fun z => e (R.red n z),fun _ => ?_,hoff⟩
      obtain ⟨ha,hk,hs⟩ := R.suspension n
      refine ⟨fun x y hx hy => ?_,fun x hx => ?_,fun m => ?_⟩
      · exact (congrArg e (ha x y hx hy)).trans (map_add e _ _)
      · rw [map_eq_zero_iff _ e.injective]
        exact hk x hx
      · obtain ⟨z,hz,he⟩ := hs (e.symm m)
        exact ⟨z,hz,(congrArg e he).trans (e.apply_symm_apply m)⟩
end Orientation


section Polyhedron
open private splitWeights from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RegularNeighborhood
open Set AffineMap
variable {m : ℕ} (M : Model m) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
include hc hc'

theorem coreNeighborhood : Nonempty (Neighborhood (core M)) := by
  let V := interior M.K.space ∩ {x | M.height x < c}
  have hV : IsOpen V := isOpen_interior.inter (isOpen_lt M.height.continuous continuous_const)
  have hi : core M ⊆ V := by
    intro x hx
    exact ⟨(orientedDomain M hc hc').2.1 ⟨hx.1,hx.2.le.trans hc.le⟩,hx.2.trans_lt hc⟩
  obtain ⟨_,H,_,h1,hfix⟩ := (retractions M hc hc').1
  let j : C(V,cut M c) := ⟨fun x => ⟨x.val,interior_subset x.property.1,
    le_of_lt x.property.2⟩,continuous_subtype_val.subtype_mk _⟩
  exact ⟨⟨V,hV,hi,⟨fun x => ⟨_,h1 (j x)⟩,by
    apply Continuous.subtype_mk
    exact (H.continuous.comp (continuous_const.prodMk j.continuous)).subtype_val⟩,
    fun a => Subtype.ext (congrArg (fun z : cut M c => z.val) (hfix 1 (j ⟨_,hi a.property⟩) a.property))⟩⟩

theorem levelNeighborhood : Nonempty (Neighborhood (level M c)) := by
  let V := interior M.K.space ∩ M.height ⁻¹' Set.Ioo 0 1
  have hV : IsOpen V := isOpen_interior.inter (isOpen_Ioo.preimage M.height.continuous)
  have hi : level M c ⊆ V := fun x hx =>
    ⟨(orientedDomain M hc hc').2.1 ⟨hx.1,hx.2.le⟩,⟨hc.trans_eq hx.2.symm,hx.2.trans_lt hc'⟩⟩
  obtain ⟨P,hP,hs⟩ := splitWeights M
  let h : V → ℝ := fun x => M.height x.val
  have hh : Continuous h := M.height.continuous.comp continuous_subtype_val
  have h0 (x : V) : h x ≠ 0 := (show 0 < h x from x.property.2.1).ne'
  have h1 (x : V) : 1 - h x ≠ 0 := sub_ne_zero.mpr (show h x < 1 from x.property.2.2).ne'
  let f : V → E m := fun x => P x.val
  have hf : Continuous f := (hP.mono (show V ⊆ M.K.space from
    fun _ hx => interior_subset hx.1)).domRestrict
  let a : V → E m := fun x => (1 - h x)⁻¹ • f x
  let b : V → E m := fun x => (h x)⁻¹ • (x.val - f x)
  let g : V → E m := fun x => lineMap (a x) (b x) c
  have hg : Continuous g := by
    have ha : Continuous a := ((continuous_const.sub hh).inv₀ h1).smul hf
    have hb : Continuous b := (hh.inv₀ h0).smul (continuous_subtype_val.sub hf)
    simp only [g,lineMap_apply_module]
    exact ((continuous_const (y := 1-c)).smul ha).add ((continuous_const (y := c)).smul hb)
  have H (x : V) : g x ∈ level M c ∧ (x.val ∈ level M c → g x = x.val) := by
    obtain ⟨u,v,_,he,hf',hl⟩ := (hs x.val (interior_subset x.property.1) x.property.2.2).2.resolve_left
      (fun hz => h0 x hz.1)
    have heq : x.val - P x.val = M.height x.val • v := by
      rw [sub_eq_iff_eq_add,hf',add_comm,← lineMap_apply_module]
      exact he
    have ea : a x = u := by
      change (1 - M.height x.val)⁻¹ • P x.val = u
      rw [hf',inv_smul_smul₀ (h1 x)]
    have eb : b x = v := by
      change (M.height x.val)⁻¹ • (x.val - P x.val) = v
      rw [heq,inv_smul_smul₀ (h0 x)]
    change lineMap (a x) (b x) c ∈ _ ∧ (_ → lineMap (a x) (b x) c = _)
    rw [ea,eb]
    exact ⟨hl c ⟨hc.le,hc'.le⟩,fun hx => by rw [hx.2] at he; exact he.symm⟩
  exact ⟨⟨V,hV,hi,⟨fun x => ⟨_,(H x).1⟩,hg.subtype_mk _⟩,fun a =>
    Subtype.ext ((H ⟨_,hi a.property⟩).2 a.property)⟩⟩

theorem dominatedLevel (g : C(level M c,core M)) (b : core M) : Dominated (Fibre g b) := by
  obtain ⟨R⟩ := levelNeighborhood M hc hc'
  obtain ⟨S⟩ := coreNeighborhood M hc hc'
  exact dominatedFibre R S g b

end Polyhedron

section Transfer
open ThickFibre.Tracks unitInterval
variable {N X Y : Type} [TopologicalSpace N] [TopologicalSpace X] [TopologicalSpace Y]

lemma dominatedVia {W : Type} [TopologicalSpace W] (i : C(W,Y)) (d : C(Y,W))
    (h : (d.comp i).Homotopic (.id _)) (hy : Dominated Y) : Dominated W := by
  obtain ⟨T,cw,s,u,hu⟩ := hy
  exact ⟨T,cw,s.comp i,d.comp u,
    ((Homotopic.refl d).comp (hu.comp (Homotopic.refl i))).trans h⟩

/-- Postcomposition on paths has a left inverse up to homotopy, after
inserting endpoint tracks on both sides of the return path. -/
theorem changeBase (g : C(N,X)) (b : X) (e : HomotopyEquiv X Y)
    (h : Dominated (Fibre (e.toFun.comp g) (e.toFun b))) : Dominated (Fibre g b) := by
  obtain ⟨Q⟩ := e.left_inv.symm
  let i := bundle (e.toFun.comp g) (e.toFun b) (src (f := g) (b := b))
    (fun z t => e.toFun (run z t)) src_cont
    (e.toFun.continuous.comp ((run_cont.comp continuous_fst).eval continuous_snd))
    (fun z => by rw [run0]; rfl) (fun z => by rw [run1])
  let d := wrap Q g b (src (f := e.toFun.comp g) (b := e.toFun b)) (fun _ => 1)
    (fun z t => e.invFun (run z t)) src_cont continuous_const
    (e.invFun.continuous.comp ((run_cont.comp continuous_fst).eval continuous_snd))
    (fun z => by rw [run0]; exact (Q.map_one_left _).symm)
    (fun z => by rw [run1]; exact (Q.map_one_left _).symm)
  let L : C(I × Fibre g b,Fibre g b) := wrap Q g b (fun z => src z.2) Prod.fst
    (fun z t => Q (z.1,run z.2 t)) (src_cont.comp continuous_snd) continuous_fst
    (Q.continuous.comp (continuous_fst.fst.prodMk
      ((run_cont.comp continuous_fst.snd).eval continuous_snd)))
    (fun z => by rw [run0]) (fun z => by rw [run1])
  apply dominatedVia i d _ h
  apply Homotopic.symm
  refine ⟨⟨L,?_,?_⟩⟩
  · intro z
    refine equal rfl ?_
    intro t
    change splice 0 (before Q (g (src z)) 0)
      (fun s => splice 0 (before Q b 0) (fun j => Q (0,run z (σ j))) (σ s)) t = run z t
    rw [noDelay _ _ (by simp),noDelay (before Q b 0) (fun j => Q (0,run z (σ j))) (by simp)]
    simp
  · intro z
    refine equal rfl ?_
    intro t
    have he : (fun s : I => Q (1,run z (σ s))) =
        (fun s => e.invFun (run (i z) (σ s))) := funext fun _ => Q.map_one_left _
    change splice 1 (before Q (g (src z)) 1)
      (fun s => splice 1 (before Q b 1) (fun j => Q (1,run z (σ j))) (σ s)) t = _
    rw [he]
    rfl

end Transfer

open ThickFibre.Tracks in
theorem dominatedBoundary {m : ℕ} (M : Model m) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    {X : Type} [TopologicalSpace X] (r : HomotopyEquiv (cut M c) X) (b : X) :
    Dominated (BoundaryFibre r.toFun (boundarySet M c) b) := by
  obtain ⟨u⟩ := (retractions M hc hc').1.equiv
  let e := r.symm.trans u
  apply changeBase _ _ e
  let g := e.toFun.comp (ThickFibre.restrict r.toFun (boundarySet M c))
  let a : C(level M c,boundarySet M c) := ⟨fun x =>
    ⟨⟨x.val,x.property.1,x.property.2.le⟩,x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let d : C(boundarySet M c,level M c) := ⟨fun x => ⟨x.val.val,x.property⟩,
    continuous_subtype_val.subtype_val.subtype_mk _⟩
  let y := e.toFun b
  let i : C(Fibre g y,Fibre (g.comp a) y) :=
    bundle (g.comp a) y (fun z => d (src z)) (fun z t => run z t)
      (d.continuous.comp src_cont) ((run_cont.comp continuous_fst).eval continuous_snd)
      (fun z => run0 z) (fun z => run1 z)
  let j : C(Fibre (g.comp a) y,Fibre g y) :=
    bundle g y (fun z => a (src z)) (fun z t => run z t)
      (a.continuous.comp src_cont) ((run_cont.comp continuous_fst).eval continuous_snd)
      (fun z => run0 z) (fun z => run1 z)
  exact retractDominated i j (fun z => rfl) (dominatedLevel M hc hc' (g.comp a) y)


theorem dominatedSphere (k : ℕ) : Dominated ↥(Sphere k) := by
  let V := {x : EuclideanSpace ℝ (Fin k) | x ≠ 0}
  have hv : IsOpen V := isClosed_singleton.isOpen_compl
  have hu (x : Sphere k) : ‖x.val‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using x.property
  have hin (x : Sphere k) : x.val ∈ V := fun h => by simpa [h] using hu x
  have hn (z : V) : ‖z.val‖ ≠ 0 := norm_ne_zero_iff.mpr z.property
  let i : C(↥(Sphere k),V) := ⟨fun x => ⟨_,hin x⟩,continuous_subtype_val.subtype_mk _⟩
  let d : C(V,↥(Sphere k)) := ⟨fun z => ⟨‖z.val‖⁻¹ • z.val,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (hn z)]⟩,
    by apply Continuous.subtype_mk; exact (continuous_subtype_val.norm.inv₀ hn).smul continuous_subtype_val⟩
  apply retractDominated i d _ (Nerve.dominatedOpen hv)
  intro x
  apply Subtype.ext
  change ‖x.val‖⁻¹ • x.val = x.val
  rw [hu,inv_one,one_smul]

theorem sphereOfWeakMap {F : Type} [TopologicalSpace F] {k : ℕ} (hd : Dominated F)
    (p : C(↥(Sphere k),F)) (hw : HPi.Spec.weakEquivalence p) :
    ∃ e : HomotopyEquiv F ↥(Sphere k), e.invFun = p := by
  obtain ⟨e,he⟩ := inverseOfDominated p hw (dominatedSphere k) hd
  exact ⟨e.symm,he⟩

section Cone
variable {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
  (r : C(N,X)) (A : Set N)

def constantSquare :
    ThomFamily.Square (A := TopCat.of A) (X := TopCat.of N)
      (B := TopCat.of (Paths (ThickFibre.restrict r A))) (Y := TopCat.of X)
      (SpivakSpec.inclusion A) (projection r A) where
  total := ⟨fun a => ⟨(a,ContinuousMap.const I (r a.val)),rfl⟩,by
    apply Continuous.subtype_mk
    apply continuous_id.prodMk
    apply continuous_of_continuous_uncurry
    exact r.continuous.comp continuous_fst.subtype_val⟩
  base := r
  comm _ := rfl

abbrev inclPlus := ThomFamily.plusMap (A := TopCat.of A) (B := TopCat.of N)
  (SpivakSpec.inclusion A)

theorem coneProjection (Q : BasedSpace.{0}) (q : C(N,Q)) (hq : ∀ x, q x = Q.point ↔ x ∈ A) :
    ∃ e : BasedMap (mappingCone (inclPlus A)) Q,
      (∀ x, e.hom (coneInclusion (inclPlus A) (.inl x)) = q x) ∧
      ∀ t a, e.hom (coneCylinder (inclPlus A) (t,a)) = Q.point := by
  let f : C(TOP05.Spaces.plus (TopCat.of N),Q) :=
    ⟨Sum.elim q (fun _ => Q.point), continuous_sumElim.mpr ⟨q.continuous,continuous_const⟩⟩
  let d : C(I × TOP05.Spaces.plus (TopCat.of A),Q) := .const _ Q.point
  refine ⟨⟨⟨Quot.lift (Sum.elim f d) ?_,continuous_quot_lift _
    (continuous_sumElim.mpr ⟨f.continuous,d.continuous⟩)⟩,rfl⟩,fun _ => rfl,fun _ _ => rfl⟩
  intro _ _ h
  cases h with
  | bottom x =>
    cases x with
    | inl x => exact ((hq _).2 x.property).symm
    | inr => rfl
  | top => rfl
  | base => rfl

end Cone

section Hurewicz
open P202Specs.Topology P202Specs.RelativeFundamentalClass
open HRel.Spec HDiskClass.Spec HPi.Spec
variable {X : Type} [TopologicalSpace X] [HCG.Spec.Generated X]

/-- The relative argument applies to a mapping cylinder once the pair
is 1-connected and the relative integral homology vanishes. -/
theorem weakOfAcyclic (A : Set X) (hc : relativeConnected 1 A)
    (hj : ∀ a b : A, Joined a b) (hs : ∀ a : A, Subsingleton (positivePi 0 A a))
    (hz : ∀ n, Subsingleton ((R (n+2)).obj (boundaryPair X A))) :
    weakEquivalence (SpivakSpec.inclusion A) := by
  obtain ⟨_,h,_,_,_,_,_,_,_,_,hr,_⟩ := C2_8.hurewicz.{0}
  apply (HRelWeak.vanishing A).mpr
  refine ⟨hc.1,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hc.2 0 le_rfl
    | succ n =>
      have hconn : relativeConnected (n+1) A :=
        ⟨hc.1,fun j hj => ih j (by omega)⟩
      intro a
      let := hz n
      exact (hr n X A a hj hs hconn).1.1.subsingleton

/-- Represent any class in the first potentially nonzero positive
homology degree by pushing forward a fixed generator of a sphere. -/
theorem sphereRepresentative (n : ℕ) (x : X) (hj : ∀ a b : X, Joined a b)
    (hs : ∀ a : X, Subsingleton (positivePi 0 X a))
    (hz : ∀ j < n, Subsingleton ((H (j+2)).obj (TopCat.of X))) :
    ∃ e : (H (n+2)).obj (TopCat.of (ULift.{0} ↥(P202.Cellular.Sphere (n+3)))) ≃ₗ[ℤ] ℤ,
    ∀ z : (H (n+2)).obj (TopCat.of X),
      ∃ g : C(↥(P202.Cellular.Sphere (n+3)),X),
        (H (n+2)).map (TopCat.ofHom (⟨fun a => g a.down,
          g.continuous.comp continuous_uliftDown⟩ :
          C(ULift.{0} ↥(P202.Cellular.Sphere (n+3)),X))) (e.symm 1) = z := by
  obtain ⟨_,_,f,_,_,_,_,_,_,hsp,_,ha,_⟩ := C2_8.hurewicz.{0}
  have low (r : ℕ) (hr : r+1 ≤ n+1) : ∀ a : X, Subsingleton (positivePi r X a) := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      cases r with
      | zero => exact hs
      | succ r =>
        intro a
        let := hz r (by omega)
        exact (ha r X a (fun y => hj y a)
          (fun j hj => ih j (by omega) (by omega))).1.1.subsingleton
  obtain ⟨E,_,q,hq,hb,hi,_⟩ := HCubeSphere.oriented (n+1)
  let p := E OnePoint.infty
  let Q : CubeMap (n+2) p := ⟨q,fun t ht => (hb t).mpr ht⟩
  obtain ⟨e,he⟩ := hsp n p Q hq hb hi
  obtain ⟨F,hF,_,hclass,_⟩ := HCubeSphere.descent (n+1) p q hq hb hi X x
  refine ⟨e,fun z => ?_⟩
  obtain ⟨a,ha'⟩ := (ha n X x (fun y => hj y x) low).1.2 z
  obtain ⟨g,rfl⟩ := hclass a
  exact ⟨g.map,(he X x g (F g) (hF g)).symm.trans ha'⟩

end Hurewicz
end IndexGeometry.TOP08.Spivak

namespace IndexGeometry.TOP08.Spivak
open scoped unitInterval
open ContinuousMap RegularNeighborhood ThickFibre SpivakSpec ThickFibre.Tracks
set_option maxHeartbeats 800000
namespace Connectivity
variable {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
  (f : C(N,X)) (A : Set N) (b : X)

def into : C(BoundaryFibre f A b,Fibre f b) :=
  bundle f b (fun z => (src z).val) (fun z => run z) src_cont.subtype_val
    ((run_cont.comp continuous_fst).eval continuous_snd)
    (fun z => z.val.property) (fun z => z.property)

def waitPath : C(I × BoundaryFibre f A b, BoundaryFibre f A b) :=
  bundle (ThickFibre.restrict f A) b (fun z => src z.2)
    (fun z => splice z.1 (fun _ => f (src z.2).val) (run z.2))
    (src_cont.comp continuous_snd)
    (splice_cont (a := fun z : (I × BoundaryFibre f A b) × I => fun _ => f (src z.1.2).val)
      (b := fun z => run z.1.2) continuous_fst.fst continuous_snd
      (f.continuous.comp (src_cont.comp continuous_fst.fst.snd).subtype_val)
      ((run_cont.comp continuous_fst.fst.snd).eval continuous_snd)
      (fun z => (run0 z.1.2).symm))
    (fun _ => Tracks.start _ _ _) (fun _ => (finishAt _ _ _).trans (run1 _))

def delay : C(BoundaryFibre f A b,BoundaryFibre f A b) :=
  (waitPath f A b).comp ⟨fun z => (1,z),continuous_const.prodMk continuous_id⟩

def delayHomotopy : (ContinuousMap.id _).Homotopy (delay f A b) := by
  refine ⟨waitPath f A b,?_,fun _ => rfl⟩
  intro z
  refine equal rfl ?_
  exact noDelay (fun _ => f (src z).val) (run z) (run0 z).symm

lemma delayReflect {Y : Type} [TopologicalSpace Y] {d : C(Y,Y)}
    (H : (ContinuousMap.id Y).Homotopy d) {x y : Y} (p q : Path x y)
    (h : (p.map d.continuous).Homotopic (q.map d.continuous)) : p.Homotopic q := by
  open Path.Homotopic.Quotient in
    have e (u : Path x y) :
        (Path.Homotopic.Quotient.mk u).trans (Path.Homotopic.Quotient.mk (H.evalAt y)) = (Path.Homotopic.Quotient.mk (H.evalAt x)).trans (Path.Homotopic.Quotient.mk (u.map d.continuous)) :=
      Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H u)
    have he := (e p).trans ((congrArg (fun a => (Path.Homotopic.Quotient.mk (H.evalAt x)).trans a)
      (show Path.Homotopic.Quotient.mk (p.map d.continuous) = Path.Homotopic.Quotient.mk (q.map d.continuous) from Path.Homotopic.Quotient.eq.mpr h)).trans
        (e q).symm)
    have h' := congrArg (fun a : Path.Homotopic.Quotient x (d y) => a.trans (Path.Homotopic.Quotient.mk (H.evalAt y)).symm) he
    let t : Path.Homotopic.Quotient y (d y) := Path.Homotopic.Quotient.mk (H.evalAt y)
    have cancel (u : Path.Homotopic.Quotient x y) : (u.trans t).trans t.symm = u :=
      (trans_assoc u t t.symm).trans
        ((congrArg (fun v : Path.Homotopic.Quotient y y => u.trans v) (trans_symm t)).trans
          (trans_refl u))
    exact Path.Homotopic.Quotient.eq.mp ((cancel _).symm.trans (h'.trans (cancel _)))

variable {m : ℕ} {D B : Set (E m)}
abbrev sub (D B : Set (E m)) : Set D := {x | x.val ∈ B}

theorem push (h : TwoConnected D B) (r : C(D,X)) (b : X)
    {j : ℕ} (hj : j ≤ 2) (u : C((Fin j → I),Fibre r b))
    (hu : ∀ z ∈ RegularNeighborhood.rim j, (src (u z)).val ∈ B) :
    ∃ v : C((Fin j → I), BoundaryFibre r (sub D B) b),
      ∀ z ∈ RegularNeighborhood.rim j, ∀ a, u z = into r (sub D B) b a →
        v z = delay r (sub D B) b a := by
  let f : C((Fin j → I),D) := (forget r b).comp u
  obtain ⟨g,hg,⟨H⟩⟩ := h.2 j hj f hu
  let L (z : Fin j → I) (s : I) := r (H (s,z))
  have L0 (z) : L z 0 = run (u z) 0 := by
    unfold L
    exact (congrArg r (H.toHomotopy.map_zero_left z)).trans (run0 (u z)).symm
  let v : C((Fin j → I),BoundaryFibre r (sub D B) b) :=
    bundle (ThickFibre.restrict r (sub D B)) b (fun z => ⟨g z,hg z⟩)
      (fun z => splice 1 (L z) (run (u z))) (g.continuous.subtype_mk _)
      (splice_cont (W := (Fin j → I) × I) (t := fun _ => 1) (a := fun z => L z.1) (b := fun z => run (u z.1))
        continuous_const continuous_snd
        (r.continuous.comp (H.continuous.comp (continuous_snd.prodMk continuous_fst.fst)))
        ((run_cont.comp (u.continuous.comp continuous_fst.fst)).eval continuous_snd)
        (fun z => L0 z.1))
      (fun z => (Tracks.start _ _ _).trans (congrArg r (H.toHomotopy.map_one_left z)))
      (fun z => (finishAt _ _ _).trans (run1 _))
  refine ⟨v,fun z hz a ha => ?_⟩
  have he : f z = (src a).val := congrArg src ha
  have ht : L z = fun _ => r (src a).val := by
    funext t
    exact congrArg r ((H.eq_fst t hz).trans he)
  refine equal (Subtype.ext ((H.toHomotopy.map_one_left z).symm.trans
    ((H.eq_fst 1 hz).trans he))) ?_
  intro s
  change splice 1 (L z) (run (u z)) s = splice 1 (fun _ => r (src a).val) (run a) s
  rw [ht,ha]
  rfl

variable (h : TwoConnected D B) (r : HomotopyEquiv D X) (y : X)
include h

lemma fill {j : ℕ} (hj : j ≤ 2) (u : C((Fin j → I),Fibre r.toFun y))
    (hu : ∀ z ∈ RegularNeighborhood.rim j, ∃ a, u z = into r.toFun (sub D B) y a) :
    ∃ v : C((Fin j → I),BoundaryFibre r.toFun (sub D B) y),
      ∀ z ∈ RegularNeighborhood.rim j, ∀ a, u z = into r.toFun (sub D B) y a →
        v z = delay r.toFun (sub D B) y a := by
  apply push h r.toFun y hj u
  intro z hz
  obtain ⟨a,ha⟩ := hu z hz
  rw [ha]
  exact (src a).property

theorem connected : PathConnectedSpace (BoundaryFibre r.toFun (sub D B) y) := by
  let i := into r.toFun (sub D B) y
  let H := delayHomotopy r.toFun (sub D B) y
  let : ContractibleSpace (Fibre r.toFun y) :=
    (contractible_iff_id_nullhomotopic _).mpr (equivNull r y)
  constructor
  · obtain ⟨z⟩ := (inferInstance : Nonempty (Fibre r.toFun y))
    obtain ⟨v,_⟩ := fill h r y (j := 0) (by decide) (.const _ z)
      (fun _ hz => Fin.elim0 hz.choose)
    exact ⟨v (fun _ => 0)⟩
  intro a b
  let p := PathConnectedSpace.somePath (i a) (i b)
  let u : C((Fin 1 → I),Fibre r.toFun y) :=
    ⟨fun z => p (z 0),p.continuous.comp (continuous_apply _)⟩
  have hu (z) (hz : z ∈ RegularNeighborhood.rim 1) : ∃ a, u z = i a := by
    obtain ⟨j,hj⟩ := hz
    rw [Subsingleton.elim j 0] at hj
    change ∃ a, p (z 0) = i a
    rcases hj with e|e
    · exact ⟨a,e.symm ▸ p.source⟩
    · exact ⟨b,e.symm ▸ p.target⟩
  obtain ⟨v,hv⟩ := fill h r y (j := 1) (by decide) u hu
  let q : Path (delay r.toFun (sub D B) y a) (delay r.toFun (sub D B) y b) :=
    ⟨⟨fun t => v (fun _ => t),v.continuous.comp (continuous_pi fun _ => continuous_id)⟩,
      hv _ ⟨0,Or.inl rfl⟩ a p.source,hv _ ⟨0,Or.inr rfl⟩ b p.target⟩
  exact ⟨((H.evalAt a).trans q).trans (H.evalAt b).symm⟩

theorem simplyConnected : SimplyConnectedSpace (BoundaryFibre r.toFun (sub D B) y) := by
  refine simply_connected_iff_paths_homotopic'.mpr ⟨connected h r y,?_⟩
  intro a b p q
  let i := into r.toFun (sub D B) y
  let : ContractibleSpace (Fibre r.toFun y) :=
    (contractible_iff_id_nullhomotopic _).mpr (equivNull r y)
  obtain ⟨H⟩ := (simply_connected_iff_paths_homotopic'.mp
    (inferInstance : SimplyConnectedSpace (Fibre r.toFun y))).2
      (p.map i.continuous) (q.map i.continuous)
  let u : C((Fin 2 → I),Fibre r.toFun y) :=
    ⟨fun z => H (z 0,z 1),H.continuous.comp ((continuous_apply _).prodMk (continuous_apply _))⟩
  have hu (z) (hz : z ∈ RegularNeighborhood.rim 2) : ∃ x, u z = i x := by
    change ∃ x, H (z 0,z 1) = i x
    obtain ⟨j,hj⟩ := hz
    fin_cases j
    · change z 0 = 0 ∨ z 0 = 1 at hj
      rcases hj with e|e
      · rw [e]; exact ⟨p (z 1), H.toHomotopy.map_zero_left _⟩
      · rw [e]; exact ⟨q (z 1), H.toHomotopy.map_one_left _⟩
    · change z 1 = 0 ∨ z 1 = 1 at hj
      rcases hj with e|e
      · rw [e]; exact ⟨a,H.source _⟩
      · rw [e]; exact ⟨b,H.target _⟩
  obtain ⟨v,hv⟩ := fill h r y (j := 2) le_rfl u hu
  let s : I × I → Fin 2 → I := fun w => ![w.1,w.2]
  have hs : Continuous s := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
  apply delayReflect (delayHomotopy r.toFun (sub D B) y)
  refine ⟨{ toHomotopy := ⟨⟨v ∘ s,v.continuous.comp hs⟩,?_,?_⟩
            prop' := ?_ }⟩
  · intro t
    exact hv (s (0,t)) ⟨0,Or.inl rfl⟩ (p t) (H.toHomotopy.map_zero_left t)
  · intro t
    exact hv (s (1,t)) ⟨0,Or.inr rfl⟩ (q t) (H.toHomotopy.map_one_left t)
  · intro t x hx
    rcases hx with (rfl|hx)
    · exact hv (s (t,0)) ⟨1,Or.inl rfl⟩ (p 0) ((H.source t).trans (congrArg i p.source.symm))
    · change x = 1 at hx
      subst x
      exact hv (s (t,1)) ⟨1,Or.inr rfl⟩ (p 1) ((H.target t).trans (congrArg i p.target.symm))

end Connectivity
end IndexGeometry.TOP08.Spivak

namespace IndexGeometry.TOP08.Spivak
open P202Specs.SingularChains JointTopology.Homotopy.HDiskClass.Spec
open CategoryTheory CategoryTheory.Limits DualCells ThickFibre
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private theorem presentationIso (S : ShortComplex (ModuleCat.{0} ℤ))
    {G : Type} [AddCommGroup G] (π : S.X₂ → G)
    (hp : Presents (fun z => S.g z = 0) (fun z => ∃ w, S.f w = z) π) :
    Nonempty (S.homology ≃+ G) := by
  let l : S.g.hom.ker →+ G := {
    toFun z := π z.val
    map_zero' := (hp.2.1 0 (map_zero S.g.hom)).mpr ⟨0,map_zero S.f.hom⟩
    map_add' x y := hp.1 x.val y.val x.property y.property }
  letI : Module ℤ S.g.hom.ker := S.g.hom.ker.module
  let L : S.g.hom.ker →ₗ[ℤ] G := {
    __ := l
    map_smul' := fun c x => (congrArg l (int_smul_eq_zsmul (inferInstanceAs (Module ℤ S.g.hom.ker)) c x)).trans (map_zsmul l c x) }
  have he : S.moduleCatToCycles.range = L.ker := by
    ext z
    change (∃ w, S.moduleCatToCycles w = z) ↔ π z.val = 0
    rw [hp.2.1 _ z.property]
    exact ⟨fun ⟨w,hw⟩ => ⟨w,congrArg Subtype.val hw⟩,
      fun ⟨w,hw⟩ => ⟨w,Subtype.ext hw⟩⟩
  have hs : Function.Surjective L := by
    intro a
    obtain ⟨z,hz,ha⟩ := hp.2.2 a
    exact ⟨⟨z,hz⟩,ha⟩
  refine ⟨S.moduleCatHomologyIso.toLinearEquiv.toAddEquiv.trans ?_⟩
  change (S.g.hom.ker ⧸ S.moduleCatToCycles.range) ≃+ G
  rw [he]
  letI : Module ℤ (S.g.hom.ker ⧸ L.ker) := Submodule.Quotient.module _
  exact (LinearMap.quotKerEquivOfSurjective L hs).toAddEquiv

variable {Y : Type} [TopologicalSpace Y] {n : ℕ}

theorem ordinaryOfPresentation {G : Type} [AddCommGroup G]
    {π : ZChain Y (n+1) → G} (hp : Presents reduced (relZero ∅) π) :
    Nonempty ((H (n+1)).obj (TopCat.of Y) ≃+ G) := by
  let C := complex ℤ ℤ (TopCat.of Y)
  let S := C.sc' (n+2) (n+1) n
  have hc (z : ZChain Y (n+1)) : reduced z ↔ S.g z = 0 :=
    Coefficients.emptySupport (FlagComparison.integralD Y n z)
  have hb (z : ZChain Y (n+1)) : relZero ∅ z ↔ ∃ w, S.f w = z :=
    ConePair.absolute_zero z
  have hπ : Presents (fun z => S.g z = 0) (fun z => ∃ w, S.f w = z) π :=
    ⟨fun x y hx hy => hp.1 _ _ ((hc _).mpr hx) ((hc _).mpr hy),
     fun x hx => (hp.2.1 x ((hc _).mpr hx)).trans (hb _),
     fun g => by
      obtain ⟨x,hx,e⟩ := hp.2.2 g
      exact ⟨x,(hc x).mp hx,e⟩⟩
  obtain ⟨e⟩ := presentationIso S π hπ
  let i := C.extendHomologyIso (degreeEmbedding 0) (j := n+1) (j' := ((n+1 : ℕ) : ℤ))
    (by change (0 : ℤ) + ↑(n+1 : ℕ) = _; omega)
  let j := ShortComplex.homologyMapIso (C.isoSc' (n+2) (n+1) n (by simp) (by simp))
  exact ⟨(i ≪≫ j).toLinearEquiv.toAddEquiv.trans e⟩

theorem ordinaryVanish (hz : ∀ z : ZChain Y (n+1), reduced z → relZero ∅ z) :
    Subsingleton ((H (n+1)).obj (TopCat.of Y)) := by
  have hp : Presents reduced (relZero ∅) (fun _ : ZChain Y (n+1) => (0 : Fin 1)) := by
    refine ⟨fun _ _ _ _ => Subsingleton.elim _ _,fun x hx => iff_of_true rfl (hz x hx),
      fun a => ⟨0,?_,Subsingleton.elim _ _⟩⟩
    exact (ConePair.reduced_iff _).mpr (map_zero (FlagComparison.integralD Y n))
  obtain ⟨e⟩ := ordinaryOfPresentation hp
  exact e.injective.subsingleton


open TopologicalSpace P202.Cellular
open Set in
lemma secondCountableImage {T : Type} [TopologicalSpace T] [CompactSpace T]
    [SecondCountableTopology T] [T2Space Y] (f : T → Y) (hf : Continuous f)
    (hs : Function.Surjective f) : SecondCountableTopology Y := by
  obtain ⟨B,hB,_,hb⟩ := exists_countable_basis T
  let W : Set (Set T) → Set Y := fun F => (f '' (⋃₀ F)ᶜ)ᶜ
  apply IsTopologicalBasis.secondCountableTopology _
    ((countable_ofPred_finite_subset hB).image W)
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨F,⟨_,hF⟩,rfl⟩
    exact (hf.isClosedMap _ (isOpen_sUnion fun t ht => hb.isOpen (hF ht)).isClosed_compl).isOpen_compl
  intro y U hy hU
  let P := {s ∈ B | s ⊆ f ⁻¹' U}
  have hc : IsCompact (f ⁻¹' {y}) := (isClosed_singleton.preimage hf).isCompact
  have hsub : f ⁻¹' {y} ⊆ ⋃ s ∈ P, s := by
    intro x hx
    obtain ⟨s,hb',hx',hs'⟩ := hb.exists_subset_of_mem_open
      (show x ∈ f ⁻¹' U from (show f x ∈ U from (show f x = y from hx).symm ▸ hy)) (hU.preimage hf)
    exact mem_iUnion₂.mpr ⟨s,⟨hb',hs'⟩,hx'⟩
  obtain ⟨F,hF,hfin,hcover⟩ := hc.elim_finite_subcover_image
    (b := P) (c := fun s => s) (fun _ h => hb.isOpen h.1) hsub
  refine ⟨W F,⟨F,⟨hfin,fun s h => (hF h).1⟩,rfl⟩,?_,?_⟩
  · rintro ⟨x,hx,e⟩
    obtain ⟨s,hs',hx'⟩ := mem_iUnion₂.mp (hcover (show x ∈ f ⁻¹' {y} from e))
    exact hx ⟨s,hs',hx'⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := hs z
    have h : x ∈ ⋃₀ F := by_contra fun hn => hz ⟨x,hn,rfl⟩
    obtain ⟨s,hf',hx⟩ := h
    exact (hF hf').2 hx

theorem countableCW [CWStructure Y] (hf : Finite (Σ i,Cell Y i)) :
    SecondCountableTopology Y := by
  let : T2Space Y := CWStructure.hausdorff
  let T := Σ c : (Σ i,Cell Y i), P202.Cellular.Disk c.1
  let f : T → Y := fun z => characteristic Y z.1.1 z.1.2 z.2
  refine secondCountableImage f (continuous_sigma fun c => (characteristic Y c.1 c.2).continuous) ?_
  intro y
  obtain ⟨i,c,u,hu⟩ := Set.mem_iUnion₂.mp
    (show y ∈ ⋃ i, ⋃ c : Cell Y i, openCell Y i c by rw [CWStructure.cover]; trivial)
  exact ⟨⟨⟨i,c⟩,interiorInclusion i u⟩,hu⟩


open JointTopology.Homotopy P202Specs.Topology ThickCap LocalSpec
open ContinuousMap RegularNeighborhood SpivakSpec

private lemma bijectiveOfOne {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ ℤ) (d : N ≃+ ℤ) (L : M →+ N) (h : L (e.symm 1) = d.symm 1) :
    Function.Bijective L := by
  have he : (L : M → N) = (e.trans d.symm : M → N) := by
    funext x
    obtain ⟨i,rfl⟩ := e.symm.surjective x
    change L (e.symm i) = d.symm (e (e.symm i))
    rw [e.apply_symm_apply]
    have hi : i = i • (1 : ℤ) := by simp
    exact (congrArg (fun z => L (e.symm z)) hi).trans (by
      rw [map_zsmul,map_zsmul,h,← map_zsmul,← hi])
  rw [he]
  exact (e.trans d.symm).bijective

abbrev raised {Z : Type} [TopologicalSpace Z] (g : C(Z,Y)) :
    C(ULift.{0} Z,Y) := ⟨fun a => g a.down,g.continuous.comp continuous_uliftDown⟩

theorem generatorMap [SimplyConnectedSpace Y] [CompactlyGeneratedSpace Y]
    (d : (H (n+2)).obj (TopCat.of Y) ≃+ ℤ)
    (hz : ∀ j < n, Subsingleton ((H (j+2)).obj (TopCat.of Y))) :
    ∃ g : C(↥(P202.Cellular.Sphere (n+3)),Y),
      Function.Bijective ((H (n+2)).map (TopCat.ofHom (raised g))) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  obtain ⟨e,h⟩ := sphereRepresentative n x PathConnectedSpace.joined
    (fun y => (higherPiOneEquiv y).injective.subsingleton) hz
  obtain ⟨g,hg⟩ := h (d.symm 1)
  exact ⟨g,bijectiveOfOne e.toAddEquiv d
    ((H (n+2)).map (TopCat.ofHom (raised g))).hom.toAddMonoidHom hg⟩

theorem boundaryGenerator {m : ℕ} {M : Model m} {c : ℝ}
    [CWStructure Y] [ConnectedSpace Y] (hf : Finite (Σ i, Cell Y i))
    (h : TwoConnected (cut M c) (level M c)) (r : HomotopyEquiv (cut M c) Y)
    (b : Y) (U : Co (integers (cut M c)) (n+3))
    (hc : cocycle (integers (cut M c)) (boundarySet M c) U)
    (hu : shiftedIso r.toFun (boundarySet M c) U (regular b)) :
    ∃ g : C(↥(P202.Cellular.Sphere (n+3)),BoundaryFibre r.toFun (boundarySet M c) b),
      Function.Bijective ((H (n+2)).map (TopCat.ofHom (raised g))) := by
  let : SecondCountableTopology Y := countableCW hf
  let : SimplyConnectedSpace (BoundaryFibre r.toFun (boundarySet M c) b) :=
    Connectivity.simplyConnected h r b
  obtain ⟨_,π,hπ,hz⟩ := fibreOrientation hf r (boundarySet M c) b U hc hu
  obtain ⟨d⟩ := ordinaryOfPresentation (n := n+1) (hπ (by omega))
  exact generatorMap d (fun j hj => ordinaryVanish (hz (j+2) (by omega)))

private theorem unraise {Z : Type} [TopologicalSpace Z] (g : C(Z,Y)) (j : ℕ)
    (hg : Function.Bijective ((H j).map (TopCat.ofHom (raised g)))) :
    Function.Bijective ((H j).map (TopCat.ofHom g)) := by
  let e : TopCat.of Z ≅ TopCat.of (ULift.{0} Z) :=
    ⟨TopCat.ofHom ⟨ULift.up,continuous_uliftUp⟩,TopCat.ofHom ⟨ULift.down,continuous_uliftDown⟩,
     rfl,rfl⟩
  have he : TopCat.ofHom g = e.hom ≫ TopCat.ofHom (raised g) := rfl
  rw [he,Functor.map_comp]
  exact hg.comp (ConcreteCategory.bijective_of_isIso ((H j).mapIso e).hom)

open P202Specs.SpheresDisks in
theorem sphereOff (j k : ℕ) (hj : 0 < j) (hne : j ≠ k) :
    Subsingleton ((H j).obj (sphere k)) := by
  have h0 := (P202.SpheresDisks.sphereHomology ℤ ℤ k j).2 hne
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((P202.SingularDegreeZero.reducedPositiveIso ℤ ℤ (sphere k) j hj).isZero_iff.mp h0)

theorem positiveComparison {m : ℕ} {M : Model m} {c : ℝ}
    [CWStructure Y] [ConnectedSpace Y] (hf : Finite (Σ i, Cell Y i))
    (h : TwoConnected (cut M c) (level M c)) (r : HomotopyEquiv (cut M c) Y)
    (b : Y) (U : Co (integers (cut M c)) (n+3))
    (hc : cocycle (integers (cut M c)) (boundarySet M c) U)
    (hu : shiftedIso r.toFun (boundarySet M c) U (regular b)) :
    ∃ g : C(↥(P202.Cellular.Sphere (n+3)),BoundaryFibre r.toFun (boundarySet M c) b),
      ∀ j : ℕ, 0 < j → Function.Bijective ((H j).map (TopCat.ofHom g)) := by
  obtain ⟨g,hg⟩ := boundaryGenerator hf h r b U hc hu
  obtain ⟨_,_,_,hz⟩ := fibreOrientation hf r (boundarySet M c) b U hc hu
  refine ⟨g,fun j hj => ?_⟩
  by_cases he : j = n+2
  · subst j
    exact unraise g _ hg
  cases j with
  | zero => omega
  | succ j =>
    let := sphereOff (j+1) (n+2) hj he
    let := ordinaryVanish (hz (j+1) (by omega))
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

end IndexGeometry.TOP08.Spivak

namespace IndexGeometry.TOP08.Spivak
open JointTopology.Homotopy HRel.Spec HDiskClass.Spec HPi.Spec
open P202Specs.Topology P202Specs.RelativeFundamentalClass
open P202Specs.RelativeSingularChains CategoryTheory HomologicalComplex
open P202.Topology P202.Topology.MappingCylinder
open private chainWeak from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma relativeVanishing (P : Pair.{0})
    (h : ∀ j : ℕ, 0 < j → Function.Bijective ((H j).map P.inclusion)) (n : ℕ) :
    Subsingleton ((R (n+2)).obj P) := by
  have hs : (sequence K P).ShortExact :=
    (shortExact_iff_degreewise_shortExact _).mpr
      (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)
  let i := ((n+2 : ℕ) : ℤ)
  let j := ((n+1 : ℕ) : ℤ)
  have hij : (ComplexShape.down ℤ).Rel i j := by
    change j + 1 = i
    unfold j i
    omega
  have hz (x : (R (n+2)).obj P) : x = 0 := by
    have ha : hs.δ i j hij x = 0 := by
      apply (h (n+1) (by omega)).1
      rw [map_zero]
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (hs.δ_comp i j hij)) x
    obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hs.homology_exact₃ i j hij) x ha
    obtain ⟨z,hz⟩ := (h (n+2) (by omega)).2 y
    subst y
    exact hy.symm.trans ((ShortComplex.moduleCat_zero_apply
      (ShortComplex.mk _ _ (show homologyMap (inclusion K P) i ≫ homologyMap (projection K P) i = 0 by
        rw [← homologyMap_comp,show inclusion K P ≫ projection K P = 0 from CategoryTheory.Limits.cokernel.condition _,homologyMap_zero])) z))
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

lemma weakInclusion [SimplyConnectedSpace X] [CompactlyGeneratedSpace X] (A : Set X)
    [SimplyConnectedSpace A]
    (h : ∀ j : ℕ, 0 < j → Function.Bijective ((H j).map (boundaryPair X A).inclusion)) :
    weakEquivalence (SpivakSpec.inclusion A) := by
  apply weakOfAcyclic A _ PathConnectedSpace.joined
    (fun a => (higherPiOneEquiv a).injective.subsingleton)
    (relativeVanishing (boundaryPair X A) h)
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  refine ⟨fun z => ⟨a,PathConnectedSpace.joined _ _⟩,?_⟩
  intro n hn x
  have he : n = 0 := by omega
  subst n
  have hs : Function.Surjective (C1_2.inc 0 A x) := by
    intro u
    apply ((HPairLow.tail _ A x).1 _ C1_2.incFormula u).mpr
    exact Subsingleton.elim _ _
  let : Subsingleton (HigherPi 1 X x.val) := (higherPiOneEquiv x.val).injective.subsingleton
  exact hs.subsingleton

lemma weakHomologyBijective [CompactlyGeneratedSpace X] (f : C(X,Y))
    (hf : weakEquivalence f) (j : ℕ) : Function.Bijective ((H j).map (TopCat.ofHom f)) := by
  have q := chainWeak C2_4.weakHomology f hf
  have : IsIso (homologyMap (K.map (TopCat.ofHom f)) (j : ℤ)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (q.quasiIsoAt _)
  exact ConcreteCategory.bijective_of_isIso (homologyMap (K.map (TopCat.ofHom f)) (j : ℤ))


/-- The positive degrees suffice since both spaces are simply connected. -/
theorem positiveWhitehead [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    [SecondCountableTopology X] [CompactlyGeneratedSpace Y]
    (g : C(X,Y)) (hg : ∀ j : ℕ, 0 < j → Function.Bijective ((H j).map (TopCat.ofHom g))) :
    weakEquivalence g := by
  let : CompactlyGeneratedSpace (Space g) :=
    uCompactlyGeneratedSpace_of_coinduced (MappingCylinder.projection g).continuous rfl
  let : SimplyConnectedSpace (Space g) := (retractEquivalence g).simplyConnectedSpace
  let A := Set.range (bottom g)
  let e : X ≃ₜ A := (bottom_closedEmbedding g).isEmbedding.toHomeomorph
  let : SimplyConnectedSpace A := e.symm.toHomotopyEquiv.simplyConnectedSpace
  let i : C(X,A) := ⟨e,e.continuous⟩
  let a := SpivakSpec.inclusion A
  have hi : weakEquivalence i := homeomorph_weakHomotopyEquivalence e
  have hr := retract_weakHomotopyEquivalence g
  have he : TopCat.ofHom g = TopCat.ofHom i ≫ TopCat.ofHom a ≫ TopCat.ofHom (MappingCylinder.retract g) := rfl
  have ha : weakEquivalence a := by
    apply weakInclusion A
    intro j hj
    have h := hg j hj
    rw [he,Functor.map_comp,Functor.map_comp] at h
    apply ((weakHomologyBijective _ hr j).of_comp_iff' _).mp
    apply (Function.Bijective.of_comp_iff _ (weakHomologyBijective i hi j)).mp
    exact h
  exact weakHomotopyEquivalence_comp (a.comp i) (MappingCylinder.retract g)
    (weakHomotopyEquivalence_comp i a hi ha) hr

open RegularNeighborhood SpivakSpec ThickFibre ThickCap LocalSpec DualCells P202.Cellular

theorem sphericalFibres {m n : ℕ} {M : Model m} {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    [CWStructure Y] [ConnectedSpace Y] (hf : Finite (Σ i, Cell Y i))
    (h : TwoConnected (cut M c) (level M c)) (r : ContinuousMap.HomotopyEquiv (cut M c) Y)
    (U : Co (integers (cut M c)) (n+3))
    (hu : cocycle (integers (cut M c)) (boundarySet M c) U)
    (hi : ∀ b : Y, shiftedIso r.toFun (boundarySet M c) U (regular b)) :
    Fibres r.toFun (boundarySet M c) U := by
  refine ⟨pathFibration _,fun b => ?_⟩
  let : SecondCountableTopology Y := countableCW hf
  let sc : SimplyConnectedSpace (BoundaryFibre r.toFun (boundarySet M c) b) :=
    Connectivity.simplyConnected h r b
  let : SimplyConnectedSpace ↥(P202.Cellular.Sphere (n+3)) :=
    (spheresSimplyConnected (n+2) (by omega)).2
  have hd := dominatedBoundary M hc hc' r b
  obtain ⟨g,hg⟩ := positiveComparison hf h r b U hu (hi b)
  obtain ⟨e,_⟩ := sphereOfWeakMap hd g (positiveWhitehead g hg)
  exact ⟨sc,hd,⟨e⟩,(fibreOrientation hf r _ b U hu (hi b)).1⟩

namespace Collapse
open JointGeometry.Spectra.Specs RegularNeighborhood SpivakSpec
variable {N : Type} [TopologicalSpace N] (A : Set N)
abbrev Cone := mappingCone (inclPlus A)
def node : C(N,Cone A) :=
  ⟨fun x => coneInclusion (inclPlus A) (.inl x),
    (coneInclusion (inclPlus A)).hom.continuous.comp continuous_inl⟩
def ray : C(I × A,Cone A) :=
  ⟨fun p => coneCylinder (inclPlus A) (p.1,.inl p.2),
    (coneCylinder (inclPlus A)).continuous.comp
      (continuous_fst.prodMk (continuous_inl.comp continuous_snd))⟩

theorem ray_zero (x : A) : ray A (0,x) = node A x.val :=
  coneCylinder_zero (inclPlus A) (.inl x)

def Push : Prop :=
  ∃ (F : C(I × N,Cone A)) (v : C(I,I)), v 0 = 0 ∧ v 1 = 1 ∧
    (∀ x, F (0,x) = node A x) ∧ ∀ t (a : A), F (t,a.val) = ray A (v t,a)

variable {A} {Q : BasedSpace.{0}} {q : C(N,Q)}
private theorem descend {Y : Type} [TopologicalSpace Y]
    (hq : Topology.IsQuotientMap q) (hb : ∀ x, q x = Q.point ↔ x ∈ A)
    (hi : Set.InjOn q Aᶜ) (f : C(N,Y)) (y : Y) (hf : ∀ x ∈ A, f x = y) :
    ∃ g : C(Q,Y), g Q.point = y ∧ ∀ x, g (q x) = f x := by
  choose s hs using hq.surjective
  have he : (f ∘ s) ∘ q = f := by
    funext x
    change f (s (q x)) = f x
    by_cases h : q x = Q.point
    · exact (hf _ ((hb _).mp ((hs _).trans h))).trans (hf _ ((hb _).mp h)).symm
    exact congrArg f (hi (fun hh => h ((hs _).symm.trans ((hb _).mpr hh)))
      (fun hh => h ((hb _).mpr hh)) (hs _))
  exact ⟨⟨f ∘ s,hq.continuous_iff.mpr (by rw [he]; exact f.continuous)⟩,
    hf _ ((hb _).mp (hs _)),congrFun he⟩

theorem equivalence (hp : Push A)
    (hq : Topology.IsQuotientMap q) (hb : ∀ x, q x = Q.point ↔ x ∈ A)
    (hi : Set.InjOn q Aᶜ) (e : BasedMap (Cone A) Q)
    (hn : ∀ x, e.hom (node A x) = q x)
    (hr : ∀ t a, e.hom (coneCylinder (inclPlus A) (t,a)) = Q.point) :
    ThomFamily.Equivalence e := by
  obtain ⟨F,v,v0,v1,h0,ha⟩ := hp
  obtain ⟨g,hg,hgx⟩ := descend hq hb hi
    (⟨fun x => F (1,x),by fun_prop⟩ : C(N,Cone A)) (Cone A).point (by
      intro x hx
      change F (1,x) = _
      rw [ha 1 ⟨x,hx⟩,v1]
      exact coneCylinder_one _ _)
  let u : BasedMap Q (Cone A) := ⟨g,hg⟩
  refine ⟨u,HomotopicRel.symm ?_,HomotopicRel.symm ?_⟩
  · let b : C(TOP05.Spaces.plus (TopCat.of N),C(I,Cone A)) :=
      ⟨Sum.elim (fun x => (⟨fun t => F (t,x),by fun_prop⟩ : C(I,Cone A)))
        (fun _ => .const _ (Cone A).point),continuous_sumElim.mpr ⟨by
          apply continuous_of_continuous_uncurry
          exact F.continuous.comp continuous_swap,continuous_const⟩⟩
    let d : C(I × TOP05.Spaces.plus (TopCat.of A),C(I,Cone A)) :=
      ContinuousMap.curry (⟨fun p => coneCylinder (inclPlus A) (max (v p.2) p.1.1,p.1.2),
        (coneCylinder _).continuous.comp (((v.continuous.comp continuous_snd).max
          continuous_fst.fst).prodMk continuous_fst.snd)⟩ :
            C((I × TOP05.Spaces.plus (TopCat.of A)) × I,Cone A))
    let H : C(Cone A,C(I,Cone A)) :=
      ⟨Quot.lift (Sum.elim b d) (by
        intro _ _ h
        ext t
        cases h with
        | bottom a =>
          change coneCylinder (inclPlus A) (max (v t) 0,a) = b _ t
          rw [max_eq_left (show 0 ≤ v t from (v t).property.1)]
          cases a with
          | inl a => exact (ha t a).symm
          | inr a => exact coneCylinder_point _ _
        | top a =>
          change coneCylinder (inclPlus A) (max (v t) 1,a) = (Cone A).point
          rw [max_eq_right (show v t ≤ 1 from (v t).property.2),coneCylinder_one]
        | base => exact coneCylinder_point _ _),
        continuous_quot_lift _ (continuous_sumElim.mpr ⟨b.continuous,d.continuous⟩)⟩
    refine ⟨⟨⟨⟨fun p => H p.2 p.1,by fun_prop⟩,?_,?_⟩,?_⟩⟩
    · refine Quot.ind ?_
      rintro ((_ | _) | ⟨s,a⟩)
      · exact h0 _
      · rfl
      · change coneCylinder (inclPlus A) (max (v 0) s,a) = coneCylinder _ (s,a)
        rw [v0,max_eq_right (show 0 ≤ s from s.property.1)]
    · refine Quot.ind ?_
      rintro ((x | _) | ⟨s,a⟩)
      · change F (1,x) = g (e.hom (node A x))
        rw [hn]
        exact (hgx _).symm
      · exact ((congrArg g e.point_eq).trans hg).symm
      · change coneCylinder (inclPlus A) (max (v 1) s,a) = g (e.hom (coneCylinder _ (s,a)))
        rw [v1,max_eq_left (show s ≤ 1 from s.property.2),coneCylinder_one,hr,hg]
    · rintro t x (rfl : x = (Cone A).point)
      rfl
  · let R : C(N,C(I,Q)) := ContinuousMap.curry
      (⟨fun p => e.hom (F (p.2,p.1)),by fun_prop⟩ : C(N × I,Q))
    obtain ⟨D,hD,hDx⟩ := descend hq hb hi R (.const _ Q.point) (by
      intro x hx
      ext t
      change e.hom (F (t,x)) = Q.point
      rw [ha t ⟨x,hx⟩]
      exact hr _ _)
    refine ⟨⟨⟨⟨fun p => D p.2 p.1,by fun_prop⟩,?_,?_⟩,?_⟩⟩
    · intro y
      obtain ⟨x,rfl⟩ := hq.surjective y
      exact (congrArg (fun w : C(I,Q) => w 0) (hDx x)).trans
        ((congrArg e.hom (h0 x)).trans (hn x))
    · intro y
      obtain ⟨x,rfl⟩ := hq.surjective y
      exact (congrArg (fun w : C(I,Q) => w 1) (hDx x)).trans
        (congrArg e.hom (hgx x).symm)
    · rintro t x (rfl : x = Q.point)
      exact congrArg (fun w : C(I,Q) => w t) hD

private theorem paste {Y : Type} [TopologicalSpace Y] (h : C(N,ℝ)) (a : ℝ)
    (f : C(N,Y)) (g : C(↥{x | a ≤ h x},Y))
    (he : ∀ x (hx : a ≤ h x), h x ≤ a → f x = g ⟨x,hx⟩) :
    ∃ F : C(N,Y), (∀ x, h x ≤ a → F x = f x) ∧
      ∀ x (hx : a ≤ h x), F x = g ⟨x,hx⟩ := by
  let F := fun x => if hx : a ≤ h x then g ⟨x,hx⟩ else f x
  have hl : ∀ x, h x ≤ a → F x = f x := by
    intro x hx
    unfold F
    split
    · exact (he _ _ hx).symm
    · rfl
  have hr : ∀ x (hx : a ≤ h x), F x = g ⟨x,hx⟩ := fun x hx => dite_eq_left hx
  refine ⟨⟨F,?_⟩,hl,hr⟩
  have l : ContinuousOn F {x | h x ≤ a} := f.continuous.continuousOn.congr hl
  have r : ContinuousOn F {x | a ≤ h x} := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact g.continuous.congr (fun x => (hr x.val x.property).symm)
  apply continuousOn_univ.mp
  exact (l.union_of_isClosed r (isClosed_le h.continuous continuous_const)
    (isClosed_le continuous_const h.continuous)).mono (fun x _ => le_total (h x) a)

private theorem ramp {a b : ℝ} (hab : a < b) :
    ∃ u : C(ℝ,I), u a = 0 ∧ ∀ x, b ≤ x → u x = 1 := by
  refine ⟨⟨fun x => Set.projIcc 0 1 zero_le_one ((x-a)/(b-a)),
    continuous_projIcc.comp (by fun_prop)⟩,?_,?_⟩
  · exact Set.projIcc_of_le_left zero_le_one (by simp)
  · intro x hx
    exact Set.projIcc_of_right_le zero_le_one ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith))

variable {m : ℕ} (M : Model m) {c : ℝ}
private theorem moveStrip (hc : 0 < c) (hc' : c < 1) :
    ∃ D : C(I × cut M c, cut M c), (∀ x, D (0,x) = x) ∧
      (∀ t x, x ∈ boundarySet M c → D (t,x) = x) ∧
      ∀ x : cut M c, c/2 ≤ M.height x.val → D (1,x) ∈ boundarySet M c := by
  obtain ⟨_,H,h0,h1,hfix⟩ := (RegularNeighborhood.retractions M hc hc').2
  obtain ⟨u,hu,hu'⟩ := ramp (show c/4 < c/2 by linarith)
  let h : C(I × cut M c,ℝ) := ⟨fun z => M.height z.2.val,by fun_prop⟩
  let S := {z | c/4 ≤ h z}
  let j : C(S, ↥(cut M c \ core M)) :=
    ⟨fun z => ⟨z.val.2.val,z.val.2.property,by
      intro hx
      have hl : c/4 ≤ M.height z.val.2.val := z.property
      linarith [hx.2]⟩,by fun_prop⟩
  let i : C(↥(cut M c \ core M),cut M c) :=
    ⟨Set.inclusion Set.sdiff_subset,continuous_inclusion _⟩
  let g : C(S,cut M c) :=
    ⟨fun z => i (H (z.val.1 * u (h z.val),j z)),by fun_prop⟩
  obtain ⟨D,hl,hr⟩ := paste h (c/4) ⟨Prod.snd,continuous_snd⟩ g (by
    intro z hz hz'
    change z.2 = i (H (z.1 * u (h z),j ⟨z,hz⟩))
    rw [le_antisymm hz' hz,hu,mul_zero,h0]
    rfl)
  refine ⟨D,?_,?_,?_⟩
  · intro x
    rcases le_total (h (0,x)) (c/4) with hx|hx
    · exact hl _ hx
    rw [hr _ hx]
    change i (H ((0 : I) * u (h (0,x)),j ⟨(0,x),hx⟩)) = x
    rw [zero_mul,h0]
    rfl
  · intro t x hx
    have e : h (t,x) = c := hx.2
    have l : c/4 ≤ h (t,x) := by linarith
    rw [hr _ l]
    exact congrArg i (hfix _ (j ⟨(t,x),l⟩) hx)
  · intro x hx
    have l : c/4 ≤ h (1,x) := le_trans (by linarith : c/4 ≤ c/2) hx
    rw [hr _ l]
    change (H ((1 : I) * u (h (1,x)),j ⟨(1,x),l⟩)).val ∈ level M c
    rw [hu' (h (1,x)) hx,one_mul]
    exact h1 _

theorem pushBoundary (hc : 0 < c) (hc' : c < 1) : Push (boundarySet M c) := by
  let B := boundarySet M c
  obtain ⟨D,h0,hf,hd⟩ := moveStrip M hc hc'
  obtain ⟨v,hv,hv'⟩ := ramp (show c/2 < c by linarith)
  let h : C(I × cut M c,ℝ) := ⟨fun z => M.height z.2.val,by fun_prop⟩
  let S := {z | c/2 ≤ h z}
  let j : C(S,B) := ⟨fun z => ⟨D (1,z.val.2),hd _ z.property⟩, by fun_prop⟩
  let g : C(S,Cone B) :=
    ⟨fun z => ray B (z.val.1 * v (h z.val),j z),by fun_prop⟩
  let d : C(cut M c,Cone B) := ⟨fun x => node B (D (1,x)),by fun_prop⟩
  obtain ⟨G,hl,hr⟩ := paste h (c/2) ⟨fun z => d z.2,by fun_prop⟩ g (by
    intro z hz hz'
    change d z.2 = ray B (z.1 * v (h z),j ⟨z,hz⟩)
    rw [le_antisymm hz' hz,hv,mul_zero,ray_zero]
    rfl)
  have hG : ∀ t (x : B), G (t,x.val) = ray B (t,x) := by
    intro t x
    have e : h (t,x.val) = c := x.property.2
    have l : c/2 ≤ h (t,x.val) := by linarith
    rw [hr _ l]
    change ray B (t * v (h (t,x.val)),j ⟨(t,x.val),l⟩) = _
    have hj : j ⟨(t,x.val),l⟩ = x := Subtype.ext (hf _ _ x.property)
    rw [hj,e,hv' c le_rfl,mul_one]
  let P : Homotopy (node B) d :=
    ⟨(node B).comp D,fun x => congrArg (node B) (h0 x),fun _ => rfl⟩
  let R : Homotopy d (⟨fun x => G (1,x),by fun_prop⟩ : C(cut M c,Cone B)) :=
    ⟨G,by
      intro x
      rcases le_total (h (0,x)) (c/2) with hx|hx
      · exact hl _ hx
      change G (0,x) = d x
      rw [hr _ hx]
      change ray B ((0 : I) * v (h (0,x)),j ⟨(0,x),hx⟩) = d x
      rw [zero_mul,ray_zero]
      rfl,fun _ => rfl⟩
  let Z := ContinuousMap.Homotopy.refl (ContinuousMap.const Unit (0 : I))
  let T : Homotopy (ContinuousMap.const Unit (0 : I)) (ContinuousMap.const Unit (1 : I)) :=
    ⟨⟨Prod.fst,continuous_fst⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨(P.trans R).toContinuousMap,⟨fun t => (Z.trans T) (t,()),by fun_prop⟩,
    (Z.trans T).map_zero_left _,(Z.trans T).map_one_left _,(P.trans R).map_zero_left,?_⟩
  intro t x
  change (P.trans R) (t,x.val) = ray B ((Z.trans T) (t,()),x)
  have hP : ∀ s, P (s,x.val) = ray B (0,x) := fun s =>
    (congrArg (node B) (hf s _ x.property)).trans (ray_zero B x).symm
  rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
  split
  · exact hP _
  · exact hG _ x

theorem quotientComparison (hc : 0 < c) (hc' : c < 1)
    [Nonempty (level M c)] :
    ∃ (Q : BasedSpace.{0}) (q : C(cut M c,Q)), Topology.IsQuotientMap q ∧
      (∀ x, q x = Q.point ↔ x ∈ boundarySet M c) ∧ Set.InjOn q (boundarySet M c)ᶜ ∧
      ∃ (e : BasedMap (Cone (boundarySet M c)) Q),
        ThomFamily.Equivalence e ∧ (∀ x, e.hom (node (boundarySet M c) x) = q x) ∧
        (∀ t a, e.hom (coneCylinder (inclPlus (boundarySet M c)) (t,a)) = Q.point) ∧
        ∃ a : BasedMap (sourceSphere m) Q,
          (∀ x : cut M c, a.hom (x.val : OnePoint (E m)) = q x) ∧
          (∀ x : E m, x ∉ cut M c → a.hom (x : OnePoint (E m)) = Q.point) := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (level M c))
  obtain ⟨Q,q,hq,hb,hi⟩ := quotientExists (boundarySet M c)
    ⟨⟨b.val,b.property.1,b.property.2.le⟩,b.property⟩
  obtain ⟨e,hn,hr⟩ := coneProjection (boundarySet M c) Q q hb
  exact ⟨Q,q,hq,hb,hi,e,equivalence (pushBoundary M hc hc') hq hb hi e hn hr,hn,hr,
    exteriorMap M c (RegularNeighborhood.orientedDomain M hc hc') Q q hb⟩
end Collapse

namespace ConeVariation
open JointGeometry.Spectra.Specs TOP05 ThomFamily
open Set.Icc
variable {A X : TopCat.{0}} (p : C(A,X))

abbrev tip := space p
def base : C(X,tip p) := ⟨fun x => coneInclusion (plusMap p) (.inl x),
  (coneInclusion _).hom.continuous.comp continuous_inl⟩
def side : C(I × A,tip p) := ⟨fun z => coneCylinder (plusMap p) (z.1,.inl z.2),
  (coneCylinder _).continuous.comp (continuous_fst.prodMk (continuous_inl.comp continuous_snd))⟩

theorem bottom (a : A) : side p (0,a) = base p (p a) :=
  coneCylinder_zero (plusMap p) (.inl a)
theorem top (a : A) : side p (1,a) = (tip p).point := coneCylinder_one (plusMap p) (.inl a)

variable {Z : BasedSpace.{0}}

def extendSide {T : Type} [TopologicalSpace T] (v : C(T × A,Z)) :
    C(T × Spaces.plus A,Z) :=
  ⟨fun z => z.2.elim (fun a => v (z.1,a)) (fun _ => Z.point),
    ((continuous_sumElim.mpr ⟨v.continuous,continuous_const⟩).comp
      Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,a|a⟩ <;> rfl)⟩

def make (b : C(X,Z)) (v : C(I × A,Z))
    (h : ∀ a, v (0,a) = b (p a)) (k : ∀ a, v (1,a) = Z.point) :
    BasedMap (tip p) Z :=
  Cofiber.glue (plusMap p)
    ⟨⟨Sum.elim b (fun _ => Z.point),continuous_sumElim.mpr
      ⟨b.continuous,continuous_const⟩⟩,rfl⟩ (extendSide v)
    (by rintro (a|a); exact h a; rfl) (by rintro (a|a); exact k a; rfl) (fun _ => rfl)

theorem deform (g : BasedMap (tip p) (tip p)) (hg : ∀ x, g (base p x) = base p x)
    (v : C((I × I) × A,tip p)) (h : ∀ t a, v ((t,0),a) = base p (p a))
    (k : ∀ t a, v ((t,1),a) = (tip p).point)
    (l : ∀ s a, v ((0,s),a) = side p (s,a))
    (r : ∀ s a, v ((1,s),a) = g (side p (s,a))) :
    g.hom.HomotopicRel (.id _) {(tip p).point} := by
  let b : C(I × Spaces.plus X,tip p) :=
    ⟨fun z => coneInclusion (plusMap p) z.2,(coneInclusion _).hom.continuous.comp continuous_snd⟩
  let d : C(I × I × Spaces.plus A,tip p) :=
    ⟨fun z => extendSide v ((z.1,z.2.1),z.2.2),by fun_prop⟩
  let H := Cofiber.family (plusMap p) b d
    (by rintro t (a|a); exact h t a; rfl) (by rintro t (a|a); exact k t a; rfl)
    (fun _ _ => rfl)
  apply HomotopicRel.symm
  refine ⟨⟨⟨H,?_,?_⟩,?_⟩⟩
  · apply Cofiber.coneInd
    · rintro (x|x) <;> rfl
    · rintro s (a|a)
      · exact l s a
      · exact (coneCylinder_point _ _).symm
  · apply Cofiber.coneInd
    · rintro (x|x)
      · exact (hg x).symm
      · exact g.point_eq.symm
    · rintro s (a|a)
      · exact r s a
      · exact ((congrArg g.hom (coneCylinder_point _ _)).trans g.point_eq).symm
  · rintro t x (rfl : x = (tip p).point)
    rfl

abbrev J (A : TopCat.{0}) := TopCat.of (I × A)
variable (P : C(J A,X)) (e : I)
def slice : C(A,X) := ⟨fun a => P (e,a),by fun_prop⟩
def into : Square (slice P e) P := ⟨⟨fun a => (e,a),by fun_prop⟩,.id _,fun _ => rfl⟩

private abbrev clip := Set.projIcc (0 : ℝ) 1 zero_le_one
def early : C(I,I) := ⟨fun s => clip (2*s),continuous_projIcc.comp (by fun_prop)⟩
def late : C(I,I) := ⟨fun s => clip (2*s-1),continuous_projIcc.comp (by fun_prop)⟩
private lemma earlyEnd (s : I) (h : 1 ≤ 2*(s : ℝ)) : early s = 1 :=
  Set.projIcc_of_right_le zero_le_one h
private lemma lateStart (s : I) (h : 2*(s : ℝ) ≤ 1) : late s = 0 :=
  Set.projIcc_of_le_left zero_le_one (sub_nonpos.mpr h)
private lemma earlyZero : early 0 = 0 := Set.projIcc_of_le_left zero_le_one (by norm_num)
private lemma lateOne : late 1 = 1 := Set.projIcc_of_right_le zero_le_one (by norm_num)

def backSide : C(I × J A,tip (slice P e)) :=
  ⟨fun z => if 2*(z.1 : ℝ) ≤ 1 then
    base (slice P e) (P (convexComb z.2.1 e (early z.1),z.2.2))
    else side (slice P e) (late z.1,z.2.2),by
      apply Continuous.if_le
      · unfold convexComb
        fun_prop
      · fun_prop
      · fun_prop
      · exact continuous_const
      · intro z hz
        rw [earlyEnd _ hz.ge,lateStart _ hz.le,convexComb_one,bottom]
        rfl⟩

theorem backZero (a : J A) : backSide P e (0,a) = base (slice P e) (P a) := by
  simp [backSide,earlyZero]

def back := make P (base (slice P e)) (backSide P e) (backZero P e) (by
  intro a
  simp [backSide,lateOne,top])

def speed : C(I × I,I) :=
  ⟨fun z => convexComb z.2 (late z.2) z.1,by unfold convexComb; fun_prop⟩

lemma speedZero (t : I) : speed (t,0) = 0 := by
  simp [speed,lateStart 0 (by norm_num)]
lemma speedOne (t : I) : speed (t,1) = 1 := by simp [speed,lateOne]

theorem intoEquiv : ThomFamily.Equivalence (into P e).map := by
  refine ⟨back P e,?_,?_⟩
  · apply deform (slice P e) ((back P e).comp (into P e).map) (fun _ => rfl)
      (⟨fun z => side (slice P e) (speed z.1,z.2),by fun_prop⟩)
    · intro t a
      change side _ (speed (t,0),a) = _
      rw [speedZero,bottom]
    · intro t a
      change side _ (speed (t,1),a) = _
      rw [speedOne,top]
    · intro s a
      simp [speed]
    · intro s a
      change side _ (speed (1,s),a) = backSide P e (s,e,a)
      by_cases hs : 2*(s : ℝ) ≤ 1
      · simp [speed,backSide,hs,lateStart s hs,bottom,slice]
      · simp [speed,backSide,hs]
  · let D : C((I × I) × J A,tip P) :=
      ⟨fun z => side P (speed z.1,convexComb z.2.1 e (min z.1.1 (early z.1.2)),z.2.2),by
        unfold convexComb
        fun_prop⟩
    apply deform P ((into P e).map.comp (back P e)) (fun _ => rfl) D
    · intro t a
      simp [D,speedZero,earlyZero]
      exact bottom P a
    · intro t a
      simp [D,speedOne]
      exact top P _
    · intro s a
      simp [D,speed]
    · intro s a
      change D ((1,s),a) = (into P e).map.hom (backSide P e (s,a))
      have he : min 1 (early s) = early s := min_eq_right (early s).property.2
      by_cases hs : 2*(s : ℝ) ≤ 1
      · simp only [D,speed,ContinuousMap.coe_mk,convexComb_one,he,lateStart s hs,bottom,
          backSide,ite_eq_left hs]
        exact bottom P (convexComb a.1 e (early s),a.2)
      · simp only [D,speed,ContinuousMap.coe_mk,convexComb_one,backSide,ite_eq_right hs,
          earlyEnd s (le_of_not_ge hs),min_self]
        rfl

open Function CofiberSpec
variable {U V W : BasedSpace.{0}}
private lemma pull_congr {f g : BasedMap U V}
    (h : f.hom.HomotopicRel g.hom {U.point}) :
    CofiberSpec.pull f Z = CofiberSpec.pull g Z := by
  funext a
  induction a using Quotient.inductionOn with
  | _ a => exact Quotient.sound (h.comp_continuousMap a.hom)

private lemma pull_bijective (f : BasedMap U V) (h : ThomFamily.Equivalence f) :
    Bijective (CofiberSpec.pull f Z) := by
  obtain ⟨g,hg,hf⟩ := h
  have l : LeftInverse (CofiberSpec.pull g Z) (CofiberSpec.pull f Z) := by
    intro a
    induction a using Quotient.inductionOn with
    | _ a => exact Quotient.sound (hf.comp_continuousMap a.hom)
  have r : RightInverse (CofiberSpec.pull g Z) (CofiberSpec.pull f Z) := by
    intro a
    induction a using Quotient.inductionOn with
    | _ a => exact Quotient.sound (hg.comp_continuousMap a.hom)
  exact ⟨l.injective,r.surjective⟩

private lemma of_pull (f : BasedMap U V) (h : ∀ Z, Bijective (CofiberSpec.pull f Z)) :
    ThomFamily.Equivalence f := by
  obtain ⟨g,hg⟩ := (h U).surjective (cls (.id U))
  induction g using Quotient.inductionOn with
  | _ g =>
    have l : (g.hom.comp f.hom).HomotopicRel (.id _) {U.point} :=
      Cofiber.hom (a := g.comp f) (b := .id _) hg
    refine ⟨g,l,Cofiber.hom (a := f.comp g) (b := .id _) ((h V).injective ?_)⟩
    exact Quotient.sound (l.comp_continuousMap f.hom)

variable {B D Y W' : TopCat.{0}} {p} {q : C(B,Y)} {r : C(D,W')}
def pre (s : Square p q) (Z : BasedSpace.{0}) := CofiberSpec.pull s.map Z
lemma pre_comp (s : Square p q) (t : Square q r) :
    pre (t.comp s) Z = pre s Z ∘ pre t Z := by
  unfold pre
  rw [ThomFamilies.functorial.2]
  funext a
  induction a using Quotient.inductionOn with
  | _ => rfl

private theorem square_ext (s t : Square p q) (h : s.total = t.total) (k : s.base = t.base) :
    s = t := by
  cases s
  cases t
  cases h
  cases k
  rfl

private lemma idGood : Bijective (pre (identity p) Z) := by
  have h : pre (identity p) Z = id := by
    unfold pre
    rw [ThomFamilies.functorial.1]
    funext a
    induction a using Quotient.inductionOn with
    | _ => rfl
  rw [h]
  exact bijective_id

private lemma sliceGood (P : C(J A,X)) (s : Square p P)
    (e : I) (ht : s.total = (⟨fun a => (e,a),by fun_prop⟩ : C(A,J A)))
    (hb : s.base = .id _) : Bijective (pre s Z) := by
  have hp : p = slice P e := by
    ext a
    have h := s.comm a
    rw [ht,hb] at h
    exact h.symm
  subst p
  obtain ⟨t,b,h⟩ := s
  dsimp only at ht hb
  subst t b
  exact pull_bijective _ (intoEquiv P e)

private lemma totalGood {q : C(A,X)} (s : Square p q)
    (ht : s.total.Homotopic (.id _)) (hb : s.base = .id _) :
    Bijective (pre s Z) := by
  obtain ⟨H⟩ := ht
  let P : C(J A,X) := q.comp H.toContinuousMap
  let j : Square p P := ⟨⟨fun a => (0,a),by fun_prop⟩,.id _,by
    intro a
    exact (congrArg q (H.map_zero_left a)).trans ((s.comm a).trans (by rw [hb]))⟩
  let k : Square q P := ⟨⟨fun a => (1,a),by fun_prop⟩,.id _,
    fun a => congrArg q (H.map_one_left a)⟩
  let t : Square P q := ⟨H.toContinuousMap,.id _,fun _ => rfl⟩
  have h : t.comp k = identity q := by
    have e : (t.comp k).total = (identity q).total := ContinuousMap.ext H.map_one_left
    exact square_ext _ _ e rfl
  have ht' : Bijective (pre t Z) := by
    apply (Bijective.of_comp_iff' (sliceGood P k 1 rfl rfl) _).mp
    rw [← pre_comp,h]
    exact idGood
  have hj : t.comp j = s := by
    have e : (t.comp j).total = s.total := ContinuousMap.ext H.map_zero_left
    have f : (t.comp j).base = s.base := hb.symm
    exact square_ext _ _ e f
  rw [← hj,pre_comp]
  exact (sliceGood P j 0 rfl rfl).comp ht'

private lemma baseGood {q : C(A,X)} (s : Square p q)
    (ht : s.total = .id _) (hb : s.base.Homotopic (.id _)) :
    Bijective (pre s Z) := by
  obtain ⟨H⟩ := hb
  let P : C(J A,X) := ⟨fun z => H (z.1,p z.2),by fun_prop⟩
  let j : Square q P := ⟨⟨fun a => (0,a),by fun_prop⟩,.id _,by
    intro a
    have h := s.comm a
    rw [ht] at h
    exact (H.map_zero_left (p a)).trans h.symm⟩
  let k : Square p P := ⟨⟨fun a => (1,a),by fun_prop⟩,.id _,
    fun a => H.map_one_left (p a)⟩
  let L : (j.comp s).total.Homotopy k.total :=
    ⟨⟨fun z => (z.1,z.2),by fun_prop⟩,by
      intro a
      change ((0 : I),a) = ((0 : I),s.total a)
      rw [ht]
      rfl,fun _ => rfl⟩
  have h := ThomFamilies.homotopy (j.comp s) k L H (fun _ _ => rfl)
  have w : pre (j.comp s) Z = pre k Z := pull_congr h
  apply (Bijective.of_comp_iff _ (sliceGood P j 0 rfl rfl (Z := Z))).mp
  rw [← pre_comp,w]
  exact sliceGood P k 1 rfl rfl

private lemma firstOfThree (s : Square p q) (t : Square q r)
    {E R : TopCat.{0}} {w : C(E,R)} (u : Square r w)
    (h : Bijective (pre (t.comp s) Z)) (k : Bijective (pre (u.comp t) Z)) :
    Bijective (pre s Z) := by
  rw [pre_comp] at h k
  exact (Bijective.of_comp_iff _ (show Bijective (pre t Z) from
    ⟨h.1.of_comp,k.2.of_comp⟩)).mp h

private lemma totalChange {q : C(B,X)} (s : Square p q) (hb : s.base = .id _)
    (i : C(B,A)) (l : (i.comp s.total).Homotopic (.id _))
    (r : (s.total.comp i).Homotopic (.id _)) : Bijective (pre s Z) := by
  let t : Square (p.comp i) p := ⟨i,.id _,fun _ => rfl⟩
  let u : Square ((p.comp i).comp s.total) (p.comp i) := ⟨s.total,.id _,fun _ => rfl⟩
  have h : Bijective (pre t Z) :=
    (Bijective.of_comp_iff' (firstOfThree u t s (totalGood _ l rfl)
      (totalGood _ r (show (s.comp t).base = .id _ by
        change s.base.comp _ = _
        rw [hb]
        rfl)) (Z := Z)) _).mp (by
          rw [← pre_comp]
          exact totalGood _ l rfl)
  apply (Bijective.of_comp_iff' h _).mp
  rw [← pre_comp]
  apply totalGood _ r
  change s.base.comp _ = _
  rw [hb]
  rfl

private lemma baseChange {q : C(A,Y)} (s : Square p q) (ht : s.total = .id _)
    (i : C(Y,X)) (l : (i.comp s.base).Homotopic (.id _))
    (r : (s.base.comp i).Homotopic (.id _)) : Bijective (pre s Z) := by
  let t : Square q (i.comp q) := ⟨.id _,i,fun _ => rfl⟩
  let u : Square (i.comp q) (s.base.comp (i.comp q)) := ⟨.id _,s.base,fun _ => rfl⟩
  apply firstOfThree s t u
  · apply baseGood _ _ l
    change (ContinuousMap.id _).comp s.total = _
    rw [ht]
    rfl
  · exact baseGood _ rfl r

theorem squareEquivalence (s : Square p q)
    (i : C(B,A)) (l : (i.comp s.total).Homotopic (.id _))
    (h : (s.total.comp i).Homotopic (.id _))
    (j : C(Y,X)) (m : (j.comp s.base).Homotopic (.id _))
    (k : (s.base.comp j).Homotopic (.id _)) : ThomFamily.Equivalence s.map := by
  let t : Square p (q.comp s.total) := ⟨.id _,s.base,s.comm⟩
  let u : Square (q.comp s.total) q := ⟨s.total,.id _,fun _ => rfl⟩
  have e : s = u.comp t := square_ext _ _ rfl rfl
  apply of_pull
  intro Z
  change Bijective (pre s Z)
  rw [e,pre_comp]
  exact (baseChange t rfl j m k).comp (totalChange u rfl i l h)
end ConeVariation
open JointGeometry.Spectra.Specs

theorem constantEquivalence {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
    (r : HomotopyEquiv N X) (A : Set N) :
    ThomFamily.Equivalence (constantSquare r.toFun A).map := by
  let f := ThickFibre.restrict r.toFun A
  let i : C(Paths f,A) := ⟨fun z => z.val.1,continuous_subtype_val.fst⟩
  refine ConeVariation.squareEquivalence _ i (Homotopic.refl _) ?_
    r.invFun r.left_inv r.right_inv
  let g : C(I × Paths f,C(I,X)) :=
    ContinuousMap.curry (⟨fun z => z.1.2.val.2 (z.1.1 * z.2),by
      exact continuous_fst.snd.subtype_val.snd.eval (continuous_fst.fst.mul continuous_snd)⟩ :
        C((I × Paths f) × I,X))
  have h : ∀ z : I × Paths f, g z 0 = f (i z.2) := by
    intro z
    change z.2.val.2 (z.1 * 0) = _
    rw [mul_zero]
    exact z.2.property
  refine ⟨⟨⟨fun z => ⟨(i z.2,g z),h z⟩,by fun_prop⟩,?_,?_⟩⟩
  · intro z
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext (fun t => ?_))
    change z.val.2 ((0 : I) * t) = f z.val.1
    rw [zero_mul]
    exact z.property
  · intro z
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext (fun t => ?_))
    change z.val.2 ((1 : I) * t) = z.val.2 t
    rw [one_mul]

/-- The homological part of the exterior comparison, before passage to the Thom space. -/
def ExteriorDegree {m : ℕ} (M : Model m) (c : ℝ) (z : ZChain (cut M c) m) : Prop :=
  ∀ (Q : BasedSpace.{0}) (q : C(cut M c,Q)),
    Topology.IsQuotientMap q → (∀ x, q x = Q.point ↔ x ∈ boundarySet M c) →
    Set.InjOn q (boundarySet M c)ᶜ → ∀ a : BasedMap (sourceSphere m) Q,
    (∀ x : cut M c, a.hom (x.val : OnePoint (E m)) = q x) →
    (∀ x : E m, x ∉ cut M c → a.hom (x : OnePoint (E m)) = Q.point) →
    ∃ w : ZChain (OnePoint (E m)) m,
      fundamental ∅ w ∧ relZero {Q.point} (imageChain a.hom w - imageChain q z)

theorem exteriorOfDegree {m : ℕ} (M : Model m) {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    [Nonempty (level M c)] {X : Type} [TopologicalSpace X]
    (r : HomotopyEquiv (cut M c) X) (z : ZChain (cut M c) m)
    (h : ExteriorDegree M c z) : Exterior M c r.toFun z := by
  obtain ⟨Q,q,hq,hb,hi,e,⟨u,hu,he⟩,hn,hr,a,ha,ha'⟩ :=
    Collapse.quotientComparison M hc hc'
  obtain ⟨w,hw,hz⟩ := h Q q hq hb hi a ha ha'
  exact ⟨Q,q,hq,hb,hi,constantSquare r.toFun _,e,u,rfl,fun _ => rfl,
    constantEquivalence r _,hn,hr,hu,he,a,w,ha,ha',hw,hz,_,rfl⟩

namespace Excision
open FlagComparison ThickFibre.ConePair
open P202.SmallChainHomology P202Specs.SmallChainHomology P202.SingularSubdivision
open P202Specs.SingularSubdivision
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {n : ℕ}
  {i : C(T,S)} {B : Set S} {A : Set T}

lemma support_push (f : C(T,S)) (hf : Set.MapsTo f A B)
    {z : ZChain T n} (hz : supported A z) : supported B (pushZ f n z) := by
  intro s hs
  change s ∈ (Finsupp.mapDomain (mapped f) z).support at hs
  classical
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
  exact fun u => hf (hz t ht u)

lemma cycle_push (f : C(T,S)) (hf : Set.MapsTo f A B)
    {z : ZChain T n} (hz : relCycle A z) : relCycle B (pushZ f n z) := by
  cases n with
  | zero => trivial
  | succ n =>
    change supported B (integralD S n _)
    rw [push_boundary]
    exact support_push f hf hz

lemma zero_push (f : C(T,S)) (hf : Set.MapsTo f A B)
    {z : ZChain T n} (hz : relZero A z) : relZero B (pushZ f n z) := by
  obtain ⟨w,hw⟩ := hz
  refine ⟨pushZ f _ w,?_⟩
  change supported B (_ - integralD S n _)
  rw [push_boundary,← map_sub]
  exact support_push f hf hw

lemma support_reflect (hi : Topology.IsEmbedding i)
    {z : ZChain T n} (hz : supported B (pushZ i n z)) : supported (i ⁻¹' B) z := by
  intro s hs
  have hh : mapped i s ∈ (pushZ i n z).support := by
    change mapped i s ∈ (Finsupp.mapDomain (mapped i) z).support
    classical
    rw [Finsupp.mapDomain_support_of_injective (ThickFibre.ConePair.injective hi n)]
    exact Finset.mem_image.mpr ⟨s,hs,rfl⟩
  exact fun t => hz _ hh t

/-- Subdivide until every simplex can be lifted or discarded modulo B. -/
lemma splitChain (hi : Topology.IsEmbedding i)
    (hc : ∀ x, x ∈ interior (Set.range i) ∨ x ∈ interior B) (w : ZChain S n) :
    ∃ (m : ℕ) (z : ZChain T n), supported B (subdiv S n m w - pushZ i n z) := by
  classical
  let U : OpenCover (TopCat.of S) Bool :=
    ⟨fun b => if b then interior (Set.range i) else interior B,
      by rintro (_|_) <;> exact isOpen_interior,by
        intro x
        rcases hc x with h|h
        · exact ⟨true,h⟩
        · exact ⟨false,h⟩⟩
  obtain ⟨m,hm⟩ := eventualSmall_of_generators ℤ (TopCat.of S) U n
    (P202.Topology.smallChainEventualSubdivision ℤ (TopCat.of S) Bool U.sets U.isOpen U.covers n) w
  let y := subdiv S n m w
  let a := y.filter (inside (Set.range i))
  have ha : supported (Set.range i) a := by
    apply (sup_iff _).mpr
    intro s hs
    exact Finsupp.filter_apply_neg _ _ hs
  obtain ⟨z,hz⟩ := (support_iff hi a).mp ha
  refine ⟨m,z,?_⟩
  rw [hz]
  apply (sup_iff _).mpr
  intro s hs
  change (y - a) s = 0
  rw [Finsupp.sub_apply,sub_eq_zero]
  by_cases h : s ∈ y.support
  · obtain ⟨b,hb⟩ := hm s h
    cases b
    · exact (hs (fun t => interior_subset (hb (Set.mem_range_self t)))).elim
    · exact (Finsupp.filter_apply_pos _ _ (show inside (Set.range i) s from
        fun t => interior_subset (hb (Set.mem_range_self t)))).symm
  · simp [a,Finsupp.filter_apply,Finsupp.notMem_support_iff.mp h]

lemma lift_cycle (hi : Topology.IsEmbedding i)
    (hc : ∀ x, x ∈ interior (Set.range i) ∨ x ∈ interior B)
    (w : ZChain S n) (hw : relCycle B w) :
    ∃ z : ZChain T n, relCycle (i ⁻¹' B) z ∧ relZero B (w - pushZ i n z) := by
  obtain ⟨m,z,hz⟩ := splitChain hi hc w
  obtain ⟨hy,he⟩ := subdivide_rel m hw
  refine ⟨z,?_,?_⟩
  · cases n with
    | zero => trivial
    | succ n =>
      apply support_reflect hi
      change supported B (pushZ i n (integralD T n z))
      rw [← push_boundary]
      have hd := FlagCap.integralD_supported hz
      rw [map_sub] at hd
      have h := sup_sub hy hd
      change supported B (integralD S n (subdiv S (n+1) m w) -
        (integralD S n (subdiv S (n+1) m w) - _)) at h
      rwa [sub_sub_cancel] at h
  · have h := relZero_sub (relZero_of_sup hz) he
    change relZero B (_ - (subdiv S n m w - w)) at h
    rwa [sub_sub_sub_cancel_left] at h

lemma reflect_zero (hi : Topology.IsEmbedding i)
    (hc : ∀ x, x ∈ interior (Set.range i) ∨ x ∈ interior B)
    {z : ZChain T n} (hz : relCycle (i ⁻¹' B) z)
    (hw : relZero B (pushZ i n z)) : relZero (i ⁻¹' B) z := by
  obtain ⟨w,hw⟩ := hw
  obtain ⟨m,y,hy⟩ := splitChain hi hc w
  change supported B (pushZ i n z - integralD S n w) at hw
  have h := (iter_supported m hw).1
  change supported B (subdiv S n m (pushZ i n z - integralD S n w)) at h
  rw [map_sub,pushZ_subdiv] at h
  have e : subdiv S n m (integralD S n w) = integralD S n (subdiv S (n+1) m w) :=
    (iterateSubdivision_boundary ℤ (TopCat.of S) n m w).symm
  rw [e] at h
  have hd := FlagCap.integralD_supported hy
  rw [map_sub,push_boundary] at hd
  have hh := sup_add h hd
  rw [sub_add_sub_cancel,← map_sub] at hh
  have hr : relZero (i ⁻¹' B) (subdiv T n m z) := ⟨y,support_reflect hi hh⟩
  have ht := relZero_sub hr (subdivide_rel m hz).2
  change relZero _ (subdiv T n m z - (subdiv T n m z - z)) at ht
  rwa [sub_sub_cancel] at ht

lemma reverse_zero {x y : ZChain S n} (h : relZero B (x-y)) : relZero B (y-x) := by
  have he := relZero_sub (relZero_of_sup (sup_zero (A := B) (n := n))) h
  simpa using he

lemma local_basis [T1Space S] (hi : Topology.IsEmbedding i)
    {w : ZChain S n} (hw : fundamental ∅ w)
    {z : ZChain T n} (hz : relCycle A z)
    (hl : ∀ x ∉ A, i x ∈ interior (Set.range i) ∧
      relZero {i x}ᶜ (w - pushZ i n z)) : fundamental A z := by
  refine ⟨hz,?_⟩
  intro x hx y hy
  obtain ⟨hint,h⟩ := hl x hx
  have e : i ⁻¹' ({i x}ᶜ : Set S) = {x}ᶜ := by
    ext t
    exact not_congr hi.injective.eq_iff
  have hc : ∀ a, a ∈ interior (Set.range i) ∨ a ∈ interior ({i x}ᶜ : Set S) := by
    intro a
    rw [isClosed_singleton.isOpen_compl.interior_eq]
    by_cases ha : a = i x
    · exact .inl (ha.symm ▸ hint)
    exact .inr ha
  have hmap : Set.MapsTo i {x}ᶜ {i x}ᶜ :=
    Set.mapsTo_iff_subset_preimage.mpr e.ge
  obtain ⟨m,hm,hu⟩ := hw.2 (i x) (by simp) _ (cycle_push i hmap hy)
  refine ⟨m,?_,?_⟩
  · have hh := FlagCap.relZero_decompose (Set.Subset.refl _) (reverse_zero h) m hm
    rw [← map_zsmul,← map_sub] at hh
    have hzx := FlagCap.relCycle_le (show A ⊆ {x}ᶜ from fun a ha eq =>
      hx ((show a = x from eq) ▸ ha)) hz
    have hc' := FlagCap.relCycle_sub_mul hy hzx m
    rw [← e] at hc' ⊢
    exact reflect_zero hi hc hc' hh
  · intro k hk
    apply hu
    have hh := zero_push i hmap hk
    rw [map_sub,map_zsmul] at hh
    exact FlagCap.relZero_decompose (Set.Subset.refl _) h k hh

lemma zero_join {x y z : ZChain S n} (h : relZero B (x-y)) (k : relZero B (y-z)) :
    relZero B (x-z) := by
  have e := relZero_sub h (reverse_zero k)
  rwa [sub_sub_sub_cancel_right] at e

variable {R : Type} [TopologicalSpace R]
lemma retract_local [T1Space T] (j : C(R,T)) (hj : Topology.IsEmbedding j)
    (r : C(T,R)) (hr : r.comp j = .id _) (x : R)
    (hx : j x ∈ interior (Set.range j))
    (hm : Set.MapsTo r {j x}ᶜ {x}ᶜ)
    {y : ZChain T n} (hy : relCycle {j x}ᶜ y) :
    relZero {j x}ᶜ (y - pushZ j n (pushZ r n y)) := by
  have hc : ∀ a, a ∈ interior (Set.range j) ∨ a ∈ interior ({j x}ᶜ : Set T) := by
    intro a
    rw [isClosed_singleton.isOpen_compl.interior_eq]
    by_cases ha : a = j x
    · exact .inl (ha.symm ▸ hx)
    exact .inr ha
  obtain ⟨z,_,hz⟩ := lift_cycle hj hc y hy
  have e := zero_push r hm hz
  have he : pushZ (ContinuousMap.id R) n z = z := by
    change (Finsupp.mapDomain (mapped (ContinuousMap.id R)) z) = z
    have hid : mapped (ContinuousMap.id R) (n := n) = id := by
      funext s
      exact (P202Specs.SingularChains.simplexEquiv _ _).injective (by ext; rfl)
    rw [hid,Finsupp.mapDomain_id]
  rw [map_sub,comp_push,hr,he] at e
  have d := zero_push j (show Set.MapsTo j {x}ᶜ {j x}ᶜ from
    fun t ht h => ht (hj.injective h)) (reverse_zero e)
  rw [map_sub] at d
  exact zero_join hz d

lemma fundamental_transfer [T1Space T] [T1Space S]
    (hi : Topology.IsEmbedding i) (j : C(R,T)) (hj : Topology.IsEmbedding j)
    (r : C(T,R)) (hr : r.comp j = .id _) {D : Set R}
    (hd : Set.MapsTo r (i ⁻¹' B) D)
    (hl : ∀ x ∉ D, i (j x) ∉ B ∧ j x ∈ interior (Set.range j) ∧
      i (j x) ∈ interior (Set.range (i.comp j)) ∧ Set.MapsTo r {j x}ᶜ {x}ᶜ)
    {w : ZChain S n} (hw : fundamental ∅ w)
    {y : ZChain T n} (hy : relCycle (i ⁻¹' B) y)
    (he : relZero B (w - pushZ i n y)) : fundamental D (pushZ r n y) := by
  apply local_basis (i := i.comp j) (hi.comp hj) hw (cycle_push r hd hy)
  intro x hx
  obtain ⟨hb,hj',hi',hm⟩ := hl x hx
  refine ⟨hi',?_⟩
  have hs : B ⊆ {i (j x)}ᶜ := fun a ha h => hb ((show a = i (j x) from h) ▸ ha)
  have hs' : i ⁻¹' B ⊆ {j x}ᶜ := fun a ha h => hb ((show a = j x from h) ▸
    (show i a ∈ B from ha))
  have hz := retract_local j hj r hr x hj' hm (FlagCap.relCycle_le hs' hy)
  have h := zero_push i (show Set.MapsTo i {j x}ᶜ {i (j x)}ᶜ from
    fun _ ht h => ht (hi.injective h)) hz
  rw [map_sub,comp_push] at h
  exact zero_join (relZero_mono hs he) h

variable {m : ℕ} (M : Model m) {c : ℝ}

lemma collar (hc : 0 < c) (hc' : c < 1) :
    ∃ U : Set (E m), IsOpen U ∧ cut M c ⊆ U ∧
      ∃ r : C(U,cut M c), (∀ x : U, x.val ∈ cut M c → (r x).val = x.val) ∧
        ∀ x : U, x.val ∉ interior (cut M c) → r x ∈ boundarySet M c := by
  classical
  obtain ⟨V⟩ := levelNeighborhood M hc hc'
  have H := orientedDomain M hc hc'
  let D := cut M c
  let U := interior D ∪ V.domain
  have hv (x : U) (h : x.val ∉ interior D) : x.val ∈ V.domain := x.property.resolve_left h
  have hs : D ⊆ U := by
    intro x hx
    by_cases hi : x ∈ interior D
    · exact .inl hi
    apply Or.inr
    apply V.inc
    rw [← H.2.2.1]
    exact ⟨subset_closure hx,hi⟩
  let f (x : U) : E m :=
    if h : x.val ∈ interior D then x.val else (V.proj ⟨x.val,hv x h⟩).val
  have hf (x : U) (hx : x.val ∈ D) : f x = x.val := by
    unfold f
    split
    · rfl
    · rename_i h
      have hb : x.val ∈ level M c := H.2.2.1 ▸ (show x.val ∈ frontier D from
        ⟨subset_closure hx,h⟩)
      exact congrArg Subtype.val (V.fixes ⟨x.val,hb⟩)
  have hg (x : U) (hx : x.val ∉ interior D) : f x ∈ level M c := by
    rw [show f x = _ from dite_eq_right hx]
    exact (V.proj ⟨x.val,hv x hx⟩).property
  have hmem (x : U) : f x ∈ D := by
    by_cases h : x.val ∈ D
    · rwa [hf _ h]
    have l := hg x (fun e => h (interior_subset e))
    exact ⟨l.1,l.2.le⟩
  have hcont : Continuous f := by
    let L := {x : U | x.val ∈ D}
    let K := {x : U | x.val ∉ interior D}
    have hl : ContinuousOn f L := continuous_subtype_val.continuousOn.congr hf
    have hk : ContinuousOn f K := by
      let u : C(K,V.domain) := ⟨fun z => ⟨z.val.val,hv _ z.property⟩,by fun_prop⟩
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact (V.proj.continuous.comp u.continuous).subtype_val.congr
        (fun z => by change _ = f z.val; unfold f; rw [dite_eq_right z.property]; rfl)
    apply continuousOn_univ.mp
    exact (hl.union_of_isClosed hk (H.1.isClosed.preimage continuous_subtype_val)
      (isOpen_interior.isClosed_compl.preimage continuous_subtype_val)).mono
      (fun x _ => or_iff_not_imp_left.mpr fun h he => h (show x.val ∈ D from interior_subset he))
  exact ⟨U,isOpen_interior.union V.op,hs,⟨fun x => ⟨f x,hmem x⟩,hcont.subtype_mk _⟩,hf,hg⟩

theorem degree_of_sphere (hc : 0 < c) (hc' : c < 1)
    (w : ZChain (OnePoint (E m)) m) (hw : fundamental ∅ w) :
    ∃ z : ZChain (cut M c) m, fundamental (boundarySet M c) z ∧ ExteriorDegree M c z := by
  obtain ⟨U,hu,hd,r,hr,hb⟩ := collar M hc hc'
  have H := orientedDomain M hc hc'
  let D := cut M c
  let e : E m → OnePoint (E m) := OnePoint.some
  have he : Topology.IsOpenEmbedding e := OnePoint.isOpenEmbedding_coe
  let i : C(U,OnePoint (E m)) := ⟨fun t => e t.val,he.continuous.comp continuous_subtype_val⟩
  have hi : Topology.IsOpenEmbedding i := he.comp (hu.isOpenEmbedding_subtypeVal)
  let j : C(D,U) := ⟨Set.inclusion hd,continuous_inclusion hd⟩
  have hj : Topology.IsEmbedding j :=
    Topology.IsEmbedding.of_comp j.continuous continuous_subtype_val
      Topology.IsEmbedding.subtypeVal
  have hfix : r.comp j = .id _ := ContinuousMap.ext fun x => Subtype.ext (hr _ x.property)
  let B := (e '' interior D)ᶜ
  have hcover : ∀ a, a ∈ interior (Set.range i) ∨ a ∈ interior B := by
    intro a
    rw [hi.isOpen_range.interior_eq]
    by_cases h : a ∈ e '' D
    · obtain ⟨x,hx,rfl⟩ := h
      exact .inl ⟨⟨x,hd hx⟩,rfl⟩
    · exact .inr (interior_maximal (Set.compl_subset_compl.mpr
        (Set.image_mono interior_subset)) (H.1.image he.continuous).isClosed.isOpen_compl h)
  have hm : Set.MapsTo r (i ⁻¹' B) (boundarySet M c) :=
    fun t h => hb _ (fun ht => h ⟨t.val,ht,rfl⟩)
  have hw' := FlagCap.relCycle_le (Set.empty_subset B) hw.1
  obtain ⟨y,hy,hy'⟩ := lift_cycle hi.isEmbedding hcover w hw'
  refine ⟨pushZ r m y,fundamental_transfer hi.isEmbedding j hj r hfix hm ?_ hw hy hy',?_⟩
  · intro x hx
    have hx' : x.val ∈ interior D := by
      by_contra h
      apply hx
      change x.val ∈ level M c
      rw [← H.2.2.1]
      exact ⟨subset_closure x.property,h⟩
    refine ⟨fun h => h ⟨x.val,hx',rfl⟩,?_,?_,?_⟩
    · apply interior_maximal (t := (Subtype.val : U → E m) ⁻¹' interior D)
        _ (isOpen_interior.preimage continuous_subtype_val) hx'
      exact fun t ht => ⟨⟨t.val,interior_subset ht⟩,rfl⟩
    · apply interior_maximal (t := e '' interior D) _ (he.isOpenMap _ isOpen_interior)
        (show i (j x) ∈ e '' interior D from ⟨x.val,hx',rfl⟩)
      rintro _ ⟨t,ht,rfl⟩
      exact ⟨⟨t,interior_subset ht⟩,rfl⟩
    · intro t ht h
      change r t = x at h
      have hti : t.val ∈ interior D := by
        by_contra h'
        exact hx (h ▸ hb t h')
      exact ht (Subtype.ext ((hr _ (interior_subset hti)).symm.trans (congrArg Subtype.val h)))
  · intro Q q _ hq _ a ha ha'
    have haB : Set.MapsTo a.hom B {Q.point} := by
      intro t ht
      change a.hom t = Q.point
      cases t using OnePoint.rec with
      | infty => exact a.point_eq
      | coe t =>
        by_cases h : t ∈ D
        · rw [ha ⟨t,h⟩]
          apply (hq _).mpr
          change t ∈ level M c
          rw [← H.2.2.1]
          exact ⟨subset_closure h,fun h' => ht ⟨t,h',rfl⟩⟩
        exact ha' _ h
    have hcomp : a.hom.comp i = q.comp r := by
      ext t
      by_cases h : t.val ∈ D
      · have hrt : r t = ⟨t.val,h⟩ := Subtype.ext (hr t h)
        exact (ha ⟨t.val,h⟩).trans (congrArg q hrt.symm)
      exact (ha' t.val h).trans ((hq _).mpr (hb t (fun he => h (interior_subset he)))).symm
    have hz := zero_push a.hom haB hy'
    have hpush : pushZ a.hom m (pushZ i m y) = pushZ q m (pushZ r m y) :=
      (comp_push i a.hom y).trans
        ((congrArg (fun g : C(U,Q) => pushZ g m y) hcomp).trans (comp_push r q y).symm)
    rw [map_sub] at hz
    refine ⟨w,hw,?_⟩
    exact (congrArg (fun u : ZChain Q m => relZero {Q.point} (pushZ a.hom m w - u))
      hpush).mp hz

lemma absoluteBasis (d : (HDiskClass.Spec.H (n+1)).obj (TopCat.of S) ≃+ ℤ) :
    ∃ w : ZChain S (n+1), relCycle ∅ w ∧
      ∀ y : ZChain S (n+1), relCycle ∅ y → ∃! m : ℤ, relZero ∅ (y - m • w) := by
  obtain ⟨G,π,hπ⟩ := presentation (∅ : Set S) (n+1)
  obtain ⟨e⟩ := ordinaryOfPresentation (Y := S) (n := n) (π := π) hπ
  let l := e.symm.trans d
  let C := cycles (∅ : Set S) (n+1)
  have hp : Presents (· ∈ C) (relZero ∅) π := by
    simpa only [C,Presents,ConePair.mem] using hπ
  let L : C →+ ℤ := {
    toFun := fun x => l (π x.val)
    map_zero' := by change l (π 0) = 0; rw [hp.zero,map_zero]
    map_add' := by
      intro a b
      change l (π (a.val+b.val)) = _
      rw [hp.1 _ _ a.property b.property,map_add] }
  obtain ⟨w,hw,he⟩ := hp.2.2 (l.symm 1)
  have h1 : L ⟨w,hw⟩ = 1 := (congrArg l he).trans (l.apply_symm_apply _)
  refine ⟨w,ConePair.mem.mp hw,?_⟩
  intro y hy
  have hy' : y ∈ C := ConePair.mem.mpr hy
  have h (m : ℤ) : relZero ∅ (y - m • w) ↔ L ⟨y,hy'⟩ = m := by
    rw [← hp.eq hy' (C.zsmul_mem hw m),← l.injective.eq_iff]
    change L ⟨y,hy'⟩ = L (m • (⟨w,hw⟩ : C)) ↔ _
    rw [map_zsmul,h1,zsmul_eq_mul,mul_one,Int.cast_id]
  exact ⟨_,(h _).mpr rfl,fun k hk => ((h k).mp hk).symm⟩

lemma localOfAbsolute [ContractibleSpace T] (hi : Topology.IsEmbedding i)
    {w : ZChain S (n+2)} (hw : relCycle ∅ w)
    (ha : ∀ y : ZChain S (n+2), relCycle ∅ y → ∃! m : ℤ, relZero ∅ (y - m • w))
    (z : ZChain S (n+2)) (hz : relCycle (Set.range i) z) :
    ∃! m : ℤ, relZero (Set.range i) (z - m • w) := by
  obtain ⟨u,hu⟩ := (support_iff hi _).mp hz
  change pushZ i (n+1) u = integralD S _ z at hu
  have h := red_boundary z
  rw [← hu,red_push hi] at h
  obtain ⟨v,hv⟩ := fill_contractible h
  let y := z - pushZ i (n+2) v
  have hy : relCycle ∅ y := by
    change supported ∅ (integralD S _ _)
    unfold y
    rw [map_sub,push_boundary,hv,hu,sub_self]
    exact sup_zero
  have hv' : relZero (Set.range i) (z-y) := by
    unfold y
    rw [sub_sub_cancel]
    exact relZero_of_sup ((support_iff hi _).mpr ⟨v,rfl⟩)
  obtain ⟨m,hm,he⟩ := ha y hy
  refine ⟨m,zero_join hv' (relZero_mono (Set.empty_subset _) hm),?_⟩
  intro k hk
  apply he
  obtain ⟨b,hb⟩ := zero_join (reverse_zero hv') hk
  change ZChain S (n+2+1) at b
  obtain ⟨a,ha'⟩ := (support_iff hi _).mp hb
  change pushZ i (n+2) a = y - k • w - integralD S _ b at ha'
  have hc := FlagCap.relCycle_sub_mul hy hw k
  have hc' : integralD S _ (y - k • w) = 0 := (Coefficients.emptySupport _).mp hc
  have hr : redCycle a := by
    apply (red_push hi _).mp
    rw [ha',redCycle,map_sub,hc',square,sub_zero]
  obtain ⟨c,hc⟩ := fill_contractible hr
  apply (absolute_zero _).mpr
  exact ⟨pushZ i _ c + b,by rw [map_add,push_boundary,hc,ha',sub_add_cancel]⟩


open P202Specs.SpheresDisks
theorem sphereFundamental (n : ℕ) :
    ∃ w : ZChain (OnePoint (E (n+2))) (n+2), fundamental ∅ w := by
  let e : OnePoint (E (n+2)) ≃ₜ sphere (n+2) :=
    onePointEquivSphereOfFinrankEq (by simp [E])
  let f : TopCat.of (OnePoint (E (n+2))) ≅ sphere (n+2) := TopCat.isoOfHomeo e
  let g := (HDiskClass.Spec.H (n+2)).mapIso f
  let p := P202.SingularDegreeZero.reducedPositiveIso ℤ ℤ (sphere (n+2)) (n+2) (by omega)
  obtain ⟨d⟩ := (P202.SpheresDisks.sphereHomology ℤ ℤ (n+2) (n+2)).1 rfl
  obtain ⟨w,hw,ha⟩ := absoluteBasis (n := n+1) ((g ≪≫ p.symm).toLinearEquiv.trans d).toAddEquiv
  refine ⟨w,hw,?_⟩
  intro x _
  have h : ‖(e x).val‖ = 1 := by simp [Metric.mem_sphere]
  let V := (Submodule.span ℝ {(e x).val}).orthogonal
  let : ContractibleSpace ↥V := V.convex.contractibleSpace ⟨0,V.zero_mem⟩
  let i := (stereographic h).symm
  have hi := isOpenEmbedding_stereographic_symm h
  let j : C(V,OnePoint (E (n+2))) :=
    (⟨e.symm,e.symm.continuous⟩ : C(sphere (n+2),OnePoint (E (n+2)))).comp
      (⟨i,hi.continuous⟩ : C(V,sphere (n+2)))
  have he : Set.range j = {x}ᶜ := by
    change Set.range (e.symm ∘ i) = _
    rw [Set.range_comp,show Set.range i = {e x}ᶜ from range_stereographic_symm h (e x).property]
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩ ha'
      exact hb (e.symm_apply_eq.mp ha')
    · intro ha'
      exact ⟨e a,fun he' => ha' (e.injective he'),e.symm_apply_apply _⟩
  rw [← he]
  exact localOfAbsolute (T := ↥V) (i := j) (e.symm.isEmbedding.comp hi.isEmbedding) hw ha

theorem degree (hc : 0 < c) (hc' : c < 1) (hm : 2 ≤ m) :
    ∃ z : ZChain (cut M c) m, fundamental (boundarySet M c) z ∧ ExteriorDegree M c z := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  obtain ⟨w,hw⟩ := sphereFundamental n
  exact degree_of_sphere M hc hc' w hw
end Excision

/-- Apply PL duality to the cut itself. The same fundamental cycle that occurs in
the exterior degree calculation is used to normalize the Thom cocycle. -/
theorem normalizedOnCut {X : Type} [TopologicalSpace X] [CWStructure X]
    {n k : ℕ} (x : PDSpec.cycles (X := TopCat.of X) ∅ n)
    (hx : PDSpec.finiteComplex.{0,0} (TopCat.of X) n (PDSpec.cls x))
    (M : Model (n+k)) {c : ℝ} (hc : 0 < c) (hc' : c < 1) (hm : 3 ≤ n+k)
    (r : ContinuousMap.HomotopyEquiv (cut M c) X) (z : ZChain (cut M c) (n+k))
    (hz : fundamental (boundarySet M c) z) :
    ∃ U : Co (integers (cut M c)) k,
      normalized r.toFun (boundarySet M c) (Nat.add_comm k n) z x.val U ∧
      ∀ L : LocalSpec.System.{0,0} X, shiftedIso r.toFun (boundarySet M c) U L := by
  obtain ⟨d,pl,hbd,V,K,hfin,h,hpl⟩ := CutPL.exists_structure hm M hc hc'
  let P : Structures.PLManifold :=
    { dim := n+k, kind := .halfSpace, carrier := ↥(cut M c),
      top := inferInstance, data := d, pl := pl }
  let : CompactSpace P := isCompact_iff_compactSpace.mp (orientedDomain M hc hc').1
  have he : DualCells.bd P = boundarySet M c := hbd
  have hf : fundamental (DualCells.bd P) z := by rw [he]; exact hz
  have H := ThickCap.thickCap.{0} P K hfin h hpl z hf X r n k (Nat.add_comm k n) x hx.2 hx.2
  obtain ⟨U,hU⟩ := H.1
  have hi := (H.2 U hU).2.1
  rw [he] at hU hi
  exact ⟨U,hU,hi⟩

/-- The oriented Spivak fibration and its degree-one exterior collapse, on
the cofinal even ranks of the product orientation convention. -/
theorem existence : SpivakSpec.existence := by
  intro X _ _ _ n x hx
  obtain ⟨k₀,hk₀⟩ := RegularNeighborhood.exists_regularNeighborhood.{0} (TopCat.of X)
    ⟨inferInstance,hx.1⟩ n
  refine ⟨max k₀ 3,?_⟩
  intro k hk _
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  obtain ⟨M,_,hM⟩ := hk₀ (j+3) (by omega)
  let c : ℝ := 1/2
  have hc : 0 < c := by norm_num [c]
  have hc' : c < 1 := by norm_num [c]
  obtain ⟨hd,_,_,⟨r⟩,ht,hconn⟩ := hM c hc hc'
  let : ConnectedSpace (level M c) := hconn inferInstance
  obtain ⟨z,hz,hdeg⟩ := Excision.degree M hc hc' (by omega)
  obtain ⟨U,hU,hi⟩ := normalizedOnCut x hx M hc hc' (by omega) r z hz
  exact ⟨M,c,hc,hc',hd,r,z,U,hz,hU,hi,
    sphericalFibres hc hc' hx.1 ht r U hU.1 (fun b => hi (regular b)),
    exteriorOfDegree M hc hc' r z hdeg⟩
end IndexGeometry.TOP08.Spivak
