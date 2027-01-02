import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_1
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Examples.SpheresAndTori
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Covering
import Mathlib.Topology.Order.ProjIcc
open Set IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry
open scoped Manifold ContDiff Topology
noncomputable section
namespace IndexGeometry.TOP08.Complement
open ComplementSpec PositionSpec
open SmoothManifolds
local notation "I" => unitInterval
local notation "Q" => (unitInterval × unitInterval)
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

-- Use the two-torus as a compact smooth source without corners. The square
-- is a continuous retract via the product of two quarter-circle arcs.
private abbrev plane : ModelWithCorners ℝ (ModelData.Euclidean 2) (ModelData.ModelSpace 2 .euclidean) where
  toFun := Subtype.val
  invFun x := ⟨x, mem_univ _⟩
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' _ _ := rfl
  right_inv' _ _ := rfl
  source_eq := rfl
  convex_range' := by
    simp only [instIsRCLikeNormedField, ↓reduceDIte]
    apply Convex.convex_isRCLikeNormedField
    rw [Subtype.range_val]
    exact convex_univ
  nonempty_interior' := by
    rw [Subtype.range_val]
    simp [ModelData.modelSet]
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

private abbrev pres := (SphereTorus.torusManifold 2).2.2.choose
private abbrev charts : ChartedSpace (ModelData.ModelSpace 2 .euclidean) (SphereTorusData.Torus 2) where
  atlas := pres.smoothStructure.val
  chartAt x := (pres.smoothStructure.property.1.1 x).choose
  mem_chart_source x := (pres.smoothStructure.property.1.1 x).choose_spec.2
  chart_mem_atlas x := (pres.smoothStructure.property.1.1 x).choose_spec.1

private theorem regular : letI := charts; IsManifold plane ∞ (SphereTorusData.Torus 2) := by
  let := charts
  apply isManifold_of_contDiffOn
  intro e d he hd x hx
  obtain ⟨U,o,h,g,c,a⟩ := (pres.smoothStructure.property.1.2 e he d hd).1
    (plane.symm x) hx.1
  change x ∈ U at h
  apply (c.contDiffAt (o.mem_nhds h)).contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (o.mem_nhds h)] with y hy hu
  exact (a (plane.symm y) hy.1 hu).symm

private abbrev T : Space where
  dim := 2
  kind := .euclidean
  carrier := SphereTorusData.Torus 2
  presentation := pres
  model := plane
  inclusion _ := rfl
  charts := charts
  compatible := Subset.rfl
  regular := regular

private theorem compactT : CompactSpace T := by
  obtain ⟨e,_⟩ := (SphereTorus.angleQuotient 2).2.2
  exact e.compactSpace

private def arc (t : I) : SphereTorusData.Sphere 1 :=
  ⟨![t.val, Real.sqrt (1 - t.val ^ 2)], by
    change (∑ i : Fin 2, ![t.val, Real.sqrt (1 - t.val ^ 2)] i ^ 2) = 1
    rw [Fin.sum_univ_two]
    change t.val ^ 2 + Real.sqrt (1 - t.val ^ 2) ^ 2 = 1
    rw [Real.sq_sqrt (by nlinarith [t.property.1,t.property.2])]
    ring⟩

private theorem arcC : Continuous arc := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private def readArc (x : SphereTorusData.Sphere 1) : I := Set.projIcc 0 1 zero_le_one (x.val 0)
private theorem readC : Continuous readArc := by
  unfold readArc
  exact continuous_projIcc.comp ((continuous_apply _).comp continuous_subtype_val)

private def put (q : Q) : T := ![arc q.1,arc q.2]
private def get (x : T) : Q := (readArc (x 0),readArc (x 1))
private theorem putC : Continuous put := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact arcC.comp continuous_fst
  · exact arcC.comp continuous_snd
private theorem getC : Continuous get :=
  (readC.comp (continuous_apply (0 : Fin 2))).prodMk (readC.comp (continuous_apply (1 : Fin 2)))
private theorem sectionQ (q : Q) : get (put q) = q := by
  change (Set.projIcc 0 1 zero_le_one q.1.val,Set.projIcc 0 1 zero_le_one q.2.val) = q
  simp
private def Move {X : Type} [TopologicalSpace X] (A : Set X) :=
  ∀ (f : C(Q,X)) (K : Set Q), IsClosed K → MapsTo f K A →
  ∃ g : C(Q,X), Nonempty (f.HomotopyRel g K) ∧ ∀ x, g x ∈ A

open private append from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativePosition

-- Smooth with graph control over the fixed set, then avoid relative to it.
-- Slow the composite homotopy to a stop on K, retaining full speed where
-- any point of the track hits S.
private theorem moveSquare (M : Space) (S : Set M) (high : HighCodimension M S)
    (cl : IsClosed S) (ins : S ⊆ M.model.interior M) : Move Sᶜ := by
  let := compactT
  let := charts
  intro f K ck fk
  let F : T → M := f ∘ get
  let C := get ⁻¹' K
  have cc : IsClosed C := ck.preimage getC
  let O : Set (T × M) := (C ×ˢ S)ᶜ
  have graph : ∀ x, (x,F x) ∈ O := fun _ h => fk h.1 h.2
  obtain ⟨H,h,df⟩ := Position.smoothing T M F ∅ O (f.continuous.comp getC)
    isClosed_empty ⟨∅,isOpen_empty,Subset.rfl,contMDiffOn_empty⟩
    (cc.prod cl).isOpen_compl graph
  have bd : T.model.boundary T ⊆ C := by
    intro x hx
    have hr : range T.model = univ := by
      exact Set.range_eq_univ.mpr (fun y => ⟨⟨y,mem_univ _⟩,rfl⟩)
    exact False.elim ((T.model.isInteriorPoint_iff_not_isBoundaryPoint x).mp
      (by rw [ModelWithCorners.IsInteriorPoint,hr,interior_univ]; trivial) hx)
  have low : AvoidanceSpec.LowDimensional T M S := by
    obtain ⟨r,s,e,d⟩ := high
    refine ⟨r,s,e,fun i => ?_⟩
    change 2 + _ < _
    have := d i
    omega
  obtain ⟨J,j,_,av⟩ := Avoidance.smoothAvoidance T M S low cl ins
    (fun x => H (1,x)) C univ df cc bd
    (disjoint_left.mpr (fun x hx hy => h.2.2.2 1 x ⟨hx,hy⟩)) isOpen_univ (subset_univ _)
  have jj : Deformation T M (fun x => H (1,x)) ∅ O J := by
    refine ⟨j.1,j.2.1,by simp,?_⟩
    intro t x bad
    apply h.2.2.2 1 x
    refine ⟨bad.1,?_⟩
    change H (1,x) ∈ S
    rw [← show J (t,x) = H (1,x) from j.2.2.1 t x bad.1]
    exact bad.2
  obtain ⟨G,g,endG,_⟩ := append h jj
  let L : I × Q → M := fun p => G (p.1,put p.2)
  have lc : Continuous L := g.1.comp (continuous_fst.prodMk (putC.comp continuous_snd))
  have start (x : Q) : L (0,x) = f x := by
    change G (0,put x) = _
    rw [g.2.1]
    simp [F,sectionQ]
  let bad := Prod.snd '' (L ⁻¹' S)
  have cb : IsClosed bad := ((cl.preimage lc).isCompact.image continuous_snd).isClosed
  have dis : Disjoint K bad := by
    apply disjoint_left.mpr
    rintro _ hx ⟨⟨t,x⟩,hy,rfl⟩
    exact g.2.2.2 t (put x) ⟨show get (put x) ∈ K by rw [sectionQ]; exact hx,hy⟩
  obtain ⟨u,uz,uo,ub⟩ := exists_continuous_zero_one_of_isClosed ck cb dis
  let a : C(Q,I) := ⟨fun x => ⟨u x,ub x⟩,u.continuous.subtype_mk _⟩
  let b : C(Q,M) := ⟨fun x => L (a x,x), lc.comp (a.continuous.prodMk continuous_id)⟩
  refine ⟨b,⟨⟨⟨⟨fun p => L (p.1 * a p.2,p.2),lc.comp (by fun_prop)⟩,
    fun x => by simpa using start x,fun x => by simp [b]⟩,?_⟩⟩,?_⟩
  · intro t x hx
    have e : a x = 0 := Subtype.ext (uz hx)
    change L (t * a x,x) = f x
    rw [e,mul_zero,start]
  · intro x hx
    have e : a x = 1 := Subtype.ext (uo (show x ∈ bad from ⟨(a x,x),hx,rfl⟩))
    change G (a x,put x) ∈ S at hx
    rw [e,endG] at hx
    exact av _ hx

section
variable {X : Type} [TopologicalSpace X] {A : Set X}
private def inc (A : Set X) : C(A,X) := ⟨Subtype.val,continuous_subtype_val⟩

private theorem liftPath (m : Move A) {a b : A} (p : Path a.val b.val) :
    ∃ q : Path a b, p.Homotopic (q.map (inc A).continuous) := by
  let f : C(Q,X) := ⟨fun x => p x.2,p.continuous.comp continuous_snd⟩
  let K : Set Q := Prod.snd ⁻¹' ({0,1} : Set I)
  have ck : IsClosed K := (show IsClosed ({0,1} : Set I) from (finite_singleton _ |>.insert _).isClosed).preimage continuous_snd
  have fk : MapsTo f K A := by
    intro x hx
    change p x.2 ∈ A
    rcases (show x.2 = 0 ∨ x.2 = 1 from hx) with h|h
    · rw [h,p.source]; exact a.property
    · rw [h,p.target]; exact b.property
  obtain ⟨g,⟨H⟩,hg⟩ := m f K ck fk
  have eq (t : I) (ht : t ∈ ({0,1} : Set I)) : g (0,t) = p t :=
    (H.apply_one (0,t)).symm.trans (H.eq_fst 1 (x := (0,t)) ht)
  let q : Path a b := {
    toFun := fun t => ⟨g (0,t),hg _⟩
    continuous_toFun := (g.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
    source' := Subtype.ext ((eq 0 (.inl rfl)).trans p.source)
    target' := Subtype.ext ((eq 1 (.inr rfl)).trans p.target) }
  refine ⟨q,⟨⟨⟨⟨fun x => H (x.1,0,x.2),H.continuous.comp (by fun_prop)⟩,
    fun t => H.apply_zero (0,t),fun t => H.apply_one (0,t)⟩,?_⟩⟩⟩
  exact fun t x hx => H.eq_fst t (x := (0,x)) hx

-- Fixing the entire perimeter preserves both paths and the endpoints.
private theorem liftHomotopy (m : Move A) {a b : A} (p q : Path a b)
    (H : (p.map (inc A).continuous).Homotopy (q.map (inc A).continuous)) :
    p.Homotopic q := by
  let E : Set I := {0,1}
  let K : Set Q := Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' E
  have ce : IsClosed E := (finite_singleton _ |>.insert _).isClosed
  have ck : IsClosed K := (ce.preimage continuous_fst).union (ce.preimage continuous_snd)
  let f : C(Q,X) := ⟨H,H.continuous⟩
  have fk : MapsTo f K A := by
    rintro ⟨s,t⟩ h
    change H (s,t) ∈ A
    rcases (show (s = 0 ∨ s = 1) ∨ t = 0 ∨ t = 1 from h) with (rfl|rfl)|rfl|rfl
    · rw [H.apply_zero]; exact (p t).property
    · rw [H.apply_one]; exact (q t).property
    · rw [Path.Homotopy.source]; exact a.property
    · rw [Path.Homotopy.target]; exact b.property
  obtain ⟨g,⟨J⟩,hg⟩ := m f K ck fk
  have eq (x : Q) (hx : x ∈ K) : g x = H x :=
    (J.apply_one x).symm.trans (J.eq_fst 1 hx)
  refine ⟨⟨⟨⟨fun x => ⟨g x,hg x⟩,g.continuous.subtype_mk _⟩,
    fun t => Subtype.ext ((eq (0,t) (.inl (.inl rfl))).trans (H.apply_zero t)),
    fun t => Subtype.ext ((eq (1,t) (.inl (.inr rfl))).trans (H.apply_one t))⟩,?_⟩⟩
  exact fun s t ht => Subtype.ext ((eq (s,t) (.inr ht)).trans (H.eq_fst s ht))

private theorem conclude [PathConnectedSpace X] (m : Move A) : Conclusion A := by
  refine ⟨⟨?_,fun a b => ?_⟩,fun a => ?_⟩
  · obtain ⟨g,_,hg⟩ := m (ContinuousMap.const Q (Classical.arbitrary X)) ∅
      isClosed_empty (by simp [MapsTo])
    exact ⟨⟨g (0,0),hg _⟩⟩
  · obtain ⟨q,_⟩ := liftPath m (PathConnectedSpace.somePath a.val b.val) (a := a) (b := b)
    exact ⟨q⟩
  · let e : FundamentalGroup A a ≃ Path.Homotopic.Quotient a a := CategoryTheory.End.homEquiv
    let d : FundamentalGroup X a.val ≃ Path.Homotopic.Quotient a.val a.val := CategoryTheory.End.homEquiv
    let r := fun x : Path.Homotopic.Quotient a a => x.map (inc A)
    change Function.Bijective (d.symm ∘ r ∘ e)
    suffices hr : Function.Bijective r from d.symm.bijective.comp (hr.comp e.bijective)
    constructor
    · intro u v
      induction u using Path.Homotopic.Quotient.ind with
      | mk p =>
        induction v using Path.Homotopic.Quotient.ind with
        | mk q =>
          intro e
          obtain ⟨H⟩ := Path.Homotopic.Quotient.exact (p := p.map (inc A).continuous)
            (q := q.map (inc A).continuous) e
          exact Path.Homotopic.Quotient.eq.mpr (liftHomotopy m p q H)
    · intro u
      induction u using Path.Homotopic.Quotient.ind with
      | mk p =>
        obtain ⟨q,h⟩ := liftPath m p (a := a) (b := a)
        exact ⟨Path.Homotopic.Quotient.mk q,Path.Homotopic.Quotient.eq.mpr h.symm⟩

-- Push each radius r to max(r,t), gluing to the identity at the rim.
private theorem exterior {S U : Set X} (m : Move Sᶜ) (P : Polar S U) : Move Uᶜ := by
  classical
  let := P.top
  intro f K ck fk
  obtain ⟨g,⟨H⟩,hg⟩ := m f K ck (fun x hx h => fk hx (P.core h))
  let push : I → (P.D \ S : Set X) → (P.D \ S : Set X) := fun t x =>
    P.coord.symm ((P.coord x).1,
      ⟨max (P.coord x).2.val t.val,
       lt_of_lt_of_le (P.coord x).2.property.1 (le_max_left _ _),
       max_le (P.coord x).2.property.2 t.property.2⟩)
  have cp : Continuous (fun z : I × (P.D \ S : Set X) => push z.1 z.2) := by
    unfold push
    exact P.coord.symm.continuous.comp
      ((P.coord.continuous.comp continuous_snd).fst.prodMk
        ((((P.coord.continuous.comp continuous_snd).snd.subtype_val).max
          continuous_fst.subtype_val).subtype_mk _))
  have fixed (t : I) (x : (P.D \ S : Set X)) (h : t.val ≤ (P.coord x).2.val) :
      push t x = x := by
    apply P.coord.injective
    unfold push
    rw [Homeomorph.apply_symm_apply]
    exact Prod.ext rfl (Subtype.ext (max_eq_left h))
  let L : I × Q → X := fun z => if h : g z.2 ∈ P.D then
    (push z.1 ⟨g z.2,h,hg z.2⟩).val else g z.2
  have out (z : I × Q) (hz : g z.2 ∉ U) : L z = g z.2 := by
    unfold L
    split
    next h =>
      let x : (P.D \ S : Set X) := ⟨g z.2,h,hg z.2⟩
      exact congrArg Subtype.val (fixed z.1 x (by rw [(P.rim x).mp hz]; exact z.1.property.2))
    next => rfl
  have lc : Continuous L := by
    let w : I × Q → X := fun z => g z.2
    have cw : Continuous w := g.continuous.comp continuous_snd
    let A := w ⁻¹' P.D
    let B := w ⁻¹' Uᶜ
    have ca : ContinuousOn L A := by
      rw [continuousOn_iff_continuous_domRestrict]
      let v : A → (P.D \ S : Set X) := fun z => ⟨w z.val,z.property,hg _⟩
      have cv : Continuous v := (cw.comp continuous_subtype_val).subtype_mk _
      have c := (cp.comp (continuous_subtype_val.fst.prodMk cv)).subtype_val
      apply c.congr
      intro z
      change (push z.val.1 (v z)).val = L z.val
      unfold L
      rw [dite_eq_left (show g z.val.2 ∈ P.D from z.property)]
    have cb : ContinuousOn L B := cw.continuousOn.congr (fun z hz => out z hz)
    have e : A ∪ B = univ := eq_univ_of_forall (fun z =>
      or_iff_not_imp_right.mpr (fun h => P.inside (not_not.mp h)))
    rw [← continuousOn_univ,← e]
    exact ca.union_of_isClosed cb (P.closed.preimage cw) (P.opened.isClosed_compl.preimage cw)
  let b : C(Q,X) := ⟨fun x => L (1,x),lc.comp (continuous_const.prodMk continuous_id)⟩
  have J : Nonempty (g.HomotopyRel b K) := by
    refine ⟨⟨⟨⟨L,lc⟩,?_,fun _ => rfl⟩,?_⟩⟩
    · intro x
      change L (0,x) = g x
      unfold L
      split
      next h => exact congrArg Subtype.val (fixed 0 _ (P.coord _).2.property.1.le)
      next => rfl
    · intro t x hx
      apply out
      change g x ∉ U
      rw [← H.apply_one x,H.eq_fst 1 hx]
      exact fk hx
  obtain ⟨j⟩ := J
  refine ⟨b,⟨H.trans j⟩,?_⟩
  intro x
  change L (1,x) ∉ U
  unfold L
  split
  next h =>
    apply (P.rim _).mpr
    unfold push
    rw [Homeomorph.apply_symm_apply]
    exact max_eq_right (P.coord _).2.property.2
  next h => exact fun hx => h (P.inside hx)
end

theorem complementPiOne : ComplementSpec.complementPiOne := by
  intro M _ S high cl ins
  have := (Covering.manifold M.model M).2.1
  have m := moveSquare M S high cl ins
  exact ⟨conclude m,fun _ _ P => conclude (exterior m P)⟩

end IndexGeometry.TOP08.Complement
