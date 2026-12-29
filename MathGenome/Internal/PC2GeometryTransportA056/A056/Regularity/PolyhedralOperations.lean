import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PolyhedralOperations
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PolyhedralRefinement
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.SimplexStokes
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure

noncomputable section
open MeasureTheory TopologicalSpace Set A056.Geometry
open scoped ENNReal
namespace A056.PolyhedralOperations
variable {N k : ℕ} {K : Set (E N)}
abbrev Test (N k : ℕ) := TestForm (⊤ : Opens (E N)) k
abbrev Chain (N k : ℕ) := Current (⊤ : Opens (E N)) k

theorem Piece.dim (p : Piece N k) : affineDim p.cell = k :=
  (Refinement.support p.chart p.full).2

theorem Piece.compact (p : Piece N k) : IsCompact p.cell := by
  have h := (Refinement.support p.chart p.full).1
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨h.1.isClosed,h.2⟩

def Piece.frame (p : Piece N k) : Fin k → E N :=
  fun i => p.chart.linearIsometry (EuclideanSpace.basisFun (Fin k) ℝ i)

theorem Piece.unit (p : Piece N k) : ‖frameVector p.frame‖ = 1 :=
  frame_norm ((EuclideanSpace.basisFun (Fin k) ℝ).orthonormal.comp_linearIsometry
    p.chart.linearIsometry)

theorem Piece.eval (p : Piece N k) (α : Test N k) :
    p.act α = ∫ x in p.cell, frameVector p.frame (α x) ∂H k :=
  polytopeCurrent_apply _ _ p.full α

theorem Piece.span (p : Piece N k) :
    vectorSpan ℝ p.cell = LinearMap.range p.chart.linearIsometry.toLinearMap := by
  apply Submodule.eq_of_le_of_finrank_eq
  · change vectorSpan ℝ (p.chart.toAffineMap '' p.domain) ≤ _
    rw [← AffineMap.map_vectorSpan]
    rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩
  · have hd := p.dim
    rw [affineDim, direction_affineSpan] at hd
    rw [hd, LinearMap.finrank_range_of_inj p.chart.linearIsometry.injective]
    simp [E]

set_option maxHeartbeats 800000 in
/-- Both charts span the direction of the cell. Alternation gives the determinant
of the frame change, whose absolute value is one by the two frame norms. -/
theorem orientation (p q : Piece N k) (h : p.cell = q.cell) :
    p.act = q.act ∨ p.act = -q.act := by
  have hu (i : Fin k) : ∃ u, q.chart.linearIsometry u = p.frame i := by
    change p.frame i ∈ LinearMap.range q.chart.linearIsometry.toLinearMap
    rw [← q.span, ← h, p.span]
    exact ⟨_,rfl⟩
  choose u he using hu
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  have e : frameVector p.frame = b.det u • frameVector q.frame := by
    apply ContinuousLinearMap.ext
    intro a
    let c : E k [⋀^Fin k]→ₗ[ℝ] ℝ := a.toAlternatingMap.compLinearMap q.chart.linearIsometry.toLinearMap
    have hc := DFunLike.congr_fun (c.eq_smul_basis_det b) u
    rw [smul_apply, smul_eq_mul, mul_comm] at hc
    rw [← show (fun i => q.chart.linearIsometry (u i)) = p.frame from funext he]
    exact hc
  have ha := congrArg norm e
  have normEq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (r : ℝ) (x : X) : ‖r • x‖ = ‖r‖ * ‖x‖ := norm_smul r x
  have ha := ha.trans (normEq (b.det u) (frameVector q.frame))
  rw [p.unit,q.unit,mul_one,Real.norm_eq_abs] at ha
  have eq : p.act = b.det u • q.act := by
    apply ContinuousLinearMap.ext
    intro α
    rw [p.eval,smul_apply,q.eval,h,e,← integral_smul]
    rfl
  rcases eq_or_eq_neg_of_abs_eq ha.symm with hp|hp
  · left; simpa [hp] using eq
  · right; rw [eq,hp]; exact neg_one_smul ℝ q.act

theorem pointPiece (x : E N) : ∃ p : Piece N 0, p.cell = {x} := by
  obtain ⟨f,P,hp,he,_⟩ := SimplexStokes.identification (k := 0) (fun _ => x)
    linearIndependent_empty_type
  refine ⟨⟨f,P,hp⟩,he.trans ?_⟩
  rw [range_const,convexHull_singleton]

theorem point_eq (p : Piece N 0) {x : E N} (h : p.cell = {x}) : p.act = pointCurrent x := by
  apply ContinuousLinearMap.ext
  intro α
  rw [p.eval,h,Nat.cast_zero,H_zero,Measure.restrict_singleton,Measure.count_singleton,
    one_smul,integral_dirac,pointCurrent_apply]
  rw [show p.frame = Fin.elim0 from funext fun i => Fin.elim0 i]
  rfl

theorem Piece.mem (p : Piece N k) (h : p.cell ⊆ K) : p.act ∈ polyhedralIn K k := by
  apply AddSubgroup.subset_closure
  cases k with
  | zero =>
    obtain ⟨x,hx⟩ := (p.full.2.mono interior_subset).image p.chart
    have e : p.cell = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx,by
      rintro _ ⟨y,_,rfl⟩
      obtain ⟨z,_,rfl⟩ := hx
      rw [Subsingleton.elim y z]⟩
    exact ⟨x,h hx,Or.inl (point_eq p e)⟩
  | succ k => exact ⟨p.chart,p.domain,p.full,h,Or.inl rfl⟩

theorem finite_pieces {T : Chain N k} (ht : T ∈ polyhedralIn K k) :
    ∃ C : Set (Piece N k), C.Finite ∧ (∀ p ∈ C, p.cell ⊆ K) ∧
      T ∈ AddSubgroup.closure (Piece.act '' C) := by
  induction ht using AddSubgroup.closure_induction with
  | mem T h =>
    suffices ∃ p : Piece N k, p.cell ⊆ K ∧ (T = p.act ∨ T = -p.act) by
      obtain ⟨p,hp,he⟩ := this
      refine ⟨{p},finite_singleton _,by simpa using hp,?_⟩
      have hm : p.act ∈ AddSubgroup.closure (Piece.act '' {p}) :=
        AddSubgroup.subset_closure (mem_image_of_mem _ (mem_singleton _))
      rcases he with rfl|rfl
      · exact hm
      · exact neg_mem hm
    cases k with
    | zero =>
      obtain ⟨x,hx,he⟩ := h
      obtain ⟨p,hp⟩ := pointPiece x
      exact ⟨p,hp ▸ singleton_subset_iff.mpr hx,by rw [point_eq p hp]; exact he⟩
    | succ k =>
      obtain ⟨f,P,hp,hs,he⟩ := h
      exact ⟨⟨f,P,hp⟩,hs,he⟩
  | zero => exact ⟨∅,finite_empty,by simp,zero_mem _⟩
  | neg _ _ ih =>
    obtain ⟨C,hc,hs,hm⟩ := ih
    exact ⟨C,hc,hs,neg_mem hm⟩
  | add _ _ _ _ ia ib =>
    obtain ⟨C,hc,hs,hm⟩ := ia
    obtain ⟨B,hb,ht,hn⟩ := ib
    refine ⟨C ∪ B,hc.union hb,fun p h => h.elim (hs p) (ht p),?_⟩
    rw [image_union]
    exact add_mem (AddSubgroup.closure_mono subset_union_left hm)
      (AddSubgroup.closure_mono subset_union_right hn)

def sums {ι : Type} [Fintype ι] (p : ι → Piece N k) : AddSubgroup (Chain N k) where
  carrier := {T | ∃ n : ι → ℤ, T = ∑ i, n i • (p i).act}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,by simp [add_smul,Finset.sum_add_distrib]⟩
  neg_mem' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨-a,by simp [Finset.sum_neg_distrib]⟩

theorem sums_mem {ι : Type} [Fintype ι] (p : ι → Piece N k) (i : ι) :
    (p i).act ∈ sums p := by
  classical
  exact ⟨fun j => if j = i then 1 else 0,by simp [ite_smul]⟩

set_option maxHeartbeats 1000000 in
theorem refinement : Spec.refinement := by
  classical
  intro N k K T ht
  obtain ⟨C,hc,hs,hm⟩ := finite_pieces ht
  have hp : ∀ S ∈ Piece.cell '' C, IsPolytope S := by
    rintro _ ⟨p,_,rfl⟩
    exact (Refinement.support p.chart p.full).1
  obtain ⟨D,tr,sub,_,faces,disj⟩ := Refinement.common (hc.image Piece.cell) hp finite_empty
  let s := tr.1.1.toFinset.filter fun S => affineDim S = k
  have hmem (i : ↥s) : i.val ∈ D ∧ affineDim i.val = k := by simpa only [s,Finset.mem_filter,Set.Finite.mem_toFinset] using i.property
  have hex (i : ↥s) : ∃ p : Piece N k, i.val ⊆ K ∧ p.cell = i.val := by
    obtain ⟨_,⟨q,hq,rfl⟩,h⟩ := sub _ (hmem i).1
    obtain ⟨hf,he⟩ := Refinement.pullback q.chart (tr.2.1 _ (hmem i).1)
      (h.trans (image_subset_range _ _)) (hmem i).2
    exact ⟨⟨q.chart,_,hf⟩,h.trans (hs q hq),he⟩
  choose p hsub he using hex
  suffices T ∈ sums p by
    obtain ⟨n,hn⟩ := this
    exact ⟨D,s,p,n,tr.1,disj,fun i => ⟨(hmem i).1,tr.2.1 _ (hmem i).1,hsub i,he i⟩,hn⟩
  refine (AddSubgroup.closure_le (sums p)).mpr ?_ hm
  rintro _ ⟨q,hq,rfl⟩
  have h := mem_image_of_mem Piece.cell hq
  obtain ⟨t,ht,full,eq⟩ := Refinement.oriented q.chart q.full tr.1.1
    (faces _ h _ ⟨(hp _ h).1.convex,IsExtreme.rfl⟩)
  rw [Piece.act,eq]
  apply AddSubgroup.sum_mem
  intro S hS
  have ht' : S ∈ Refinement.topCells D q.cell k := ht ▸ (show S ∈ (t : Set _) from hS)
  let i : ↥s := ⟨S,Finset.mem_filter.mpr ⟨tr.1.1.mem_toFinset.mpr ht'.1,ht'.2.2⟩⟩
  let r : Piece N k := ⟨q.chart,_,(full S hS).1⟩
  change r.act ∈ sums p
  rcases orientation r (p i) ((full S hS).2.trans (he i).symm) with e|e
  · rw [e]; exact sums_mem p i
  · rw [e]; exact neg_mem (sums_mem p i)

theorem vertices {S : Set (E N)} (h : IsSimplex S) (d : affineDim S = k) :
    ∃ v : Fin (k+1) → E N, LinearIndependent ℝ (simplexEdges v) ∧
      convexHull ℝ (range v) = S := by
  obtain ⟨B,hb,hn,hi,rfl⟩ := h
  let := hb.fintype
  have := hn.to_subtype
  have he := hi.finrank_vectorSpan_add_one
  rw [Subtype.range_coe] at he
  rw [affineDim,affineSpan_convexHull,direction_affineSpan] at d
  rw [d] at he
  let e := (Fintype.equivFinOfCardEq he.symm).symm
  let v : Fin (k+1) → E N := Subtype.val ∘ e
  have hv : AffineIndependent ℝ v := hi.comp_embedding e.toEmbedding
  have hl := (affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hv
  let g : Fin k → {i : Fin (k+1) // i ≠ 0} := fun i => ⟨i.succ,Fin.succ_ne_zero _⟩
  refine ⟨v,hl.comp g (fun i j h => Fin.succ_injective k (congrArg Subtype.val h)),?_⟩
  rw [show range v = B from (e.surjective.range_comp _).trans Subtype.range_coe]

theorem simplex_mem (v : Fin (k+1) → E N) (h : convexHull ℝ (range v) ⊆ K) :
    orderedSimplex v ∈ polyhedralIn K k := by
  by_cases hv : LinearIndependent ℝ (simplexEdges v)
  · obtain ⟨f,P,hp,he,eq⟩ := SimplexStokes.identification v hv
    have hm := Piece.mem ⟨f,P,hp⟩ (K := K) (by change f '' P ⊆ K; rw [he]; exact h)
    rcases eq with e|e
    · rw [e]; exact hm
    · rw [e]; exact neg_mem hm
  rw [SimplexStokes.degenerate v hv]
  exact zero_mem _

theorem simplex_boundary (v : Fin (k+2) → E N) (h : convexHull ℝ (range v) ⊆ K) :
    currentBoundary (m := (k : ℤ)+1) (orderedSimplex (k := k+1) v) ∈ polyhedralIn K (k+1-1 : ℤ) := by
  have cast_mem {i j : ℤ} (e : i = j) (x : Current (⊤ : Opens (E N)) i) :
      (e ▸ x : Current (⊤ : Opens (E N)) j) ∈ polyhedralIn K j → x ∈ polyhedralIn K i := by
    subst j; exact id
  apply cast_mem (add_sub_cancel_right (k : ℤ) 1)
  rw [SimplexStokes.boundary_current]
  apply AddSubgroup.sum_mem
  intro i _
  refine AddSubgroup.zsmul_mem _ (simplex_mem _ ((convexHull_mono ?_).trans h)) _
  rintro _ ⟨j,rfl⟩
  exact ⟨i.succAbove j,rfl⟩

theorem piece_boundary (p : Piece N k) (hs : IsSimplex p.cell) (h : p.cell ⊆ K) :
    currentBoundary p.act ∈ polyhedralIn K ((k : ℤ)-1) := by
  cases k with
  | zero => rw [currentBoundary_degreeZero]; exact zero_mem _
  | succ k =>
    obtain ⟨v,hv,he⟩ := vertices hs p.dim
    obtain ⟨f,P,hp,eq,sign⟩ := SimplexStokes.identification v hv
    have hb := simplex_boundary v (K := K) (by rw [he]; exact h)
    have hn (T : Chain N (k+1)) : currentBoundary (-T) = -currentBoundary T := rfl
    rcases orientation p ⟨f,P,hp⟩ (eq.trans he).symm with e|e <;>
      rcases sign with a|a <;> rw [a] at hb <;> rw [e]
    · exact hb
    · exact (neg_mem_iff.mp (show -currentBoundary (polytopeCurrent f P) ∈ _ from hb))
    · exact neg_mem hb
    · exact hb

theorem boundary : Spec.boundary := by
  intro N m K T ht
  cases m with
  | negSucc l =>
    have : Subsingleton (Current (⊤ : Opens (E N)) (Int.negSucc l - 1)) :=
      current_outside (Or.inl (by omega))
    rw [Subsingleton.elim (currentBoundary T) 0]
    exact zero_mem _
  | ofNat k =>
    obtain ⟨D,s,p,n,_,_,hs,rfl⟩ := refinement ht
    let b : Chain N k →+ Current (⊤ : Opens (E N)) ((k : ℤ)-1) :=
      ⟨⟨currentBoundary,rfl⟩,fun _ _ => rfl⟩
    change b _ ∈ polyhedralIn K ((k : ℤ)-1)
    rw [map_sum]
    apply AddSubgroup.sum_mem
    intro i _
    rw [map_zsmul]
    apply AddSubgroup.zsmul_mem
    exact piece_boundary _ (by rw [(hs i).2.2.2]; exact (hs i).2.1)
      (by rw [(hs i).2.2.2]; exact (hs i).2.2.1)

private abbrev normInst (X : Type) [NormedAddCommGroup X] : ContinuousENorm X := inferInstance
local instance : ContinuousENorm (ExteriorVector N (k : ℤ)) := normInst (ExteriorVector N (k : ℤ))

set_option maxHeartbeats 1200000 in
theorem mass_density (T : Chain N k) (μ : Measure (E N)) [IsFiniteMeasure μ]
    (τ : E N → ExteriorVector N k) (hm : @Measurable _ _ _ (borel _) τ)
    (hu : ∀ᵐ x ∂μ, ‖τ x‖ = 1)
    (he : ∀ α, T α = ∫ x, τ x (α x) ∂μ) (V : Opens (E N)) :
    currentMassOn T V = μ V := by
  let U : Opens (E N) := ⊤
  let e : E N ≃ᵐ ↥U := (MeasurableEquiv.Set.univ _).symm
  let ν := μ.map e
  let σ : U → ExteriorVector N k := fun x => τ x.val
  let := borel (ExteriorVector N k)
  have : BorelSpace (ExteriorVector N k) := ⟨rfl⟩
  have := FiniteDimensional.proper ℝ (ExteriorVector N k)
  have := U.isOpen.locallyCompactSpace
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hr : IsRadon ν := ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  have hs : Measurable σ := hm.comp measurable_subtype_coe
  have hn : ∀ᵐ x ∂ν, ‖σ x‖ = 1 := e.measurableEmbedding.ae_map_iff.mpr hu
  have hi : Integrable σ ν :=
    (integrable_const (μ := ν) (1 : ℝ)).mono' (f := σ) hs.aestronglyMeasurable
      (hn.mono fun _ h => h.le)
  obtain ⟨⟨ρ,hρ⟩,hv⟩ := LocalVectorMeasure.density ν hr σ hi.locallyIntegrable
  have eq : ρ.variation = ν := by
    rw [hv ρ hρ]
    refine (withDensity_congr_ae ?_).trans withDensity_one
    filter_upwards [hn] with x hx
    rw [← ofReal_norm,hx,ENNReal.ofReal_one]; rfl
  have rep : CurrentRepresentation T ρ := by
    refine ⟨ρ.variation_radon,σ,hs,?_,?_,?_⟩
    · rw [eq]
      simpa only [massNorm_eq_norm] using hn
    · rw [eq]; exact hρ
    intro α
    rw [eq,he]
    exact (e.measurableEmbedding.integral_map (μ := μ)
      (fun x => σ x (α x.val))).symm
  have h := (CurrentMeasure.converse ρ).2 T rep
  rw [(CurrentMeasure.representation T h).2.2,
    (CurrentMeasure.representation T h).2.1 ρ rep,eq]
  exact e.measurableEmbedding.map_apply _ _

def signedFrame (p : Piece N k) (z : ℤ) : ExteriorVector N k :=
  if 0 ≤ z then frameVector p.frame else -frameVector p.frame

theorem signed_unit (p : Piece N k) (z : ℤ) : ‖signedFrame p z‖ = 1 := by
  unfold signedFrame
  split
  · exact p.unit
  · exact (norm_neg (frameVector p.frame)).trans p.unit

theorem Piece.integrable (p : Piece N k) (ξ : ExteriorVector N k) (α : Test N k) :
    Integrable (fun x => ξ (α x)) ((H k).restrict p.cell) :=
  (ξ.continuous.comp α.continuous).continuousOn.integrableOn_of_subset_isCompact
    p.compact p.compact.measurableSet Subset.rfl (fullPolytope_measure_lt_top _ p.full).ne

theorem signed_integral (p : Piece N k) (z : ℤ) (α : Test N k) :
    (z • p.act : Chain N k) α =
      ∫ x, signedFrame p z (α x) ∂((z.natAbs : ℝ≥0∞) • (H k).restrict p.cell) := by
  rw [smul_apply,p.eval,integral_smul_measure,ENNReal.toReal_natCast,zsmul_eq_mul,smul_eq_mul]
  unfold signedFrame
  split
  next h =>
    rw [← Int.cast_natCast (R := ℝ) z.natAbs,Int.natAbs_of_nonneg h]
  next h =>
    have he : (z.natAbs : ℤ) = -z := by omega
    simp only [neg_apply, integral_neg]
    rw [← Int.cast_natCast (R := ℝ) z.natAbs,he,Int.cast_neg,neg_mul_neg]

set_option maxHeartbeats 1600000 in
/-- Weight each cell by its absolute multiplicity and put the sign in the
density. Null intersections make the sum of indicator fields a unit vector
almost everywhere for this weighted measure. -/
theorem local_mass {ι : Type} [Fintype ι] (p : ι → Piece N k) (n : ι → ℤ)
    (hd : ∀ i j, i ≠ j → H k ((p i).cell ∩ (p j).cell) = 0) (V : Opens (E N)) :
    currentMassOn (∑ i, n i • (p i).act) V =
      ∑ i, (n i).natAbs * H k ((V : Set (E N)) ∩ (p i).cell) := by
  classical
  let := borel (ExteriorVector N k)
  have : BorelSpace (ExteriorVector N k) := ⟨rfl⟩
  have := FiniteDimensional.proper ℝ (ExteriorVector N k)
  let μ (i : ι) := ((n i).natAbs : ℝ≥0∞) • (H k).restrict (p i).cell
  let a (i : ι) := signedFrame (p i) (n i)
  let τ (x : E N) := ∑ i, (p i).cell.indicator (fun _ => a i) x
  have addInst (X : Type) [NormedAddCommGroup X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] : MeasurableAdd₂ X := inferInstance
  have := addInst (ExteriorVector N k)
  have hm : Measurable τ := Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.indicator (p i).compact.measurableSet
  have he (i : ι) : ∀ᵐ x ∂μ i, τ x = a i := by
    apply Measure.ae_smul_measure
    have ha : ∀ᵐ x ∂(H k).restrict (p i).cell, ∀ j, j ≠ i → x ∉ (p j).cell := by
      refine ae_all_iff.mpr fun j => ?_
      by_cases hj : j = i
      · exact Filter.Eventually.of_forall fun _ h => (h hj).elim
      have hz := hd j i hj
      rw [← Measure.restrict_apply (p j).compact.measurableSet] at hz
      exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun _ h _ => h
    filter_upwards [ha, ae_restrict_mem (μ := H (k : ℝ)) (p i).compact.measurableSet] with x hx hi
    unfold τ
    rw [Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem (hx j hj) _) (by simp),
      indicator_of_mem hi]
  have hu : ∀ᵐ x ∂∑ i, μ i, ‖τ x‖ = 1 :=
    ae_finsetSum_measure_iff.mpr fun i _ => (he i).mono fun x h =>
      (congrArg norm h).trans (signed_unit _ _)
  have hf : IsFiniteMeasure (∑ i, μ i) := by
    constructor
    rw [Measure.finsetSum_apply]
    apply ENNReal.sum_lt_top.mpr
    intro i _
    rw [show μ i = _ from rfl,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (by simp) (fullPolytope_measure_lt_top _ (p i).full)
  rw [mass_density _ _ τ hm hu _ V,Measure.finsetSum_apply]
  · exact Finset.sum_congr rfl fun i _ => by
      simp only [μ,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply V.isOpen.measurableSet]
  intro α
  have hi (i : ι) : Integrable (fun x => a i (α x)) (μ i) :=
    ((p i).integrable (a i) α).smul_measure (by simp)
  have eq (i : ι) : (fun x => a i (α x)) =ᵐ[μ i] (fun x => τ x (α x)) :=
    (he i).mono fun x h => by simp only [h]
  rw [sum_apply,integral_finsetSum_measure (fun i _ => (hi i).congr (eq i))]
  exact Finset.sum_congr rfl fun i _ => (signed_integral (p i) (n i) α).trans
    (integral_congr_ae (eq i))

theorem mass : Spec.mass := by
  intro N k ι _ p n hd
  simpa only [currentMass,Opens.coe_top,univ_inter] using local_mass p n hd ⊤

theorem Piece.positive (p : Piece N k) (V : Opens (E N))
    (h : ((V : Set (E N)) ∩ p.cell).Nonempty) :
    0 < H k ((V : Set (E N)) ∩ p.cell) := by
  obtain ⟨_,hx,y,hy,rfl⟩ := h
  have hc : Convex ℝ p.domain := by
    obtain ⟨s,_,he⟩ := p.full.1
    rw [he]; exact convex_convexHull _ _
  have hy' : y ∈ closure (interior p.domain) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior p.full.2]
    exact subset_closure hy
  have ho := V.isOpen.preimage p.chart.continuous
  have hn := mem_closure_iff.mp hy' _ ho hx
  have hp := (ho.inter isOpen_interior).measure_pos (euclideanVolume k) hn
  rw [← lebesgueVolume_apply,← H_affineIsometry_image p.chart] at hp
  refine hp.trans_le (measure_mono ?_)
  rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
  exact ⟨hz,z,interior_subset hz',rfl⟩

theorem zero_mass_of_vanish {m : ℤ} {T : Current (⊤ : Opens (E N)) m} {V : Opens (E N)}
    (h : currentVanishesOn T V) : currentMassOn T V = 0 := by
  exact le_bot_iff.mp (iSup_le fun α => iSup_le fun hs => iSup_le fun _ => by
    rw [h α hs,ENNReal.ofReal_zero]; exact le_rfl)

theorem Piece.off (p : Piece N k) {V : Opens (E N)} (h : Disjoint (V : Set (E N)) p.cell) :
    currentVanishesOn p.act V := by
  intro α hs
  rw [p.eval]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport α from fun ha =>
    Set.disjoint_left.mp h (hs ha) hx),map_zero]

theorem recover : Spec.recover := by
  intro N k ι _ p i V hv hd
  have hn : ¬ currentVanishesOn (p i).act V := by
    intro h
    have e := local_mass (fun _ : Unit => p i) (fun _ => 1) (by simp) V
    simp only [Fintype.sum_unique,one_smul,Int.natAbs_one,Nat.cast_one,one_mul] at e
    exact ((p i).positive V hv).ne' (e.symm.trans (zero_mass_of_vanish h))
  unfold currentVanishesOn at hn
  push Not at hn
  obtain ⟨β,hβ,he⟩ := hn
  let c := ((p i).act β)⁻¹
  let α : Test N k := c • β
  have ha : tsupport α ⊆ (V : Set (E N)) :=
    (tsupport_smul_subset_right (fun _ => c) (⇑β)).trans hβ
  have h1 : (p i).act α = 1 := by
    rw [show α = c • β from rfl,map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ he
  refine ⟨α,ha,fun n => ?_⟩
  rw [sum_apply,Finset.sum_eq_single i,smul_apply,h1,zsmul_eq_mul,mul_one]
  · intro j _ hj
    rw [smul_apply,(p j).off (V := V) (hd j hj) α ha,smul_zero]
  · simp

theorem points : Spec.points := by
  intro N s n
  choose p hp using (fun x : ↥s => pointPiece x.val)
  have hd (i j : ↥s) (h : i ≠ j) : H (↑(0 : ℕ)) ((p i).cell ∩ (p j).cell) = 0 := by
    rw [hp,hp,disjoint_iff_inter_eq_empty.mp (disjoint_singleton.mpr (mt Subtype.ext h)),measure_empty]
  have e := mass p (fun i => n i.val) hd
  simp only [fun i => point_eq (p i) (hp i),hp,Nat.cast_zero,H_zero,Measure.count_singleton,
    mul_one] at e
  rw [s.sum_subtype (p := fun x => x ∈ s) (fun _ => Iff.rfl),
    s.sum_subtype (p := fun x => x ∈ s) (fun _ => Iff.rfl)]
  exact e

theorem overlap_zero {ι : Type} (p : ι → Piece N k) {D : Set (Set (E N))}
    (hc : IsPolytopeComplex D) (hd : ∀ i, (p i).cell ∈ D)
    (hi : Function.Injective (fun i => (p i).cell)) :
    ∀ i j, i ≠ j → H k ((p i).cell ∩ (p j).cell) = 0 :=
  fun i j hij => Refinement.overlap hc _ (hd i) _ (hd j) (fun e => hij (hi e)) (p i).dim (p j).dim

theorem support_sum {ι : Type} [Fintype ι] (p : ι → Piece N k) (n : ι → ℤ)
    (hd : ∀ i j, i ≠ j → H k ((p i).cell ∩ (p j).cell) = 0) :
    currentSupport (∑ i, n i • (p i).act) = ⋃ i ∈ {i | n i ≠ 0}, (p i).cell := by
  classical
  let S := ⋃ i ∈ {i | n i ≠ 0}, (p i).cell
  have hc : IsCompact S := (Set.toFinite _).isCompact_biUnion (fun i _ => (p i).compact)
  ext x
  constructor
  · intro hx
    by_contra h
    let V : Opens (E N) := ⟨Sᶜ,hc.isClosed.isOpen_compl⟩
    apply hx.2 V h
    intro α ha
    rw [sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : n i = 0
    · rw [hi,zero_smul]; rfl
    have ds : Disjoint (V : Set (E N)) (p i).cell :=
      Set.disjoint_left.mpr fun y hy hy' => hy (mem_iUnion₂.mpr ⟨i,hi,hy'⟩)
    rw [smul_apply,(p i).off (V := V) ds α ha,smul_zero]
  intro h
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp h
  change n i ≠ 0 at hi
  refine ⟨trivial,fun V hv hz => ?_⟩
  have e := zero_mass_of_vanish hz
  rw [local_mass p n hd] at e
  have hp : 0 < ((n i).natAbs : ℝ≥0∞) := by exact_mod_cast Int.natAbs_pos.mpr hi
  have hpos := ENNReal.mul_pos hp.ne' ((p i).positive V ⟨x,hv,hx⟩).ne'
  exact (hpos.trans_le (Finset.single_le_sum (f := fun j =>
    ((n j).natAbs : ℝ≥0∞) * H k ((V : Set (E N)) ∩ (p j).cell))
    (fun _ _ => bot_le) (Finset.mem_univ i))).ne' e

theorem decompose {T : Chain N k} (ht : T ∈ polyhedralIn K k) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → Piece N k) (n : ι → ℤ),
      (∀ i, (p i).cell ⊆ K) ∧ (∀ i j, i ≠ j → H k ((p i).cell ∩ (p j).cell) = 0) ∧
      T = ∑ i, n i • (p i).act := by
  obtain ⟨D,s,p,n,hc,_,hs,he⟩ := refinement ht
  refine ⟨↥s,inferInstance,p,n,fun i => ?_,overlap_zero p hc ?_ ?_,he⟩
  · rw [(hs i).2.2.2]; exact (hs i).2.2.1
  · intro i; rw [(hs i).2.2.2]; exact (hs i).1
  intro i j hij
  exact Subtype.ext ((hs i).2.2.2.symm.trans (hij.trans (hs j).2.2.2))

/-- The support is a finite union of the closed cells with nonzero coefficient.
Consequently even the ambient set in the membership test can be arbitrary. -/
theorem support_any {m : ℤ} (T : PolyhedralChain N m) :
    IsCompact (currentSupport T.val) ∧ polyhedralMass T < ∞ ∧
    ∀ K : Set (E N), T.val ∈ polyhedralIn K m ↔ currentSupport T.val ⊆ K := by
  cases m with
  | negSucc l =>
    have : Subsingleton (Current (⊤ : Opens (E N)) (Int.negSucc l)) :=
      current_outside (Or.inl (by omega))
    unfold polyhedralMass
    rw [Subsingleton.elim T.val 0]
    have hs : currentSupport (0 : Current (⊤ : Opens (E N)) (Int.negSucc l)) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => h.2 ⊤ trivial (fun _ _ => rfl)
    rw [hs]
    refine ⟨isCompact_empty,?_,fun K => iff_of_true (zero_mem _) (empty_subset _)⟩
    have he : currentMass (0 : Current (⊤ : Opens (E N)) (Int.negSucc l)) = 0 :=
      zero_mass_of_vanish (fun _ _ => rfl)
    rw [he]; exact ENNReal.zero_lt_top
  | ofNat k =>
    obtain ⟨ι,fi,p,n,_,hd,he⟩ := decompose (k := k) T.property
    constructor
    · rw [he,support_sum p n hd]
      exact (Set.toFinite _).isCompact_biUnion fun i _ => (p i).compact
    constructor
    · unfold polyhedralMass
      rw [he,mass p n hd]
      exact ENNReal.sum_lt_top.mpr fun i _ =>
        ENNReal.mul_lt_top (by simp) (fullPolytope_measure_lt_top _ (p i).full)
    intro K
    constructor
    · intro h
      obtain ⟨ι',fi',q,m,hs,hd',he'⟩ := decompose (k := k) h
      rw [he',support_sum q m hd']
      exact iUnion₂_subset fun i _ => hs i
    rw [he,support_sum p n hd]
    intro h
    apply AddSubgroup.sum_mem
    intro i _
    by_cases hi : n i = 0
    · rw [hi,zero_smul]; exact zero_mem _
    exact AddSubgroup.zsmul_mem _ ((p i).mem fun _ hx => h (mem_iUnion₂.mpr ⟨i,hi,hx⟩)) _

theorem support : Spec.support := by
  intro N m T
  obtain ⟨hc,hf,hs⟩ := support_any T
  exact ⟨hc,hf,fun K _ => hs K⟩

theorem isolated : Spec.isolated := by
  intro N k ι _ p D hc hd hi i
  let B := ⋃ j ∈ {j | j ≠ i}, (p j).cell
  have hb : IsCompact B := (Set.toFinite _).isCompact_biUnion fun j _ => (p j).compact
  have h := hc.2.1 _ (hd i)
  obtain ⟨x,hx⟩ := relativeInterior_nonempty _ h.1.1.convex h.2
  refine ⟨⟨Bᶜ,hb.isClosed.isOpen_compl⟩,⟨x,?_,hx⟩,?_⟩
  · intro hx'
    obtain ⟨j,hj,hjx⟩ := mem_iUnion₂.mp hx'
    have hf : IsFace (p i).cell (p i).cell := ⟨h.1.1.convex,IsExtreme.rfl⟩
    have hs := hf.subset_of_intrinsicInterior_mem (Pulling.meet hc (hd i) (hd j)) hx
      ⟨intrinsicInterior_subset hx,hjx⟩
    have hji := (hs.trans inter_subset_right : (p i).cell ⊆ (p j).cell)
    have face := Pulling.meet hc (hd j) (hd i)
    rw [inter_eq_self_of_subset_right hji] at face
    have lt := face.dim_lt (hc.2.1 _ (hd j)).1.1.convex h.2 (fun e => hj (hi e.symm))
    rw [(p i).dim,(p j).dim] at lt
    exact lt_irrefl _ lt
  intro j hj
  exact Set.disjoint_left.mpr fun y hy hy' => hy (mem_iUnion₂.mpr ⟨j,hj,hy'⟩)

/-- On a common complex, choose a single smooth test independent of the
multiplicities for each cell. -/
theorem coefficient {ι : Type} [Fintype ι] (p : ι → Piece N k) {D : Set (Set (E N))}
    (hc : IsPolytopeComplex D) (hd : ∀ i, (p i).cell ∈ D)
    (hi : Function.Injective (fun i => (p i).cell)) (i : ι) :
    ∃ α : Test N k, (∀ j, j ≠ i → Disjoint (tsupport α) (p j).cell) ∧
      ∀ n : ι → ℤ, (∑ j, n j • (p j).act : Chain N k) α = n i := by
  obtain ⟨V,⟨x,hx,hx'⟩,hv⟩ := isolated p hc hd hi i
  obtain ⟨α,ha,e⟩ := recover p i V ⟨x,hx,intrinsicInterior_subset hx'⟩ hv
  exact ⟨α,fun j hj => (hv j hj).mono_left ha,e⟩

end A056.PolyhedralOperations
