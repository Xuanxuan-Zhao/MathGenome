import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_PLATEAU
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_COMPACTNESS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_FLAT_PROPERTIES
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PolyhedralOperations
import Mathlib.Order.Preorder.Finite

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_COMPACTNESS
noncomputable section
open Set TopologicalSpace A056.Geometry
open scoped ENNReal
namespace A056.Flat

theorem plateau_conditional (compact : Spec.compactness) : Spec.plateau := by
  refine ⟨metricLaws, boundaryClosed, ?_⟩
  intro N m K _ _ hk _ B hB hfin hex
  obtain ⟨A₀,h₀,hf,e⟩ := hex
  obtain ⟨_,_,hc⟩ := compact
  obtain ⟨T,ht⟩ := hc N
  -- On the closed boundary fiber the second term of normal mass is constant.
  let b := mass A₀ + mass B
  have hb : b ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hf.ne,hfin.ne⟩
  let S := {A : Chain N m | A ∈ inSet K m ∧ 0 ≤ b.toReal ∧ normalMass A ≤ ENNReal.ofReal b.toReal}
  let D := S ∩ {A | boundary A = B}
  have hd : IsCompact D := ((ht m).2.1 K hk b.toReal).inter_right
    (isClosed_eq boundary_lipschitz.continuous continuous_const)
  have mem (C : Chain N m) (h : C ∈ inSet K m) (he : boundary C = B)
      (hle : mass C ≤ mass A₀) : C ∈ D := by
    refine ⟨⟨h, ENNReal.toReal_nonneg, ?_⟩,he⟩
    rw [normalMass,he,ENNReal.ofReal_toReal hb]
    exact add_le_add hle le_rfl
  have hm := mem A₀ h₀ e le_rfl
  obtain ⟨A,ha,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨A₀,hm⟩ hd
    (mass_lsc.lowerSemicontinuousOn D)
  rw [isMinOn_iff] at hmin
  have bound := hmin A₀ hm
  refine ⟨A,ha.1.1,bound.trans_lt hf,ha.2,?_⟩
  intro C _ hC
  by_cases le : mass C ≤ mass A₀
  · obtain ⟨_,_,boxes'⟩ := boxes
    obtain ⟨a,b',_,_,_,_,_,_,P,F,he,hr⟩ := boxes' hk
    have eq : boundary (F m C) = B := by
      rw [((he m).2.2 C).1,hC,((hr _).2.2 B hB).1]
    have hl : mass (F m C) ≤ mass C := by simpa using ((he m).2.2 C).2.1
    exact (hmin _ (mem _ ((hr m).2.1 C) eq (hl.trans le))).trans hl
  exact bound.trans (le_of_not_ge le)

namespace Plateau
open PolyhedralOperations
variable {N k : ℕ} {K : Set (E N)}
private abbrev Cur (N k : ℕ) := Current (⊤ : Opens (E N)) (k : ℤ)

private def transport {i j : ℤ} (e : i = j) :
    Current (⊤ : Opens (E N)) i →+ Current (⊤ : Opens (E N)) j where
  toFun T := e ▸ T
  map_zero' := by subst j; rfl
  map_add' := by subst j; intros; rfl

private def bd (N k : ℕ) : Cur N (k+1) →+ Cur N k :=
  (transport (add_sub_cancel_right (k : ℤ) 1)).comp
    (⟨⟨currentBoundary,rfl⟩,fun _ _ => rfl⟩ :
      Cur N (k+1) →+ Current (⊤ : Opens (E N)) ((k : ℤ)+1-1))

private lemma faces (v : Fin (k+2) → E N) :
    bd N k (orderedSimplex v) =
      ∑ i : Fin (k+2), (-1 : ℤ)^i.val • orderedSimplex (i.removeNth v) :=
  SimplexStokes.boundary_current v

private def cone (a : E N) (v : Fin (k+1) → E N) : Cur N (k+1) :=
  orderedSimplex (Fin.cons a v)

private lemma cone_mem (h : Convex ℝ K) {a : E N} (ha : a ∈ K)
    {v : Fin (k+1) → E N} (hv : range v ⊆ K) :
    cone a v ∈ polyhedralIn K ↑(k+1 : ℕ) := by
  apply simplex_mem
  apply convexHull_min _ h
  rintro _ ⟨i,rfl⟩
  cases i using Fin.cases with
  | zero => simpa using ha
  | succ i => simpa using hv (mem_range_self i)

-- Stokes holds even if the apex lies in the affine span of the base.
private lemma cone_faces (a : E N) (v : Fin (k+2) → E N) :
    bd N (k+1) (cone a v) = orderedSimplex v -
      ∑ i : Fin (k+2), (-1 : ℤ)^i.val • cone a (i.removeNth v) := by
  have del (i : Fin (k+2)) :
      i.succ.removeNth (Fin.cons (α := fun _ => E N) a v) = Fin.cons (α := fun _ => E N) a (i.removeNth v) := by
    funext j
    cases j using Fin.cases <;> simp [Fin.removeNth]
  unfold cone
  rw [faces,Fin.sum_univ_succ]
  simp [del,pow_succ,Finset.sum_neg_distrib,sub_eq_add_neg]

private lemma edgeLI {v : Fin (k+1) → E N} (hv : AffineIndependent ℝ v) :
    LinearIndependent ℝ (simplexEdges v) := by
  let g : Fin k → {i : Fin (k+1) // i ≠ 0} := fun i => ⟨i.succ,Fin.succ_ne_zero _⟩
  exact ((affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hv).comp g
    (fun i j h => Fin.succ_injective k (congrArg Subtype.val h))

section
-- Use one total order for every cell so deletion preserves the order on shared faces.
variable [ord : LinearOrder (E N)]
local instance : PartialOrder (E N) := ord.toPartialOrder
local instance : Preorder (E N) := ord.toPreorder

private lemma sorted (p : Piece N k) (hs : IsSimplex p.cell) :
    ∃ v : Fin (k+1) → E N, StrictMono v ∧ AffineIndependent ℝ v ∧
      convexHull ℝ (range v) = p.cell ∧ ∃ z : ℤ, p.act = z • orderedSimplex v := by
  classical
  obtain ⟨B,hb,hn,hi,he⟩ := hs
  have d := p.dim
  let := hb.fintype
  have := hn.to_subtype
  have hc := hi.finrank_vectorSpan_add_one
  rw [Subtype.range_coe] at hc
  rw [he,affineDim,affineSpan_convexHull,direction_affineSpan] at d
  rw [d] at hc
  have card : hb.toFinset.card = k+1 := by simpa using hc.symm
  let v := hb.toFinset.orderEmbOfFin card
  have hr : range v = B := (Finset.range_orderEmbOfFin _ card).trans hb.coe_toFinset
  have hv : AffineIndependent ℝ v := (affineIndepOn_id_range_iff v.injective).mp
    (by rw [hr]; exact hi)
  have eq : convexHull ℝ (range v) = p.cell := by rw [hr,he]
  refine ⟨v,v.strictMono,hv,eq,?_⟩
  obtain ⟨f,P,hp,hf,hsg⟩ := SimplexStokes.identification v (edgeLI hv)
  rcases orientation p ⟨f,P,hp⟩ (hf.trans eq).symm with e|e <;>
    rcases hsg with g|g <;> rw [e,g]
  · exact ⟨1, by simp [Piece.act]⟩
  · exact ⟨-1, by simp [Piece.act]⟩
  · exact ⟨-1, by simp [Piece.act]⟩
  · exact ⟨1, by simp [Piece.act]⟩

omit ord in
private lemma extreme_range {v : Fin (k+1) → E N} (hv : AffineIndependent ℝ v) :
    (convexHull ℝ (range v)).extremePoints ℝ = range v := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  intro x hx
  have hf := Pulling.simplex_face (finite_range v) hv.affineIndepOn_id (singleton_subset_iff.mpr hx)
  rw [convexHull_singleton] at hf
  exact isExtreme_singleton.mp hf.2

private lemma independent_faces {ι : Type} [Fintype ι] (v : ι → Fin (k+1) → E N)
    (hi : Function.Injective v) (hs : ∀ i, StrictMono (v i))
    (ha : ∀ i, AffineIndependent ℝ (v i)) {D : Set (Set (E N))}
    (hc : IsPolytopeComplex D) (hd : ∀ i, convexHull ℝ (range (v i)) ∈ D)
    (n : ι → ℤ) (hz : ∑ i, n i • orderedSimplex (v i) = 0) : ∀ i, n i = 0 := by
  classical
  have pieces (i : ι) : ∃ p : Piece N k, p.cell = convexHull ℝ (range (v i)) ∧
      ∃ z : ℤ, z ≠ 0 ∧ orderedSimplex (v i) = z • p.act := by
    obtain ⟨f,P,hp,e,g⟩ := SimplexStokes.identification _ (edgeLI (ha i))
    refine ⟨⟨f,P,hp⟩,e,?_⟩
    rcases g with h|h
    · exact ⟨1,one_ne_zero,by simp [h,Piece.act]⟩
    · exact ⟨-1,by decide,by simp [h,Piece.act]⟩
  choose p hp z hn he using pieces
  have inj : Function.Injective (fun i => (p i).cell) := by
    intro i j h
    dsimp only at h
    rw [hp,hp] at h
    have h' := congrArg (fun S : Set (E N) => S.extremePoints ℝ) h
    rw [extreme_range (ha i),extreme_range (ha j)] at h'
    have e : OrderEmbedding.ofStrictMono _ (hs i) = OrderEmbedding.ofStrictMono _ (hs j) :=
      OrderEmbedding.range_eq_iff.mp h'
    exact hi (funext fun b => DFunLike.congr_fun e b)
  intro i
  obtain ⟨α,_,e⟩ := coefficient p hc (fun j => (hp j).symm ▸ hd j) inj i
  simp_rw [he,smul_smul] at hz
  have h := e (fun j => n j * z j)
  rw [hz,zero_apply] at h
  exact (mul_eq_zero.mp (show n i * z i = 0 by exact_mod_cast h.symm)).resolve_right (hn i)

private lemma cancel {ι : Type} [Fintype ι] (v : ι → Fin (k+2) → E N)
    (hs : ∀ i, StrictMono (v i)) (ha : ∀ i, AffineIndependent ℝ (v i))
    {D : Set (Set (E N))} (hc : IsPolytopeComplex D)
    (hd : ∀ i, convexHull ℝ (range (v i)) ∈ D)
    (n : ι → ℤ) (hz : bd N k (∑ i, n i • orderedSimplex (v i)) = 0) (a : E N) :
    bd N (k+1) (∑ i, n i • cone a (v i)) = ∑ i, n i • orderedSimplex (v i) := by
  classical
  let w : ι × Fin (k+2) → Fin (k+1) → E N := fun t => t.2.removeNth (v t.1)
  let J := ↥(range w)
  let u : J → Fin (k+1) → E N := Subtype.val
  let j : ι → Fin (k+2) → J := fun i l => ⟨w (i,l),mem_range_self _⟩
  let : Fintype J := (finite_range w).fintype
  have mono : ∀ t, StrictMono (u t) := by
    rintro ⟨_,⟨⟨i,l⟩,rfl⟩⟩
    exact (hs i).comp (Fin.strictMono_succAbove l)
  have indep : ∀ t, AffineIndependent ℝ (u t) := by
    rintro ⟨_,⟨⟨i,l⟩,rfl⟩⟩
    exact (ha i).comp_embedding (Fin.succAboveOrderEmb l).toEmbedding
  have cell : ∀ t, convexHull ℝ (range (u t)) ∈ D := by
    rintro ⟨_,⟨⟨i,l⟩,rfl⟩⟩
    apply hc.2.2.1 _ (hd i)
    · apply Pulling.simplex_face (finite_range _) (ha i).affineIndepOn_id
      rintro _ ⟨b,rfl⟩
      exact ⟨l.succAbove b,rfl⟩
    · exact convexHull_nonempty_iff.mpr (range_nonempty _)
  -- Group all occurrences of each ordered face before coning. Coefficient recovery
  -- on the complex forces each grouped coefficient to vanish.
  let c : J → ℤ := ∑ i, n i • ∑ l : Fin (k+2), Pi.single (j i l) ((-1 : ℤ)^l.val)
  have zero : Fintype.linearCombination ℤ (fun t => orderedSimplex (u t)) c = 0 := by
    simp only [c,map_sum,map_zsmul,Fintype.linearCombination_apply_single]
    simp only [map_sum,map_zsmul,faces] at hz
    exact hz
  have ec : c = 0 := funext (independent_faces u Subtype.val_injective mono indep hc cell c zero)
  have h : Fintype.linearCombination ℤ (fun t => cone a (u t)) c = 0 := by rw [ec,map_zero]
  simp only [c,map_sum,map_zsmul,Fintype.linearCombination_apply_single] at h
  simp only [map_sum,map_zsmul,cone_faces,smul_sub,Finset.sum_sub_distrib]
  exact sub_eq_self.mpr h
end

private lemma positive_fill (B : Cur N (k+1)) (hb : B ∈ polyhedralIn K ↑(k+1 : ℕ))
    (hz : currentBoundary B = 0) (h : Convex ℝ K) (a : E N) (ha : a ∈ K) :
    ∃ T : Cur N (k+2), T ∈ polyhedralIn K ↑(k+2 : ℕ) ∧
      T ∈ polyhedralIn univ ↑(k+2 : ℕ) ∧ bd N (k+1) T = B := by
  classical
  let : LinearOrder (E N) := linearOrderOfSTO WellOrderingRel
  obtain ⟨D,s,p,n,hc,_,hp,e⟩ := refinement hb
  have hs (i : ↥s) : IsSimplex (p i).cell := by rw [(hp i).2.2.2]; exact (hp i).2.1
  choose v hm hi he z hz' using fun i => sorted (p i) (hs i)
  let m := fun i => n i * z i
  have eq : B = ∑ i, m i • orderedSimplex (v i) := by
    rw [e]
    simp_rw [hz',smul_smul]
    rfl
  have cycle : bd N k B = 0 := by
    change transport (add_sub_cancel_right (k : ℤ) 1) (currentBoundary B) = 0
    rw [hz,map_zero]
  rw [eq] at cycle
  have hd (i) : convexHull ℝ (range (v i)) ∈ D := by rw [he,(hp i).2.2.2]; exact (hp i).1
  refine ⟨_,?_,?_,(cancel v hm hi hc hd m cycle a).trans eq.symm⟩
  · apply AddSubgroup.sum_mem
    intro i _
    apply AddSubgroup.zsmul_mem
    apply cone_mem h ha
    apply (subset_convexHull ℝ _).trans
    rw [he,(hp i).2.2.2]
    exact (hp i).2.2.1
  · apply AddSubgroup.sum_mem
    intro i _
    exact AddSubgroup.zsmul_mem _ (cone_mem convex_univ (mem_univ a) (subset_univ _)) _

private lemma edge (a x : E N) :
    bd N 0 (cone a (fun _ : Fin 1 => x)) = pointCurrent x - pointCurrent a := by
  unfold cone
  rw [faces,Fin.sum_univ_two,(SimplexStokes.point _).1,(SimplexStokes.point _).1]
  simp [Fin.removeNth,sub_eq_add_neg]

-- Each oriented edge contributes the same negative apex, weighted by its coefficient.
private lemma zero_fill (s : Finset (E N)) (n : E N → ℤ) (hs : ∀ x ∈ s, x ∈ K)
    (hn : ∑ x ∈ s, n x = 0) (h : Convex ℝ K) (a : E N) (ha : a ∈ K) :
    ∃ T : Cur N 1, T ∈ polyhedralIn K 1 ∧ T ∈ polyhedralIn univ 1 ∧
      bd N 0 T = ∑ x ∈ s, n x • pointCurrent x := by
  refine ⟨∑ x ∈ s, n x • cone a (fun _ : Fin 1 => x),?_,?_,?_⟩
  · apply AddSubgroup.sum_mem
    intro x hx
    apply AddSubgroup.zsmul_mem
    apply cone_mem h ha
    rintro _ ⟨i,rfl⟩
    exact hs x hx
  · apply AddSubgroup.sum_mem
    intro x hx
    exact AddSubgroup.zsmul_mem _ (cone_mem convex_univ (mem_univ a) (subset_univ _)) _
  · simp only [map_sum,map_zsmul,edge,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hn,
      zero_smul,sub_zero]

private lemma box_convex (hk : IsChainBox K) : Convex ℝ K := by
  obtain ⟨l,u,_,rfl⟩ := hk
  intro x hx y hy a b ha hb hab i
  exact convex_Icc (l i) (u i) (hx i) (hy i) ha hb hab

private lemma inside {m : ℤ} (P : PolyhedralChain N m) (h : P.val ∈ polyhedralIn K m) :
    embed P ∈ inSet K m :=
  subset_closure (AddSubgroup.subset_closure (show ∃ Q : PolyhedralChain N m,
    Q.val ∈ polyhedralIn K m ∧ embed Q = embed P from ⟨P,h,rfl⟩))

private lemma move {i j : ℤ} (e : i = j) (P : PolyhedralChain N i)
    (B : PolyhedralChain N j) (hb : B.val ∈ polyhedralIn K j)
    (he : transport e P.val = B.val) :
    P = (e.symm ▸ B : PolyhedralChain N i) ∧ P.val ∈ polyhedralIn K i := by
  subst j
  have h : P = B := Subtype.ext he
  exact ⟨h,h.symm ▸ hb⟩

end Plateau
open Plateau

theorem polyhedralPlateau_conditional (compact : Spec.compactness) : Spec.polyhedralPlateau := by
  refine ⟨metricLaws,boundaryClosed,?_⟩
  intro N k K hk box hint B hb hz aug
  obtain ⟨a,ha⟩ := hint
  have h := box_convex box
  have fill : ∃ T : Cur N (k+1), T ∈ polyhedralIn K ↑(k+1 : ℕ) ∧
      T ∈ polyhedralIn univ ↑(k+1 : ℕ) ∧ bd N k T = B.val := by
    cases k with
    | succ l => exact positive_fill B.val hb hz h a (interior_subset ha)
    | zero =>
      obtain ⟨s,n,hs,e,hn⟩ := aug rfl
      obtain ⟨T,hk',hu,ht⟩ := zero_fill s n hs hn h a (interior_subset ha)
      exact ⟨T,hk',hu,ht.trans e.symm⟩
  obtain ⟨T,ht,hu,he⟩ := fill
  let P : PolyhedralChain N ((k : ℤ)+1) := ⟨T,hu⟩
  obtain ⟨eq,mem⟩ := move (add_sub_cancel_right (k : ℤ) 1)
    (polyBoundary N _ P) B hb he
  rw [← eq]
  obtain ⟨_,_,minimize⟩ := plateau_conditional compact
  apply minimize (by omega) (by omega) box ⟨a,ha⟩ _ (inside _ mem)
  · rw [mass_embed]; exact IntegerFlatMetric.mass_finite _
  · refine ⟨embed P,inside P ht,?_,boundary_embed P⟩
    rw [mass_embed]
    exact IntegerFlatMetric.mass_finite _

end A056.Flat

theorem _root_.«A056».«Flat».«plateau» : _root_.«A056».«Flat».«Spec».«plateau» :=
  @_root_.«A056».«Flat».«plateau_conditional» (@_root_.«A056».«Flat».«compactness»)
theorem _root_.«A056».«Flat».«polyhedralPlateau» : _root_.«A056».«Flat».«Spec».«polyhedralPlateau» :=
  @_root_.«A056».«Flat».«polyhedralPlateau_conditional» (@_root_.«A056».«Flat».«compactness»)
