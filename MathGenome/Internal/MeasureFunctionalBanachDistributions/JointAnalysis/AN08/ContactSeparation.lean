import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.ContactSeparation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.Bodies
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.HullCompact
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.LocallyConvex.WithSeminorms

noncomputable section
namespace JointAnalysis.AN08.John
open Matrix
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
open Specs.JointAnalysis.AN08.John (contactCone)

variable {n : ℕ} [NeZero n] {K : Set (Space n)}
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private def rankOne (u : Space n) : Mat n := vecMulVec (fun i => u i) (fun i => u i)
private abbrev U (K : Set (Space n)) := polar K ∩ frontier (ball n)

private theorem trace_rankOne {u : Space n} (hu : u ∈ U K) : (rankOne u).trace = 1 := by
  have h := hu.2
  change u ∈ frontier (Metric.closedBall (0 : Space n) 1) at h
  rw [frontier_closedBall _ one_ne_zero, Metric.mem_sphere, dist_zero_right] at h
  rw [rankOne, trace_vecMulVec]
  have e := real_inner_self_eq_norm_sq u
  rw [EuclideanSpace.inner_eq_star_dotProduct, h, one_pow, star_trivial] at e
  exact e

private theorem compact_gen (K : Set (Space n)) : IsCompact (rankOne '' U K) := by
  have hp : IsClosed (polar K) := by
    change IsClosed {v : Space n | ∀ x ∈ K, |⟪v, x⟫| ≤ 1}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.inner continuous_const).abs continuous_const
  have hb : IsCompact (frontier (ball n)) := by
    change IsCompact (frontier (Metric.closedBall (0 : Space n) 1))
    rw [frontier_closedBall _ one_ne_zero]
    exact isCompact_sphere _ _
  apply (hb.inter_left hp).image
  apply continuous_matrix
  intro i j
  change Continuous (fun x : Space n => x i * x j)
  fun_prop

private theorem zero_mem (K : Set (Space n)) : 0 ∈ contactCone K :=
  ⟨Empty, inferInstance, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, by simp⟩

private theorem gen_mem {u : Space n} (hu : u ∈ U K) : rankOne u ∈ contactCone K :=
  ⟨Unit, inferInstance, fun _ => u, fun _ => 1, fun _ => hu, fun _ => zero_le_one,
    by simp [rankOne]⟩

private theorem scale_mem {A : Mat n} (h : A ∈ contactCone K) {t : ℝ} (ht : 0 ≤ t) :
    t • A ∈ contactCone K := by
  obtain ⟨ι, inst, u, c, hu, hc, rfl⟩ := h
  refine ⟨ι, inst, u, fun i => t * c i, hu, fun i => mul_nonneg ht (hc i), ?_⟩
  simp only [Finset.smul_sum, smul_smul]

private theorem convex_cone (K : Set (Space n)) : Convex ℝ (contactCone K) := by
  intro A hA B hB a b ha hb _
  obtain ⟨ι, _, u, c, hu, hc, e⟩ := scale_mem hA ha
  obtain ⟨κ, _, v, d, hv, hd, f⟩ := scale_mem hB hb
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim u v, Sum.elim c d, ?_, ?_, ?_⟩
  · exact Sum.rec hu hv
  · exact Sum.rec hc hd
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) e f

theorem contactCone_closed (_hK : IsSymmetricBody K) (_hB : ball n ⊆ K) :
    IsClosed (contactCone K) := by
  let C := convexHull ℝ (rankOne '' U K)
  have hc : IsCompact C := isCompact_convexHull (compact_gen K)
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let D : Set (Mat n × C) := {p | 0 ≤ p.1.trace ∧ p.1.trace • p.2.val = p.1}
  have hd : IsClosed D :=
    (isClosed_le continuous_const continuous_fst.matrix_trace).inter
      (isClosed_eq (continuous_fst.matrix_trace.smul
        (continuous_subtype_val.comp continuous_snd)) continuous_fst)
  have eq : contactCone K = {0} ∪ Prod.fst '' D := by
    ext A
    constructor
    · rintro ⟨ι, inst, u, c, hu, hc', rfl⟩
      let A := ∑ i, c i • rankOne (u i)
      change A ∈ _
      have tr : A.trace = ∑ i, c i := by
        unfold A
        rw [trace_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [trace_smul, trace_rankOne (hu i), smul_eq_mul, mul_one]
      have ht : 0 ≤ A.trace := tr.symm ▸ Finset.sum_nonneg fun i _ => hc' i
      rcases ht.eq_or_lt with he | hp
      · left
        have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (fun i _ => hc' i)).mp (tr.symm.trans he.symm)
        exact Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_smul]
      right
      have hm : A.trace⁻¹ • A ∈ C := by
        change A.trace⁻¹ • (∑ i, c i • rankOne (u i)) ∈ C
        rw [Finset.smul_sum]
        simp only [smul_smul]
        apply (convex_convexHull ℝ _).sum_mem (fun i _ => mul_nonneg (inv_nonneg.mpr ht) (hc' i))
        · rw [← Finset.mul_sum, ← tr, inv_mul_cancel₀ hp.ne']
        · exact fun i _ => subset_convexHull ℝ _ ⟨u i, hu i, rfl⟩
      exact ⟨(A, ⟨_, hm⟩), ⟨ht, smul_inv_smul₀ hp.ne' A⟩, rfl⟩
    · rintro (rfl | ⟨⟨A, y⟩, ⟨ht, he⟩, rfl⟩)
      · exact zero_mem K
      · have sub : C ⊆ contactCone K := convexHull_min
          (by rintro _ ⟨u, hu, rfl⟩; exact gen_mem hu) (convex_cone K)
        exact he ▸ scale_mem (sub y.property) ht
  rw [eq]
  exact isClosed_singleton.union (isClosedMap_fst_of_compactSpace _ hd)

omit [NeZero n] in
private theorem represent (f : Mat n →L[ℝ] ℝ) :
    ∃ B : Mat n, ∀ A : Mat n, f A = (A * B).trace := by
  refine ⟨Matrix.of fun i j => f (single j i 1), fun A => ?_⟩
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [map_sum, trace, diag_apply, Matrix.mul_apply, of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

omit [NeZero n] in
private theorem eval_rank (u : Space n) (B : Mat n) :
    (rankOne u * B).trace = (fun i => u i) ⬝ᵥ (B *ᵥ fun i => u i) := by
  rw [trace_mul_comm, rankOne, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

theorem contactSeparation (hK : IsSymmetricBody K) (hB : ball n ⊆ K)
    (ho : 1 ∉ contactCone K) :
    ∃ H : Mat n, H.IsSymm ∧ 0 < H.trace ∧
      ∀ u ∈ polar K ∩ frontier (ball n), (fun i => u i) ⬝ᵥ (H *ᵥ fun i => u i) < 0 := by
  let : LocallyConvexSpace ℝ (Mat n) := NormedSpace.toLocallyConvexSpace
  obtain ⟨f, r, hr, h1⟩ := geometric_hahn_banach_closed_point
    (convex_cone K) (contactCone_closed hK hB) ho
  have hr0 : 0 < r := by simpa using hr 0 (zero_mem K)
  have hf : ∀ u ∈ U K, f (rankOne u) ≤ 0 := by
    intro u hu
    by_contra! h
    have hlt := hr _ (scale_mem (gen_mem hu) (div_nonneg hr0.le h.le))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne'] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨B, he⟩ := represent f
  have ht : 0 < B.trace := by
    have h := hr0.trans h1
    rwa [he, Matrix.one_mul] at h
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let t := B.trace / (n : ℝ)
  have tp : 0 < t := div_pos ht hn
  refine ⟨B + Bᵀ - t • (1 : Mat n), ?_, ?_, ?_⟩
  · unfold IsSymm
    simp [add_comm]
  · rw [trace_sub, trace_add, trace_transpose, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul, show t * n = B.trace from div_mul_cancel₀ _ hn.ne']
    linarith
  intro u hu
  have h := hf u hu
  rw [he, eval_rank] at h
  rw [← eval_rank, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    trace_sub, trace_add, trace_smul, trace_rankOne hu, smul_eq_mul, mul_one,
    eval_rank, eval_rank, mulVec_transpose]
  rw [dotProduct_comm _ (_ ᵥ* B), ← dotProduct_mulVec]
  linarith

end JointAnalysis.AN08.John
