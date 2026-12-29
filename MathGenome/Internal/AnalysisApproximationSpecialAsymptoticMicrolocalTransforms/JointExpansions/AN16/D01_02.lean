import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D01_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.CircleAverage
import Mathlib.Algebra.Polynomial.Roots

noncomputable section
open MeasureTheory AN06.Fourier Polynomial
open scoped InnerProductSpace
namespace JointExpansions.AN16.Geodesic
variable {n : ℕ}

lemma perpendicular (hn : 2 ≤ n) (k : Frequency n) :
    ∃ v : Frequency n, Primitive v ∧ ∑ i, k i * v i = 0 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have aux : ∃ a b : ℤ, Int.gcd a b = 1 ∧ k i * b = k j * a := by
    by_cases h : Int.gcd (k i) (k j) = 0
    · exact ⟨1, 0, by decide, by simp [(Int.gcd_eq_zero_iff.mp h).2]⟩
    obtain ⟨g,a,b,_,hab,hi,hj⟩ := Int.exists_gcd_one' (Nat.pos_of_ne_zero h)
    exact ⟨a,b,hab,by rw [hi,hj]; ring⟩
  obtain ⟨a,b,hab,he⟩ := aux
  let v : Frequency n := fun l => (if l = i then b else 0) + (if l = j then -a else 0)
  refine ⟨v, ?_, ?_⟩
  · unfold Primitive
    apply Nat.eq_one_of_dvd_one
    rw [← hab]
    apply Nat.dvd_gcd
    · simpa [v, hij.symm] using Finset.gcd_dvd (s := Finset.univ)
        (f := fun l => (v l).natAbs) (Finset.mem_univ j)
    · simpa [v, hij] using Finset.gcd_dvd (s := Finset.univ)
        (f := fun l => (v l).natAbs) (Finset.mem_univ i)
  · simp [v, mul_add, Finset.sum_add_distrib, mul_ite, he]

lemma avoid (hn : 2 ≤ n) (V : Set (Frequency n)) (hV : V.Finite)
    (hp : ∀ v ∈ V, Primitive v) :
    ∃ k : ℕ → Frequency n, Function.Injective k ∧
      ∀ m, ∀ v ∈ V, ∑ i, k m i * v i ≠ 0 := by
  classical
  let p (v : Frequency n) : Polynomial ℤ :=
    ∑ i, C (v i) * Polynomial.X ^ i.val
  have hnz (v) (hv : v ∈ V) : p v ≠ 0 := by
    intro h
    have hz (j : Fin n) : v j = 0 := by
      have hc := congrArg (fun q : Polynomial ℤ => q.coeff j.val) h
      simpa [p, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using hc
    have hh := hp v hv
    unfold Primitive at hh
    rw [Finset.gcd_eq_zero_iff.mpr (by simp [hz])] at hh
    contradiction
  have hf : (⋃ v ∈ V, {x | IsRoot (p v) x}).Finite :=
    hV.biUnion fun v hv => finite_setOfPred_isRoot (hnz v hv)
  let e := hf.infinite_compl.natEmbedding
  refine ⟨fun m i => (e m).val ^ i.val, ?_, ?_⟩
  · intro a b h
    apply e.injective
    apply Subtype.ext
    simpa using congrFun h (⟨1, by omega⟩ : Fin n)
  · intro m v hv h
    apply (e m).property
    refine Set.mem_iUnion₂.mpr ⟨v,hv,?_⟩
    change eval (e m).val (p v) = 0
    rw [← h]
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma coeff_ext (f g : H n)
    (h : ∀ k, coefficient period n f k = coefficient period n g k) : f = g := by
  have hs := hasSum_torusFourierSeries period n f
  simp_rw [h] at hs
  exact hs.unique (hasSum_torusFourierSeries period n g)

theorem torus : Expected.torus := by
  intro n hn
  refine ⟨avg, ?_, ?_, ?_, ?_⟩
  · intro v _
    refine ⟨interval v, ?_⟩
    intro f
    let S := Submodule.span ℂ (modeL2 period n ''
      {k : Frequency n | ∑ i, k i * v i = 0})
    constructor
    · have hs := hasSum_torusFourierSeries period n (avg v f)
      apply S.isClosed_topologicalClosure.mem_of_tendsto hs
      refine Filter.Eventually.of_forall fun s => S.le_topologicalClosure (S.sum_mem ?_)
      intro k _
      rw [diagonal]
      split
      next h => exact S.smul_mem _ (Submodule.subset_span ⟨k,h,rfl⟩)
      next => simp
    · rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k,hk,rfl⟩ := hx
        change ∑ i, k i * v i = 0 at hk
        rw [inner_sub_right, ← AN19.Periodic.coeff_inner, ← AN19.Periodic.coeff_inner,
          diagonal, ite_eq_left hk, sub_self]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  · intro V _ f
    constructor
    · rintro h k ⟨v,hv,hk⟩
      have he := diagonal v f k
      rw [ite_eq_left hk, h v hv, AN19.Periodic.coeff_inner, inner_zero_right] at he
      exact he.symm
    · intro h v hv
      apply coeff_ext
      intro k
      rw [diagonal, AN19.Periodic.coeff_inner period n 0, inner_zero_right]
      split
      next hk => exact h k ⟨v,hv,hk⟩
      next => rfl
  · intro f g h
    apply coeff_ext
    intro k
    obtain ⟨v,hv,hk⟩ := perpendicular hn k
    have he := congrArg (fun u : H n => coefficient period n u k) (h v hv)
    simpa only [diagonal, ite_eq_left hk] using he
  · intro V hV hp
    obtain ⟨k,hi,hk⟩ := avoid hn V hV hp
    have ho := (orthonormal_modeL2 period n).comp k hi
    have hz (m : ℕ) (v) (hv : v ∈ V) : avg v (modeL2 period n (k m)) = 0 := by
      rw [eigen, ite_eq_right (hk m v hv), zero_smul]
    refine ⟨?_, k, ho, hz⟩
    let K := ⨅ v ∈ V, LinearMap.ker (avg v).toLinearMap
    let u : ℕ → K := fun m => ⟨modeL2 period n (k m), by
      simp only [K, Submodule.mem_iInf]
      exact hz m⟩
    intro hfin
    let : FiniteDimensional ℂ K := hfin
    exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) u
      (LinearIndependent.of_comp K.subtype ho.linearIndependent)

end JointExpansions.AN16.Geodesic
