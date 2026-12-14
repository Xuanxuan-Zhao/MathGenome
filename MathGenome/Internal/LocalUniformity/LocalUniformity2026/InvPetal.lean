import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPetal
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvRankAlgebra

namespace LocalUniformity.InvPetal

open InvRankDataSpec.Filtration
open LieAlgebrasAndRepresentations.NilpotentBCH (Word)
open scoped BigOperators Matrix

noncomputable section

universe u v

def firstImage : InvPetalSpec.firstImageType.{v} := @InvPetalSpec.firstImage
def petalSpace : InvPetalSpec.petalSpaceType.{v} := @InvPetalSpec.petalSpace
def doubleSpace : InvPetalSpec.doubleSpaceType.{v} := @InvPetalSpec.doubleSpace
def SignedNull : InvPetalSpec.signedNullType.{u,v} := @InvPetalSpec.SignedNull

section Directions

variable {V : Type v} [AddCommGroup V] [Module ℝ V]

theorem petalSpace_le_doubleSpace (J : Submodule ℝ (Fin 4 → V)) :
    petalSpace J ≤ doubleSpace J := by
  intro x hx
  change Pi.single (0 : Fin 4) x ∈ J at hx
  exact ⟨⟨0, by simpa using hx⟩, ⟨0, by simpa using hx⟩⟩

theorem doubleSpace_le_firstImage (J : Submodule ℝ (Fin 4 → V)) :
    doubleSpace J ≤ firstImage J := by
  intro x hx
  obtain ⟨⟨y, hy⟩, _⟩ : x ∈ InvPetalSpec.doubleSpace J := hx
  refine ⟨_, hy, ?_⟩
  change (Pi.single (0 : Fin 4) x : Fin 4 → V) 0 +
    (Pi.single (3 : Fin 4) y : Fin 4 → V) 0 = x
  simp

private theorem lift_with_zeros {l : ℕ} {E : Fin l → Type v}
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)]
    (J : ∀ j, Submodule ℝ (Fin 4 → E j)) (a : ∀ j, E j)
    (ha : ∀ j, a j ∈ firstImage (J j))
    (h : (∃ j, a j ∈ petalSpace (J j)) ∨
      (∃ j k, j ≠ k ∧ a j ∈ doubleSpace (J j) ∧
        a k ∈ doubleSpace (J k))) :
    ∃ z : ∀ j, Fin 4 → E j, (∀ j, z j ∈ J j) ∧ (∀ j, z j 0 = a j) ∧
      ∀ c ≠ 0, ∃ j, z j c = 0 := by
  classical
  have lift (j : Fin l) : ∃ z ∈ J j, z 0 = a j := ha j
  choose z hz hza using lift
  rcases h with ⟨j, hj⟩ | ⟨j, k, hjk, hj, hk⟩
  · change Pi.single (0 : Fin 4) (a j) ∈ J j at hj
    refine ⟨Function.update z j (Pi.single 0 (a j)), ?_, ?_, ?_⟩
    · intro r
      by_cases h : r = j
      · subst r
        simpa using hj
      · simpa [Function.update_of_ne h] using hz r
    · intro r
      by_cases h : r = j
      · subst r
        simp
      · simpa [Function.update_of_ne h] using hza r
    · intro c hc
      exact ⟨j, by simp [Pi.single_eq_of_ne hc]⟩
  · obtain ⟨⟨u, hu⟩, _⟩ : a j ∈ InvPetalSpec.doubleSpace (J j) := hj
    obtain ⟨_, ⟨v, hv⟩⟩ : a k ∈ InvPetalSpec.doubleSpace (J k) := hk
    let p : Fin 4 → E j := Pi.single 0 (a j) + Pi.single 3 u
    let q : Fin 4 → E k := Pi.single 0 (a k) + Pi.single 2 v
    refine ⟨Function.update (Function.update z j p) k q, ?_, ?_, ?_⟩
    · intro r
      by_cases hrk : r = k
      · subst r
        simpa using hv
      · by_cases hrj : r = j
        · subst r
          simpa [Function.update_of_ne hjk] using hu
        · simpa [Function.update_of_ne hrk, Function.update_of_ne hrj] using hz r
    · intro r
      by_cases hrk : r = k
      · subst r
        simp [q]
      · by_cases hrj : r = j
        · subst r
          simp [Function.update_of_ne hjk, p]
        · simpa [Function.update_of_ne hrk, Function.update_of_ne hrj] using hza r
    · intro c hc
      by_cases h3 : c = 3
      · subst c
        exact ⟨k, by simp [q]⟩
      · exact ⟨j, by simp [Function.update_of_ne hjk, p, Pi.single_eq_of_ne hc,
          Pi.single_eq_of_ne h3]⟩

end Directions

open InvPetalSpec (slots weighted lastEval BoundedRational)

private theorem word_eval_zero {G : NilpotentLieGroup.{u,v}} {l : ℕ}
    (x : Fin l → G.Algebra) (b : Word (Fin l)) {j : Fin l}
    (hj : j ∈ slots b) (hx : x j = 0) : b.eval (k := ℝ) x = 0 := by
  induction b with
  | letter k =>
    have h : j = k := by simpa [slots] using hj
    subst k
    exact hx
  | bracket a b ih₁ ih₂ =>
    rcases List.mem_append.mp (show j ∈ slots a ++ slots b from hj) with ha | hb
    · simp [Word.eval, ih₁ ha]
    · simp [Word.eval, ih₂ hb]

private theorem word_mem_last {G : NilpotentLieGroup.{u,v}} {t l : ℕ}
    (F : FilteredLieGroup G t) (w : Fin l → ℕ) (hw : ∀ j, 0 < w j)
    (ht : ∑ j, w j = t) (b : Word (Fin l)) (hb : (slots b).Perm (List.finRange l))
    (x : ∀ j, lieLayerSpace F (w j)) :
    b.eval (k := ℝ) (fun j => (x j : G.Algebra)) ∈ lastBracketSpace F l := by
  let X : Fin l → G.Algebra := fun j => x j
  have ha : (weighted w X b).Admissible F := by
    clear hb
    induction b with
    | letter j => exact ⟨hw j, (x j).property⟩
    | bracket a b ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  have hn (a : Word (Fin l)) : (weighted w X a).length = (slots a).length := by
    induction a <;> simp_all [weighted, Word.length, slots]
  have hm (a : Word (Fin l)) :
      (weighted w X a).weight = ((slots a).map w).sum := by
    induction a <;> simp_all [weighted, InvRankAlgebraSpec.WeightedWord.weight, slots]
  have he (a : Word (Fin l)) : (weighted w X a).eval (k := ℝ) Prod.snd = a.eval (k := ℝ) X := by
    induction a <;> simp_all [weighted, Word.eval]
  rw [← InvRankAlgebra.allBracketings G t F l]
  apply Submodule.subset_span
  refine ⟨weighted w X b, ha, ?_, ?_, (he b).symm⟩
  · simpa using (hn b).trans hb.length_eq
  · rw [hm b, (hb.map w).sum_eq, ← Fin.sum_univ_def, ht]

theorem vanishing : InvPetalSpec.vanishingStatement.{u,v} := by
  classical
  intro G t l F _hl _hr J η hnull w hw ht b hb x hx hspecial
  obtain ⟨z, hz, hz₀, hzero⟩ :=
    lift_with_zeros (fun j => J (w j)) (fun j => coefficientProjection F (w j) (x j)) hx hspecial
  have lift (c : Fin 4) (j : Fin l) :
      ∃ y : lieLayerSpace F (w j), coefficientProjection F (w j) y = z j c ∧
        (c = 0 → y = x j) ∧ (c ≠ 0 → z j c = 0 → y = 0) := by
    by_cases hc : c = 0
    · subst c
      exact ⟨x j, (hz₀ j).symm, fun _ => rfl, fun h => (h rfl).elim⟩
    · by_cases hzj : z j c = 0
      · exact ⟨0, by simp [hzj], fun h => (hc h).elim, fun _ _ => rfl⟩
      · obtain ⟨y, hy⟩ := (coefficientKernel F (w j)).mkQ_surjective (z j c)
        exact ⟨y, hy, fun h => (hc h).elim, fun _ h => (hzj h).elim⟩
  choose y hy hy₀ hyz using lift
  have hyJ (j : Fin l) : (fun c => coefficientProjection F (w j) (y c j)) ∈ J (w j) := by
    convert hz j using 1
    exact funext fun c => hy c j
  have mem (c : Fin 4) := word_mem_last F w hw ht b hb (y c)
  have hvan (c : Fin 4) (hc : c ≠ 0) : lastEval F w b (y c) (mem c) = 0 := by
    obtain ⟨j, hj⟩ := hzero c hc
    have hslot : j ∈ slots b := hb.mem_iff.mpr (List.mem_finRange j)
    apply Subtype.ext
    exact word_eval_zero (fun j => (y c j : G.Algebra)) b hslot
      (congrArg Subtype.val (hyz c j hc hj))
  have hη := hnull w hw ht b hb y hyJ mem
  rw [hvan 1 (by decide), hvan 2 (by decide), hvan 3 (by decide)] at hη
  have hfirst : y 0 = x := funext fun j => hy₀ 0 j rfl
  subst x
  exact ⟨mem 0, by simpa using hη⟩

section RationalSplitting

open RationalOpsSpec

private def boundedVectors {ι : Type} (M : ℕ) (S : Submodule ℝ (ι → ℝ)) :
    Set (ι → ℝ) :=
  {x | x ∈ S ∧ ∃ q : ι → ℚ, Bounded M q ∧ x = fun i => (q i : ℝ)}

private theorem boundedRational_of_span {ι : Type} {M : ℕ} {T : Set (ι → ℝ)}
    {S : Submodule ℝ (ι → ℝ)} (hspan : Submodule.span ℝ T = S)
    (hT : ∀ x ∈ T, ∃ q : ι → ℚ, Bounded M q ∧ x = fun i => (q i : ℝ)) :
    BoundedRational M S := by
  change Submodule.span ℝ (boundedVectors M S) = S
  refine le_antisymm (Submodule.span_le.mpr fun x hx => hx.1) ?_
  rw [← hspan]
  exact Submodule.span_mono fun x hx => ⟨hspan ▸ Submodule.subset_span hx, hT x hx⟩

private theorem bounded_complement {ι : Type} {M : ℕ} {S T : Submodule ℝ (ι → ℝ)}
    (hST : S ≤ T) (hS : BoundedRational M S) (hT : BoundedRational M T) :
    ∃ L : Submodule ℝ (ι → ℝ), Disjoint L S ∧ L ⊔ S = T ∧ BoundedRational M L := by
  classical
  obtain ⟨s, hs, hspan, hind⟩ := exists_linearIndependent ℝ (boundedVectors M S)
  have hindep : LinearIndepOn ℝ id s := hind
  have hsub : s ⊆ boundedVectors M T := fun x hx => ⟨hST (hs hx).1, (hs hx).2⟩
  let e := hindep.extend hsub
  let r := e \ s
  have hse : s ⊆ e := hindep.subset_extend hsub
  have her : r ∪ s = e := Set.sdiff_union_of_subset hse
  have hspanS : Submodule.span ℝ s = S := hspan.trans hS
  have hspanE : Submodule.span ℝ e = T := (hindep.span_extend_eq_span hsub).trans hT
  have hdisj : Disjoint r s := Set.disjoint_sdiff_left
  have hi : LinearIndepOn ℝ id (r ∪ s) := by rw [her]; exact hindep.linearIndepOn_extend hsub
  refine ⟨Submodule.span ℝ r, ?_, ?_, ?_⟩
  · rw [← hspanS]
    exact ((linearIndepOn_id_union_iff hdisj).mp hi).2.2
  · rw [← hspanS, ← Submodule.span_union, her, hspanE]
  · exact boundedRational_of_span rfl (fun x hx => (hindep.extend_subset hsub hx.1).2)

private abbrev realMatrix {ι κ : Type} (A : Matrix ι κ ℚ) :=
  A.map (Rat.castHom ℝ)

private theorem boundedRational_range {ι κ : Type} [Fintype κ] {M : ℕ}
    (A : Matrix ι κ ℚ) (hA : MatrixBounded M A) :
    BoundedRational M (LinearMap.range (realMatrix A).mulVecLin) := by
  rw [Matrix.range_mulVecLin]
  exact boundedRational_of_span rfl (by rintro _ ⟨j, rfl⟩; exact ⟨A.col j, fun i => hA i j, rfl⟩)

private theorem matrix_of_boundedRational {ι : Type} [Fintype ι] {M : ℕ}
    (S : Submodule ℝ (ι → ℝ)) (hS : BoundedRational M S) :
    ∃ (m : ℕ) (A : Matrix ι (Fin m) ℚ), m ≤ Fintype.card ι ∧ MatrixBounded M A ∧
      LinearMap.range (realMatrix A).mulVecLin = S := by
  classical
  obtain ⟨f, hf, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (boundedVectors M S)
  choose q hq hqf using fun j => (hf j).2
  let m := Module.finrank ℝ (Submodule.span ℝ (boundedVectors M S))
  let A : Matrix ι (Fin m) ℚ := fun i j => q j i
  refine ⟨m, A, ?_, fun i j => hq j i, ?_⟩
  · simpa [m, Module.finrank_pi] using (Submodule.finrank_le
      (Submodule.span ℝ (boundedVectors M S)))
  · rw [Matrix.range_mulVecLin]
    have hcol : (realMatrix A).col = f := funext fun j => (hqf j).symm
    rw [hcol, hspan]
    exact hS

private abbrev budget := GridsSpec.budget

private theorem budgetStep {B M k : ℕ} (hM : 1 ≤ M) :
    budget B M k ≤ budget B M (k + 1) :=
  (RationalOps.iteratedGrowth B M k 0 hM (Nat.zero_le B)).1.1

private theorem initialBudget {B M : ℕ} (_hM : 1 ≤ M) : M ≤ budget B M 0 := by
  simpa [budget, iteratedBudget] using (Nat.le_mul_of_pos_left M (by omega : 0 < B + 2))

private theorem one_le_budget {B M : ℕ} (hM : 1 ≤ M) (k : ℕ) : 1 ≤ budget B M k := by
  induction k with
  | zero => exact hM.trans (initialBudget hM)
  | succ k ih => exact ih.trans (budgetStep hM)

private theorem projectionMatrix {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {B M k : ℕ} (hB : 1 ≤ B) (hM : 1 ≤ M) (hi : Fintype.card ι ≤ B)
    (hj : Fintype.card κ ≤ B) (A : Matrix ι κ ℚ) (hA : MatrixBounded (budget B M k) A) :
    ∃ S : Matrix κ ι ℚ, A * S * A = A ∧ S * A * S = S ∧
      MatrixBounded (budget B M (k + 3)) (1 - S * A) := by
  obtain ⟨S, hS, h₁, h₂⟩ := RationalOps.section A _ (one_le_budget hM k) hA
  have hInv := (RationalOps.iteratedGrowth B M k (Fintype.card κ) hM hj).1.2.2.2.2.1
  have hprod := RationalOps.matrixProduct S A (budget B M (k + 1)) (budget B M (k + 1))
    (one_le_budget hM _) (one_le_budget hM _)
    (fun i j => (hS i j).trans hInv)
    (fun i j => (hA i j).trans (budgetStep hM))
  have hsum := (RationalOps.iteratedGrowth B M (k + 1) (Fintype.card ι) hM hi).1.2.2.1
  have hnext := (RationalOps.iteratedGrowth B M (k + 2) 1 hM hB).1.2.2.2.2.2.1
  refine ⟨S, h₁, h₂, fun i j => ?_⟩
  have hone : height ((1 : Matrix κ κ ℚ) i j) = 1 := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h, height]
  have hsub := (RationalOps.arithmetic ((1 : Matrix κ κ ℚ) i j) ((S * A) i j)).2.2.1
  rw [hone, one_mul] at hsub
  exact hsub.trans ((Nat.mul_le_mul_left 2 ((hprod i j).trans hsum)).trans (by
    have hle : budget B M (k + 2) ≤ budget B M (k + 2) * budget B M (k + 2) :=
      Nat.le_mul_of_pos_left _ (one_le_budget hM _)
    exact (Nat.mul_le_mul_left 2 hle).trans (by simpa [projectionBound, sumBound] using hnext)))

private theorem projected_range {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℚ) (S : Matrix κ ι ℚ) (h : A * S * A = A) :
    LinearMap.range (realMatrix (1 - S * A)).mulVecLin =
      LinearMap.ker (realMatrix A).mulVecLin := by
  classical
  let a := (realMatrix A).mulVecLin
  let s := (realMatrix S).mulVecLin
  have hs : (a.comp s).comp a = a := by
    simpa only [realMatrix, Matrix.map_mul, Matrix.mulVecLin_mul] using
      congrArg (fun M : Matrix ι κ ℚ => (realMatrix M).mulVecLin) h
  have hp : (realMatrix (1 - S * A)).mulVecLin = LinearMap.id - s.comp a := by
    have hcast (P R : Matrix κ κ ℚ) : realMatrix (P - R) = realMatrix P - realMatrix R := by
      ext i j
      exact Rat.cast_sub _ _
    rw [hcast]
    change (realMatrix (1 : Matrix κ κ ℚ) - _).mulVecLin = _
    have hone : realMatrix (1 : Matrix κ κ ℚ) = 1 :=
      Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))
    rw [hone]
    simp only [realMatrix, Matrix.map_mul]
    change (Matrix.mulVecBilin ℝ ℝ) (_ - _) = _
    simp [a, s, map_sub, realMatrix]
  rw [hp]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change a (y - s (a y)) = 0
    have hh := LinearMap.congr_fun hs y
    change a (s (a y)) = a y at hh
    simp [hh]
  · intro hx
    change a x = 0 at hx
    exact ⟨x, by simp [hx]⟩

private theorem projected_kernel {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℚ) (S : Matrix ι κ ℚ) (h : A * S * A = A) :
    LinearMap.ker (realMatrix (1 - A * S)).mulVecLin =
      LinearMap.range (realMatrix A).mulVecLin := by
  classical
  let a := (realMatrix A).mulVecLin
  let s := (realMatrix S).mulVecLin
  have hs : (a.comp s).comp a = a := by
    simpa only [realMatrix, Matrix.map_mul, Matrix.mulVecLin_mul] using
      congrArg (fun M : Matrix κ ι ℚ => (realMatrix M).mulVecLin) h
  have hp : (realMatrix (1 - A * S)).mulVecLin = LinearMap.id - a.comp s := by
    have hcast (P R : Matrix κ κ ℚ) : realMatrix (P - R) = realMatrix P - realMatrix R := by
      ext i j
      exact Rat.cast_sub _ _
    rw [hcast]
    change (realMatrix (1 : Matrix κ κ ℚ) - _).mulVecLin = _
    have hone : realMatrix (1 : Matrix κ κ ℚ) = 1 :=
      Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))
    rw [hone]
    simp only [realMatrix, Matrix.map_mul]
    change (Matrix.mulVecBilin ℝ ℝ) (_ - _) = _
    simp [a, s, map_sub, realMatrix]
  rw [hp]
  ext x
  constructor
  · intro hx
    change x - a (s x) = 0 at hx
    exact ⟨s x, (sub_eq_zero.mp hx).symm⟩
  · rintro ⟨y, rfl⟩
    change a y - a (s (a y)) = 0
    have hh := LinearMap.congr_fun hs y
    change a (s (a y)) = a y at hh
    simp [hh]

private theorem real_kernel_bounded {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {B M k : ℕ} (hB : 1 ≤ B) (hM : 1 ≤ M) (hi : Fintype.card ι ≤ B)
    (hj : Fintype.card κ ≤ B) (A : Matrix ι κ ℚ) (hA : MatrixBounded (budget B M k) A) :
    BoundedRational (budget B M (k + 3)) (LinearMap.ker (realMatrix A).mulVecLin) := by
  obtain ⟨S, h, _, hS⟩ := projectionMatrix hB hM hi hj A hA
  rw [← projected_range A S h]
  exact boundedRational_range _ hS


private def selectCoordinates {ι κ : Type} (f : ι → κ) : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x := x ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem boundedRational_select {ι κ : Type} {M : ℕ} {S : Submodule ℝ (κ → ℝ)}
    (hS : BoundedRational M S) (f : ι → κ) :
    BoundedRational M (S.map (selectCoordinates f)) := by
  have h : Submodule.span ℝ (boundedVectors M S) = S := hS
  apply boundedRational_of_span ((Submodule.map_span _ _).symm.trans (congrArg _ h))
  rintro _ ⟨x, ⟨_, q, hq, rfl⟩, rfl⟩
  exact ⟨q ∘ f, fun i => hq (f i), rfl⟩

private abbrev flatten (d : ℕ) :=
  (LinearEquiv.curry ℝ ℝ (Fin 4) (Fin d)).symm

private theorem flatten_mem {d : ℕ} (J : Submodule ℝ (Fin 4 → Fin d → ℝ))
    (x : Fin 4 → Fin d → ℝ) : flatten d x ∈ J.map (flatten d).toLinearMap ↔ x ∈ J := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (show y = x from (flatten d).injective he) ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

private abbrev firstColumns {d : ℕ} (Q : Matrix (Fin 4 × Fin d) (Fin 4 × Fin d) ℚ) :=
  Q.submatrix id (fun i : Fin d => (0, i))

private def doubleEquations {d : ℕ} (Q : Matrix (Fin 4 × Fin d) (Fin 4 × Fin d) ℚ) :
    Matrix (Fin 2 × (Fin 4 × Fin d)) (Fin 3 × Fin d) ℚ :=
  fun a c => if c.1 = 0 then Q a.2 (0, c.2)
    else if a.1 = 0 then (if c.1 = 1 then Q a.2 (3, c.2) else 0)
    else if c.1 = 2 then Q a.2 (2, c.2) else 0

private theorem firstColumns_eval {d : ℕ} (Q : Matrix (Fin 4 × Fin d) (Fin 4 × Fin d) ℚ)
    (x : Fin d → ℝ) :
    (realMatrix (firstColumns Q)).mulVecLin x =
      (realMatrix Q).mulVecLin (flatten d (Pi.single 0 x)) := by
  ext a
  simp [realMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_four, Pi.single_apply, Matrix.submatrix_apply, Function.uncurry]

private theorem doubleEquations_eval {d : ℕ}
    (Q : Matrix (Fin 4 × Fin d) (Fin 4 × Fin d) ℚ)
    (z : Fin 3 × Fin d → ℝ) (a : Fin 4 × Fin d) :
    ((realMatrix (doubleEquations Q)).mulVecLin z (0, a) =
      (realMatrix Q).mulVecLin
        (flatten d (Pi.single 0 (fun i => z (0, i)) + Pi.single 3 (fun i => z (1, i)))) a) ∧
    ((realMatrix (doubleEquations Q)).mulVecLin z (1, a) =
      (realMatrix Q).mulVecLin
        (flatten d (Pi.single 0 (fun i => z (0, i)) + Pi.single 2 (fun i => z (2, i)))) a) := by
  constructor <;>
    simp [doubleEquations, realMatrix, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, Pi.single_apply,
      Function.uncurry]

private theorem petalSpace_eq_kernel {d : ℕ} (J : Submodule ℝ (Fin 4 → Fin d → ℝ))
    (Q : Matrix (Fin 4 × Fin d) (Fin 4 × Fin d) ℚ)
    (hQ : LinearMap.ker (realMatrix Q).mulVecLin = J.map (flatten d).toLinearMap) :
    petalSpace J = LinearMap.ker (realMatrix (firstColumns Q)).mulVecLin := by
  ext x
  change Pi.single (0 : Fin 4) x ∈ J ↔ (realMatrix (firstColumns Q)).mulVecLin x = 0
  rw [firstColumns_eval, ← LinearMap.mem_ker, hQ, flatten_mem]

private theorem doubleSpace_eq_map_kernel {d : ℕ} (J : Submodule ℝ (Fin 4 → Fin d → ℝ))
    (Q : Matrix (Fin 4 × Fin d) (Fin 4 × Fin d) ℚ)
    (hQ : LinearMap.ker (realMatrix Q).mulVecLin = J.map (flatten d).toLinearMap) :
    doubleSpace J = (LinearMap.ker (realMatrix (doubleEquations Q)).mulVecLin).map
      (selectCoordinates (fun i : Fin d => (0, i))) := by
  have he (v : Fin 4 → Fin d → ℝ) :
      (realMatrix Q).mulVecLin (flatten d v) = 0 ↔ v ∈ J := by
    rw [← LinearMap.mem_ker, hQ, flatten_mem]
  ext x
  constructor
  · intro hx
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ : x ∈ InvPetalSpec.doubleSpace J := hx
    let z : Fin 3 × Fin d → ℝ := fun p => ![x, u, v] p.1 p.2
    refine ⟨z, ?_, rfl⟩
    change (realMatrix (doubleEquations Q)).mulVecLin z = 0
    ext ⟨c, a⟩
    fin_cases c
    · simpa [z] using (doubleEquations_eval Q z a).1.trans (congrFun ((he _).2 hu) a)
    · simpa [z] using (doubleEquations_eval Q z a).2.trans (congrFun ((he _).2 hv) a)
  · rintro ⟨z, hz, rfl⟩
    change (realMatrix (doubleEquations Q)).mulVecLin z = 0 at hz
    refine ⟨⟨fun i => z (1, i), (he _).1 ?_⟩, ⟨fun i => z (2, i), (he _).1 ?_⟩⟩
    · ext a
      exact (doubleEquations_eval Q z a).1.symm.trans (congrFun hz (0, a))
    · ext a
      exact (doubleEquations_eval Q z a).2.symm.trans (congrFun hz (1, a))

theorem splitting : InvPetalSpec.splittingStatement := by
  classical
  refine ⟨6, ?_⟩
  intro d M J hM hJ
  dsimp only at hJ ⊢
  let B := 16 * (d + 1)
  have hB : 1 ≤ B := by dsimp [B]; omega
  have h4 : Fintype.card (Fin 4 × Fin d) ≤ B := by simp [B, Fintype.card_prod]; omega
  have hd : Fintype.card (Fin d) ≤ B := by simp [B]; omega
  have h3 : Fintype.card (Fin 3 × Fin d) ≤ B := by simp [B, Fintype.card_prod]; omega
  have h8 : Fintype.card (Fin 2 × (Fin 4 × Fin d)) ≤ B := by
    simp [B, Fintype.card_prod]; omega
  obtain ⟨m, A, hm, hA, hAr⟩ := matrix_of_boundedRational _ hJ
  have hmB : Fintype.card (Fin m) ≤ B := by simpa using hm.trans h4
  obtain ⟨S, hAtSAt, _, hQ⟩ := projectionMatrix (k := 0) hB hM hmB h4
    (A := A.transpose) (by
      intro i j
      exact (hA j i).trans (initialBudget hM))
  -- The projected kernel of the reversed section gives equations for the image of A.
  let Q : Matrix (Fin 4 × Fin d) (Fin 4 × Fin d) ℚ := (1 - S * A.transpose).transpose
  have hQdef : Q = 1 - A * S.transpose := by
    simp [Q, Matrix.transpose_sub, Matrix.transpose_mul]
  have hASA : A * S.transpose * A = A := by
    have h := congrArg Matrix.transpose (show A.transpose * S * A.transpose = A.transpose from
      hAtSAt)
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using h
  have hQker : LinearMap.ker (realMatrix Q).mulVecLin = J.map (flatten d).toLinearMap := by
    rw [hQdef, projected_kernel A S.transpose hASA, hAr]
  have hhQ : MatrixBounded (budget B M 3) Q := fun i j => hQ j i
  have hP : BoundedRational (budget B M 6) (petalSpace J) := by
    rw [petalSpace_eq_kernel J Q hQker]
    exact real_kernel_bounded (k := 3) hB hM h4 hd _ (fun i j => hhQ i (0, j))
  have hD : BoundedRational (budget B M 6) (doubleSpace J) := by
    rw [doubleSpace_eq_map_kernel J Q hQker]
    have hmat : MatrixBounded (budget B M 3) (doubleEquations Q) := by
      intro a c
      simp only [doubleEquations]
      split_ifs <;> first | exact hhQ _ _ | simpa [height] using one_le_budget (B := B) hM 3
    exact boundedRational_select (real_kernel_bounded (k := 3) hB hM h8 h3 _ hmat) _
  have hW : BoundedRational (budget B M 6) (firstImage J) := by
    have hMH : M ≤ budget B M 6 := by
      have hstep (k : ℕ) : budget B M k ≤ budget B M (k + 1) := budgetStep hM
      exact (initialBudget hM).trans ((hstep 0).trans ((hstep 1).trans
        ((hstep 2).trans ((hstep 3).trans ((hstep 4).trans (hstep 5))))))
    have h := boundedRational_select (boundedRational_range A
      (fun i j => (hA i j).trans hMH)) (fun i : Fin d => (0, i))
    rw [hAr, ← Submodule.map_comp] at h
    exact h
  have hPD := petalSpace_le_doubleSpace J
  have hDW := doubleSpace_le_firstImage J
  obtain ⟨L, hLP, hLD, hL⟩ := bounded_complement hPD hP hD
  obtain ⟨U, hUD, hUW, hU⟩ := bounded_complement hDW hD hW
  exact ⟨hPD, hDW, hP, hD, hW, L, U, hLP, hLD, hUD, hUW, hL, hU⟩


/-- Apply the same coordinate equivalence to each of the four copies. -/
def copyCoordinates {V : Type v} [AddCommGroup V] [Module ℝ V]
    {d : ℕ} (e : V ≃ₗ[ℝ] (Fin d → ℝ)) : (Fin 4 → V) ≃ₗ[ℝ] (Fin 4 → Fin d → ℝ) where
  toFun x i := e (x i)
  invFun x i := e.symm (x i)
  left_inv x := by ext i; simp
  right_inv x := by ext i j; simp
  map_add' x y := by ext i j; simp
  map_smul' a x := by ext i j; simp

/-- The rational splitting in any chosen coordinates on a coefficient space. -/
theorem splitting_in_coordinates :
    ∃ C : ℕ, ∀ {V : Type v} [AddCommGroup V] [Module ℝ V] {d : ℕ}
      (e : V ≃ₗ[ℝ] (Fin d → ℝ)) (M : ℕ) (J : Submodule ℝ (Fin 4 → V)), 1 ≤ M →
      BoundedRational M ((J.map (copyCoordinates e).toLinearMap).map (flatten d).toLinearMap) →
      let H := budget (16 * (d + 1)) M C
      let controlled (S : Submodule ℝ V) := BoundedRational H (S.map e.toLinearMap)
      let P := petalSpace J
      let D := doubleSpace J
      let W := firstImage J
      P ≤ D ∧ D ≤ W ∧ controlled P ∧ controlled D ∧ controlled W ∧
        ∃ L U : Submodule ℝ V, Disjoint L P ∧ L ⊔ P = D ∧ Disjoint U D ∧ U ⊔ D = W ∧
          controlled L ∧ controlled U := by
  obtain ⟨C, hC⟩ := splitting
  refine ⟨C, ?_⟩
  intro V _ _ d e M J hM hJ
  let E := copyCoordinates e
  let K := J.map E.toLinearMap
  let T := Submodule.orderIsoMapComap e
  have hmem (z : Fin 4 → V) : E z ∈ K ↔ z ∈ J := by
    change z ∈ K.comap E.toLinearMap ↔ z ∈ J
    rw [Submodule.comap_map_eq_of_injective E.injective]
  have hs (c : Fin 4) (x : V) :
      E (Pi.single c x) = Pi.single c (e x) := by
    ext i j
    change e ((Pi.single c x : Fin 4 → V) i) j = (Pi.single c (e x) : Fin 4 → Fin d → ℝ) i j
    by_cases h : i = c <;> simp [h]
  have hmemT (S : Submodule ℝ V) (x : V) : e x ∈ T S ↔ x ∈ S := by
    change x ∈ (S.map e.toLinearMap).comap e.toLinearMap ↔ x ∈ S
    rw [Submodule.comap_map_eq_of_injective e.injective]
  have hP : T (petalSpace J) = petalSpace K := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hmemT]
    change Pi.single (0 : Fin 4) x ∈ J ↔ Pi.single (0 : Fin 4) (e x) ∈ K
    rw [← hs, hmem]
  have hpair (c : Fin 4) (x : V) :
      e x ∈ InvPetalSpec.twoCoordinateImage K c ↔ x ∈ InvPetalSpec.twoCoordinateImage J c := by
    change (∃ y, Pi.single (0 : Fin 4) (e x) + Pi.single c y ∈ K) ↔
      (∃ y, Pi.single (0 : Fin 4) x + Pi.single c y ∈ J)
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨v, rfl⟩ := e.surjective y
      rw [← hs 0, ← hs c, ← map_add, hmem] at hy
      exact ⟨v, hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨e y, by rw [← hs 0, ← hs c, ← map_add, hmem]; exact hy⟩
  have hD : T (doubleSpace J) = doubleSpace K := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hmemT]
    change (_ ∧ _) ↔ (_ ∧ _)
    exact (and_congr (hpair 3 x) (hpair 2 x)).symm
  have hW : T (firstImage J) = firstImage K := by
    change (J.map (LinearMap.proj 0)).map e.toLinearMap =
      (J.map E.toLinearMap).map (LinearMap.proj 0)
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  obtain ⟨_, _, hPc, hDc, hWc, L, U, hLP, hLD, hUD, hUW, hLc, hUc⟩ :=
    hC d M K hM hJ
  have hPD := petalSpace_le_doubleSpace J
  have hDW := doubleSpace_le_firstImage J
  refine ⟨hPD, hDW, ?_, ?_, ?_, T.symm L, T.symm U, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change BoundedRational _ (T (petalSpace J))
    rw [hP]; exact hPc
  · change BoundedRational _ (T (doubleSpace J))
    rw [hD]; exact hDc
  · change BoundedRational _ (T (firstImage J))
    rw [hW]; exact hWc
  · apply disjoint_iff_inf_le.mpr
    apply T.le_iff_le.mp
    rw [T.map_inf, T.apply_symm_apply, hP, T.map_bot]
    exact disjoint_iff_inf_le.mp hLP
  · apply T.injective
    rw [T.map_sup, T.apply_symm_apply, hP, hD]
    exact hLD
  · apply disjoint_iff_inf_le.mpr
    apply T.le_iff_le.mp
    rw [T.map_inf, T.apply_symm_apply, hD, T.map_bot]
    exact disjoint_iff_inf_le.mp hUD
  · apply T.injective
    rw [T.map_sup, T.apply_symm_apply, hD, hW]
    exact hUW
  · change BoundedRational _ (T (T.symm L))
    rw [T.apply_symm_apply]; exact hLc
  · change BoundedRational _ (T (T.symm U))
    rw [T.apply_symm_apply]; exact hUc


/-- The enlarged matrix dimension still gives the inverse theorem's exponential height scale. -/
theorem splittingBudget_le (C a b : ℕ) :
    ∃ c : ℕ, ∀ (A : ℝ) (d M : ℕ), 2 ≤ A → 1 ≤ M →
      (d : ℝ) ≤ A ^ a → (M : ℝ) ≤ InvSizeSpec.Q A b →
      (GridsSpec.budget (16 * (d + 1)) M C : ℝ) ≤ InvSizeSpec.Q A c := by
  obtain ⟨c, hc⟩ := Grids.budget.2.2 C (a + 5) b
  refine ⟨c, fun A d M hA hM hd hMQ => hc A _ M hA hM ?_ hMQ⟩
  push_cast
  rw [pow_add]
  have ha : 1 ≤ A ^ a := one_le_pow₀ (by linarith : 1 ≤ A)
  have h5 : (32 : ℝ) ≤ A ^ 5 := by
    calc
      (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ A ^ 5 := pow_le_pow_left₀ (by norm_num) hA 5
  calc
    16 * ((d : ℝ) + 1) ≤ 32 * A ^ a := by linarith
    _ ≤ A ^ a * A ^ 5 := by
      rw [mul_comm (32 : ℝ)]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)

end RationalSplitting

end

end LocalUniformity.InvPetal
