import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC01_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_01
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12
open Operators SymbolRules Matrix
open private zeroOp from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_01
variable {M : Manifold} {K : Type} [RCLike K] {n : ℕ}
  {E F : SmoothBundle M K} {m : ℕ}

private def plusOp (P Q : DifferentialOperator E F m) : DifferentialOperator E F m where
  act := P.act + Q.act
  coeff := fun a x k w => P.coeff a x k w + Q.coeff a x k w
  smooth a k hk w i j := (P.smooth a k hk w i j).add (Q.smooth a k hk w i j)
  formula a x hx s i := by
    simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, map_add,
      P.formula a x hx, Q.formula a x hx, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private theorem plusSymbol (P Q : DifferentialOperator E F m) (x : M) (ξ : Cotangent M x) :
    (plusOp P Q).symbolMatrix x ξ = P.symbolMatrix x ξ + Q.symbolMatrix x ξ := by
  ext i j : 1
  simp only [DifferentialOperator.symbolMatrix, plusOp, Matrix.add_apply, map_add,
    Complex.ofReal_add, add_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

namespace FirstOrderComplex
variable (C : FirstOrderComplex M K n) (A : C.Adjoints)

theorem starPair (hM : Closed M) (x : M) (ξ : Cotangent M x) (i j : Fin n)
    (u : C.Columns i) (v : C.Columns j) :
    symbolInner (A.metric i) x u (C.starSymbol A x ξ i j v) =
      symbolInner (A.metric j) x (C.symbolBlock x ξ i j u) v := by
  unfold starSymbol symbolBlock symbolInner
  split
  · rename_i h
    have he := (SymbolRules.adjoints hM A.density _ _ (C.d i j h)).2 _ (A.adjoint i j h) x ξ
    simp only [Matrix.toLin'_apply]
    rw [mulVec_mulVec, he, ← mulVec_mulVec, star_mulVec, dotProduct_comm,
      dotProduct_mulVec, dotProduct_comm]
  · simp

private theorem edge (i j : Fin n) :
    ∃ (P : DifferentialOperator (C.B i) (C.B j) 1)
      (Q : DifferentialOperator (C.B j) (C.B i) 1),
      P.act = block C.d i j ∧ Q.act = C.adjointBlock A i j ∧
      ∀ x (ξ : Cotangent M x), Matrix.toLin' (P.symbolMatrix x ξ) = C.symbolBlock x ξ i j ∧
        Matrix.toLin' (Q.symbolMatrix x ξ) = C.starSymbol A x ξ i j := by
  by_cases h : i.val + 1 = j.val
  · exact ⟨C.d i j h, A.starD i j h, by simp [block, h], by simp [adjointBlock, h],
      by simp [symbolBlock, starSymbol, h]⟩
  · refine ⟨zeroOp _ _ _, zeroOp _ _ _, by simp [block, h, zeroOp],
      by simp [adjointBlock, h, zeroOp], ?_⟩
    intro x ξ
    simp only [symbolBlock, starSymbol, dite_eq_right h, map_eq_zero_iff _ Matrix.toLin'.injective]
    constructor <;> ext i j : 1 <;> simp [DifferentialOperator.symbolMatrix, zeroOp]

private theorem lapOp (hM : Closed M) (j : Fin n) :
    ∃ P : DifferentialOperator (C.B j) (C.B j) 2, P.act = C.laplacian A j ∧
      ∀ x (ξ : Cotangent M x), Matrix.toLin' (P.symbolMatrix x ξ) =
        (C.symbolBlock x ξ (prev j) j).comp (C.starSymbol A x ξ (prev j) j) +
        (C.starSymbol A x ξ j (nextDeg j)).comp (C.symbolBlock x ξ j (nextDeg j)) := by
  obtain ⟨a, s, ha, hs, h₁⟩ := C.edge A (prev j) j
  obtain ⟨b, t, hb, ht, h₂⟩ := C.edge A j (nextDeg j)
  obtain ⟨P, hP, hp⟩ := SymbolRules.composition hM s a
  obtain ⟨Q, hQ, hq⟩ := SymbolRules.composition hM b t
  refine ⟨plusOp P Q, by simp only [plusOp, hP, hQ, ha, hs, hb, ht, laplacian], ?_⟩
  intro x ξ
  rw [plusSymbol, hp, hq, map_add, Matrix.toLin'_mul, Matrix.toLin'_mul,
    (h₁ x ξ).1, (h₁ x ξ).2, (h₂ x ξ).1, (h₂ x ξ).2]

private theorem definitePair (h : E.Metric) (x : M) (u : Fin E.rank → ℂ)
    (hu : symbolInner h x u u = 0) : u = 0 :=
  (symbolInnerCore h x).definite u hu

private theorem rowZero (hM : Closed M) (x : M) (ξ : Cotangent M x) (j : Fin n)
    (u : C.Columns (prev j)) (w : C.Columns (nextDeg j))
    (hz : C.symbolBlock x ξ (prev j) j u + C.starSymbol A x ξ j (nextDeg j) w = 0) :
    C.symbolBlock x ξ (prev j) j u = 0 ∧ C.starSymbol A x ξ j (nextDeg j) w = 0 := by
  have ho := C.starPair A hM x ξ j (nextDeg j) (C.symbolBlock x ξ (prev j) j u) w
  rw [← LinearMap.comp_apply, C.symbolSquare hM] at ho
  have he := eq_neg_of_add_eq_zero_left hz
  have hw : C.starSymbol A x ξ j (nextDeg j) w = 0 := by
    rw [he] at ho
    apply definitePair (A.metric j) x
    simpa [symbolInner] using ho
  exact ⟨by simpa [hw] using hz, hw⟩

private theorem lapCriterion (hM : Closed M) (x : M) (ξ : Cotangent M x) (j : Fin n)
    (L : Module.End ℂ (C.Columns j))
    (hl : L = (C.symbolBlock x ξ (prev j) j).comp (C.starSymbol A x ξ (prev j) j) +
        (C.starSymbol A x ξ j (nextDeg j)).comp (C.symbolBlock x ξ j (nextDeg j))) :
    C.ExactAt x ξ j ↔ Function.Bijective L := by
  obtain ⟨_, s, t, hs, _, _, _, _, _, hex⟩ :=
    resultC01_01 hM C A.density A.metric x ξ j
  have hk : L.ker = (C.symbolBlock x ξ j (nextDeg j)).ker ⊓ s.ker := by
    ext v
    simp only [Submodule.mem_inf, LinearMap.mem_ker, hl, LinearMap.add_apply, LinearMap.comp_apply]
    constructor
    · intro hz
      obtain ⟨ha, hb⟩ := C.rowZero A hM x ξ j _ _ hz
      have hp := C.starPair A hM x ξ j (nextDeg j) v (C.symbolBlock x ξ j (nextDeg j) v)
      rw [hb] at hp
      have hq := C.starPair A hM x ξ (prev j) j (C.starSymbol A x ξ (prev j) j v) v
      rw [ha] at hq
      have hv : C.starSymbol A x ξ (prev j) j v = 0 := by
        apply definitePair (A.metric (prev j)) x
        simpa [symbolInner] using hq
      constructor
      · apply definitePair (A.metric (nextDeg j)) x
        simpa [symbolInner] using hp.symm
      · apply definitePair (A.metric (prev j)) x
        rw [hs, ← C.starPair A hM, hv]
        simp [symbolInner]
    · rintro ⟨hb, hs'⟩
      have hv : C.starSymbol A x ξ (prev j) j v = 0 := by
        apply definitePair (A.metric (prev j)) x
        rw [C.starPair A hM, ← hs, hs']
        simp [symbolInner]
      simp [hv, hb]
  rw [hex, ← hk, LinearMap.ker_eq_bot]
  exact ⟨fun hi => ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩, fun h => h.1⟩

private theorem parityBijective (hM : Closed M) (x : M) (ξ : Cotangent M x)
    (he : ∀ j, C.ExactAt x ξ j) : Function.Bijective (C.paritySymbol A x ξ) := by
  suffices hi : Function.Injective (C.paritySymbol A x ξ) from
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hr (i : Fin n) := C.rowZero A hM x ξ i (v (prev i)) (v (nextDeg i)) (congrFun hv i)
  funext j
  have hb : C.symbolBlock x ξ j (nextDeg j) (v j) = 0 := by
    by_cases h : j.val + 1 = (nextDeg j).val
    · have e : prev (nextDeg j) = j := Fin.ext (by simp only [prev]; omega)
      have hu := (hr (nextDeg j)).1
      rwa [e] at hu
    simp [symbolBlock, h]
  have ha : C.starSymbol A x ξ (prev j) j (v j) = 0 := by
    by_cases h : (prev j).val + 1 = j.val
    · have e : nextDeg (prev j) = j := by
        unfold nextDeg
        rw [dite_eq_left (show (prev j).val + 1 < n by omega)]
        exact Fin.ext h
      have hu := (hr (prev j)).2
      rwa [e] at hu
    simp [starSymbol, h]
  obtain ⟨P, _, hp⟩ := C.lapOp A hM j
  have hi := ((C.lapCriterion A hM x ξ j _ (hp x ξ)).mp (he j)).1
  apply hi
  rw [hp]
  simp [ha, hb]

private theorem flip (p : Fin 2) (i j : Fin n)
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    i.val % 2 = p.val ↔ j.val % 2 = (1-p).val := by
  have hp : p = 0 ∨ p = 1 := by omega
  rcases hp with rfl | rfl <;> simp <;> omega

private theorem sectionOdd (p : Fin 2) (s : C.Total) (hs : s ∈ C.paritySpace p) :
    C.parityOperator A s ∈ C.paritySpace (1-p) := by
  simp only [paritySpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply] at hs ⊢
  intro j hj
  simp only [parityOperator, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  apply add_eq_zero_iff_eq_neg.mpr
  have ha : block C.d (prev j) j (s (prev j)) = 0 := by
    unfold block
    split
    · rename_i h
      rw [hs _ (mt (flip p (prev j) j (.inl h)).mp hj), map_zero]
    rfl
  rw [ha]
  unfold adjointBlock
  split
  · rename_i h
    rw [hs _ (mt (flip p (nextDeg j) j (.inr h)).mp hj), map_zero, neg_zero]
  simp

private def part (p : Fin 2) (v : C.TotalColumns) : C.TotalColumns :=
  fun j => if j.val % 2 = p.val then v j else 0

private theorem partCommute (x : M) (ξ : Cotangent M x) (p : Fin 2) (v : C.TotalColumns) :
    C.paritySymbol A x ξ (C.part p v) = C.part (1-p) (C.paritySymbol A x ξ v) := by
  funext j
  simp only [paritySymbol, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, part, symbolBlock, starSymbol]
  by_cases ha : (prev j).val + 1 = j.val <;>
    by_cases hb : j.val + 1 = (nextDeg j).val <;>
    simp only [ha, hb, dite_true, dite_false, LinearMap.zero_apply]
  all_goals
    try simp only [flip p (prev j) j (.inl ha)]
  all_goals
    try simp only [flip p (nextDeg j) j (.inr hb)]
  all_goals by_cases hj : j.val % 2 = (1-p).val <;> simp [hj]

private theorem partFixed (p : Fin 2) (v : C.TotalColumns) :
    v ∈ C.columnParity p ↔ C.part p v = v := by
  constructor
  · intro h
    funext j
    unfold part
    split
    · rfl
    · exact (h j (by assumption)).symm
  · intro h j hj
    rw [← h]
    simp [part, hj]

theorem parityOfExact (hM : Closed M) (he : C.Elliptic) : C.parityElliptic A := by
  refine ⟨C.sectionOdd A, ?_⟩
  intro x ξ hξ
  have hb := C.parityBijective A hM x ξ (he x ξ hξ)
  refine ⟨hb, ?_, C.starPair A hM x ξ⟩
  intro p
  refine ⟨?_, hb.1.injOn, ?_⟩
  · intro v hv
    rw [C.partFixed, ← C.partCommute, (C.partFixed p v).mp hv]
  · intro w hw
    obtain ⟨v, rfl⟩ := hb.2 w
    refine ⟨v, (C.partFixed p v).mpr (hb.1 ?_), rfl⟩
    rw [C.partCommute, (C.partFixed _ _).mp hw]

end FirstOrderComplex

theorem resultC01_02 : Specs.IndexGeometry.GEO12.resultC01_02 := by
  intro M hM K inst n C
  constructor
  · intro ρ h
    have aux (i j : Fin n) (e : i.val + 1 = j.val) :=
      (SymbolRules.adjoints hM ρ (h i) (h j) (C.d i j e)).1
    choose D hD using aux
    exact ⟨⟨ρ, h, D, hD⟩, rfl, rfl⟩
  intro A
  choose Δ hΔ hs using C.lapOp A hM
  refine ⟨Δ, hΔ, ⟨?_, ?_⟩, C.parityOfExact A hM⟩
  · intro he j x ξ hξ
    exact (C.lapCriterion A hM x ξ j _ (hs j x ξ)).mp (he x ξ hξ j)
  · intro he x ξ hξ j
    exact (C.lapCriterion A hM x ξ j _ (hs j x ξ)).mpr (he j x ξ hξ)

end IndexGeometry.GEO12
