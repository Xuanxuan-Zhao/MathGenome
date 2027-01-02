import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Flat.Localization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.IntegralSplit
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open Module TensorProduct
namespace IndexGeometry.TOP08.IntegralSplit

variable {L : Type*} [AddCommGroup L]

-- Pairing with the two families is a left inverse to synthesis. Equal rank
-- makes this surjection injective by the Orzech property.
private theorem paired {n : ℕ} (B : LinearMap.BilinForm ℤ L) (hs : B.IsSymm)
    [Free ℤ L] [Module.Finite ℤ L] (hr : n+n = finrank ℤ L)
    (e f : Fin n → L) (he : ∀ i j, B (e i) (e j) = 0)
    (hf : ∀ i j, B (f i) (f j) = 0)
    (h : ∀ i j, B (e i) (f j) = if i = j then 1 else 0) :
    Function.Bijective (fun p : (Fin n → ℤ) × (Fin n → ℤ) =>
      (∑ i, p.1 i • e i) + ∑ i, p.2 i • f i) := by
  let P := (LinearMap.pi fun i => B (f i)).prod (LinearMap.pi fun i => B (e i))
  let F := fun p : (Fin n → ℤ) × (Fin n → ℤ) =>
      (∑ i, p.1 i • e i) + ∑ i, p.2 i • f i
  have hi : Function.RightInverse F P := by
    intro p
    have h' (i j) : B (f i) (e j) = if i = j then 1 else 0 := by
      rw [hs.eq, h]; simp [eq_comm]
    apply Prod.ext <;> funext i <;> simp [P, F, map_sum, he, hf, h, h']
  let a := LinearEquiv.ofFinrankEq (R := ℤ) L ((Fin n → ℤ) × (Fin n → ℤ))
    (by simp [finrank_prod, ← hr])
  have hin := OrzechProperty.injective_of_surjective_of_injective
    a.toLinearMap P a.injective hi.surjective
  exact ⟨hi.injective, fun x => ⟨P x, hin (hi (P x))⟩⟩

theorem split : Split := by
  intro L _ _ _ B hB S hc hr hz
  obtain ⟨T,hT⟩ := hc
  let n := finrank ℤ S
  let e := Module.finBasis ℤ S
  let u : Fin n → L := fun i => e i
  have hu (i j) : B (u i) (u j) = 0 := hz _ (e i).property _ (e j).property
  choose g hg using fun i : Fin n =>
    hB.2.2.2 ((e.coord i).comp (S.projectionOnto T hT))
  have hg' (i j) : B (g i) (u j) = if i = j then 1 else 0 := by
    rw [hg]
    simp [u, Basis.coord_apply, Finsupp.single_apply, eq_comm]
  let C := fun i j => if i < j then B (g i) (g j) else
    if i = j then B (g i) (g i) / 2 else 0
  have hC (i j) : C i j + C j i = B (g i) (g j) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [C, h, h.not_gt, h.ne']
    · simp [C]
      have := hB.2.1 (g i)
      omega
    · simp [C, h, h.not_gt, h.ne', hB.1.eq (g j) (g i)]
  let f := fun j => g j - ∑ i, C i j • u i
  have hfu (i j) : B (f i) (u j) = if i = j then 1 else 0 := by
    rw [hB.1.eq]
    simp [f, map_sum, hu, hB.1.eq (u j) (g i), hg']
  have huf (i j) : B (u i) (f j) = if i = j then 1 else 0 := by
    rw [hB.1.eq, hfu]; simp [eq_comm]
  have hfg (i j) : B (f i) (g j) = B (g i) (g j) - C j i := by
    rw [hB.1.eq, hB.1.eq (g i)]
    simp [f, map_sum, hg']
  have hf (i j) : B (f i) (f j) = 0 := by
    change B (f i) (g j - _) = 0
    rw [map_sub, hfg, map_sum]
    simp [hfu, ← hC i j]
  exact ⟨e, f, huf, hf, paired B hB.1 hr u f hu hf huf⟩

theorem lift : Lift := by
  intro L _ _ _ B hB W hr hz
  -- The image in the rational quotient is a finite torsion-free integral module.
  let q := (W.mkQ.restrictScalars ℤ).comp (TensorProduct.mk ℤ ℚ L 1)
  let S := LinearMap.ker q
  have hm (x : L) : x ∈ S ↔ (1 : ℚ) ⊗ₜ[ℤ] x ∈ W := by
    change W.mkQ _ = 0 ↔ _
    simp; rfl
  have h0 (x) (hx : x ∈ S) (y) (hy : y ∈ S) : B x y = 0 := by
    simpa [zsmul_eq_mul] using hz _ ((hm x).mp hx) _ ((hm y).mp hy)
  have : IsTorsionFree ℤ ((ℚ ⊗[ℤ] L) ⧸ W) := IsTorsionFree.trans_faithfulSMul ℤ ℚ _
  have : Free ℤ q.range := Module.free_iff_isTorsionFree.mpr inferInstance
  obtain ⟨g,hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  let r : L →ₗ[ℤ] S := (LinearMap.id - g.comp q.rangeRestrict).codRestrict S (by
    intro x
    have h := congrArg (fun f : q.range →ₗ[ℤ] q.range => (f (q.rangeRestrict x)).val) hg
    change q (x - g (q.rangeRestrict x)) = 0
    rw [map_sub, sub_eq_zero]
    exact h.symm)
  have hc : IsCompl S r.ker := LinearMap.isCompl_of_proj (by
    intro x
    have hx : q.rangeRestrict x = 0 := Subtype.ext x.property
    apply Subtype.ext
    change x.val - g (q.rangeRestrict x) = x.val
    rw [hx, map_zero, sub_zero])
  have : Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have hs : Submodule.span ℚ (q.range : Set ((ℚ ⊗[ℤ] L) ⧸ W)) = ⊤ := by
    apply top_unique
    intro v hv
    clear hv
    obtain ⟨w,rfl⟩ := W.mkQ_surjective v
    induction w using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul a x =>
      have h : W.mkQ ((1 : ℚ) ⊗ₜ[ℤ] x) ∈ Submodule.span ℚ (q.range : Set ((ℚ ⊗[ℤ] L) ⧸ W)) :=
        Submodule.subset_span ⟨x,rfl⟩
      simpa only [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
        (Submodule.smul_mem _ a h)
  have hq := Submodule.finrank_span_eq_finrank ℚ q.range
  rw [hs, finrank_top] at hq
  have hd := W.finrank_quotient_add_finrank
  rw [finrank_baseChange, hq] at hd
  have ht := (S.prodEquivOfIsCompl r.ker hc).finrank_eq
  rw [finrank_prod, ← (S.quotientEquivOfIsCompl r.ker hc).finrank_eq,
    q.quotKerEquivRange.finrank_eq] at ht
  have hS : finrank ℤ S + finrank ℤ S = finrank ℤ L := by omega
  exact ⟨S, hm, ⟨_,hc⟩, hS, h0, split B hB S ⟨_,hc⟩ hS h0⟩

private theorem indices : Two D (fun _ => True) (Pi.single 0 1) ∧
    Two (fun x : Q8 => ∃ z : Z8, D z ∧ x = fun i => (z i : ℚ)) E half := by
  constructor
  · constructor
    · norm_num [D, Pi.single_apply]
    · intro x
      simp [D, Finset.sum_sub_distrib, Pi.single_apply]
      omega
  constructor
  · rintro ⟨z,_,hz⟩
    have h : (1 : ℚ) / 2 = z 0 := congrFun hz 0
    have h' : (1 : ℤ) = 2 * z 0 := by exact_mod_cast (show (1 : ℚ) = 2 * z 0 by linarith)
    omega
  intro x
  constructor
  · rintro ⟨z,hz,k,rfl⟩
    let t := k / 2
    have hd : D (fun i => z i + t) := by
      simp [D, Finset.sum_add_distrib] at hz ⊢
      omega
    by_cases h : k = 2*t
    · left
      refine ⟨_,hd,?_⟩
      funext i
      simp [h, half, zsmul_eq_mul]
      ring
    · right
      have hk : k = 2*t + 1 := by unfold t at *; omega
      refine ⟨_,hd,?_⟩
      funext i
      simp [hk, half, zsmul_eq_mul]
      ring
  · rintro (⟨z,hz,rfl⟩|⟨z,hz,h⟩)
    · exact ⟨z,hz,0,by simp⟩
    · exact ⟨z,hz,1,by simpa using sub_eq_iff_eq_add.mp h⟩

private def middle {R : Type} [CommRing R] (x : Fin 8 → R) :=
  x 1 + x 2 + x 3 + x 4 + x 5 + x 6

private def last {R : Type} [CommRing R] (x : Fin 8 → R) :=
  2 * x 7 - middle x

-- Coordinate zero counts half-vectors. The remaining coordinates encode
-- an even-sum vector with initial entry zero and sum twice x 7.
private def coords {R : Type} [Field R] (x : Fin 8 → R) : Fin 8 → R :=
  fun i => x 0 / 2 + ![0, x 1, x 2, x 3, x 4, x 5, x 6, last x] i

private theorem coord_zero {R : Type} [Field R] [CharZero R] (x : Fin 8 → R)
    (h : coords x = 0) : x = 0 := by
  have h0 := congrFun h 0
  simp [coords] at h0
  have hu (i : Fin 8) := congrFun h i
  have hm : middle x = 0 := by
    have a := hu 1
    have b := hu 2
    have c := hu 3
    have d := hu 4
    have e := hu 5
    have f := hu 6
    simp [coords, h0] at a b c d e f
    simp [middle,a,b,c,d,e,f]
  funext i
  have hi := hu i
  fin_cases i <;> simp [coords, last, hm, h0] at hi ⊢ <;> assumption

private def embed : Z8 →ₗ[ℤ] Q8 where
  toFun x := coords (fun i => (x i : ℚ))
  map_add' x y := by
    funext i
    fin_cases i <;> simp [coords, last, middle] <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [coords, last, middle, zsmul_eq_mul] <;> ring

private theorem image (x : Q8) : E x ↔ x ∈ LinearMap.range embed := by
  constructor
  · rintro ⟨z,hz,k,rfl⟩
    obtain ⟨t,ht⟩ := hz
    rw [Fin.sum_univ_eight] at ht
    have h : z 7 = 2*t - z 0 - z 1 - z 2 - z 3 - z 4 - z 5 - z 6 := by omega
    refine ⟨![k + 2*z 0, z 1-z 0, z 2-z 0, z 3-z 0, z 4-z 0, z 5-z 0, z 6-z 0, t-4*z 0], ?_⟩
    funext i
    fin_cases i <;> simp [embed, coords, last, middle, half, zsmul_eq_mul, h] <;> ring
  · rintro ⟨z,rfl⟩
    refine ⟨![0,z 1,z 2,z 3,z 4,z 5,z 6,last z], ⟨z 7, ?_⟩, z 0, ?_⟩
    · simp [Fin.sum_univ_eight,last,middle]
    · funext i
      fin_cases i <;> simp [embed, coords, last, middle, half, zsmul_eq_mul] <;> ring

private def gram {R : Type} [CommRing R] : LinearMap.BilinForm R (Fin 8 → R) :=
  LinearMap.mk₂ R (fun x y =>
    2*x 0*y 0 + x 0*y 7 + x 7*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3 +
    x 4*y 4 + x 5*y 5 + x 6*y 6 + last x * last y)
    (by intros; simp [last,middle]; ring)
    (by intros; simp [last,middle]; ring)
    (by intros; simp [last,middle]; ring)
    (by intros; simp [last,middle]; ring)

private theorem gram_dot {R : Type} [Field R] [CharZero R] (x y : Fin 8 → R) :
    gram x y = coords x ⬝ᵥ coords y := by
  simp [gram, LinearMap.mk₂_apply, coords, dotProduct, Fin.sum_univ_eight,last,middle]
  ring

private theorem gram_cast {R : Type} [CommRing R] (x y : Z8) :
    (gram x y : R) = gram (fun i => (x i : R)) (fun i => (y i : R)) := by
  simp [gram, LinearMap.mk₂_apply, last, middle]

private theorem gram_even (x : Z8) : 2 ∣ gram x x := by
  refine ⟨x 0*x 0 + x 0*x 7 + 2*x 7*x 7 - 2*x 7*middle x +
    x 1*middle x + x 2*(x 2+x 3+x 4+x 5+x 6) + x 3*(x 3+x 4+x 5+x 6) +
    x 4*(x 4+x 5+x 6) + x 5*(x 5+x 6) + x 6*x 6, ?_⟩
  simp [gram,LinearMap.mk₂_apply,last,middle]
  ring

set_option maxHeartbeats 1000000 in
private theorem gram_good : Good (gram (R := ℤ)) := by
  have hs : gram.IsSymm (R := ℤ) := by
    constructor
    intro x y
    simp [gram, LinearMap.mk₂_apply]
    ring
  let b := Pi.basisFun ℤ (Fin 8)
  have sur : Function.Surjective (gram (R := ℤ)) := by
    intro l
    let p : Z8 := fun i => l (b i)
    -- Solve the dual equations with d = last x and a = x 0.
    let d := middle p + 4*p 7 - 2*p 0
    let a := p 7 - 2*d
    let x : Z8 := ![a,p 1+d,p 2+d,p 3+d,p 4+d,p 5+d,p 6+d,p 0-2*a]
    have hd : last x = d := by
      simp [x, last, a, d, middle]
      ring
    refine ⟨x,b.ext ?_⟩
    intro i
    change gram x (b i) = p i
    rw [show b i = Pi.single i 1 from Pi.basisFun_apply _ _ _]
    simp only [gram, LinearMap.mk₂_apply, hd]
    fin_cases i <;> norm_num [last, middle, Pi.single_apply, x, a]; ring
  exact ⟨hs,gram_even,OrzechProperty.injective_of_surjective_of_injective
    b.toDualEquiv.toLinearMap gram b.toDualEquiv.injective sur, sur⟩

private theorem gram_signature : integralSignature (gram (R := ℤ)) = 8 := by
  let b := Pi.basisFun ℤ (Fin 8)
  let c := b.baseChange ℝ
  let A := (gram (R := ℤ)).baseChange ℝ
  have hA : A = (gram (R := ℝ)).compl₁₂ c.equivFun.toLinearMap c.equivFun.toLinearMap := by
    apply c.ext
    intro i
    apply c.ext
    intro j
    change A (c i) (c j) = gram (c.equivFun (c i)) (c.equivFun (c j))
    have he (k) : c.equivFun (c k) = fun l => ((b k l : ℤ) : ℝ) := by
      funext l
      simp [Basis.equivFun_self, b, Pi.single_apply, eq_comm]
    rw [he, he, ← gram_cast]
    simp [A,c,zsmul_eq_mul]
  have hp : (A.toQuadraticMap.restrict ⊤).PosDef := by
    intro x hx
    change 0 < A x.val x.val
    rw [hA]
    change 0 < gram (c.equivFun x.val) (c.equivFun x.val)
    rw [gram_dot]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) ?_
    intro h
    have he := coord_zero _ (dotProduct_self_eq_zero.mp h.symm)
    exact hx (Subtype.ext (c.equivFun.map_eq_zero_iff.mp he))
  have h := le_sigPos_of_posDef _ hp
  rw [finrank_top] at h
  have hd : finrank ℝ (ℝ ⊗[ℤ] Z8) = 8 := by simp [Z8]
  have ht := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := A.toQuadraticMap)
  change (sigPos A.toQuadraticMap : ℤ) - sigNeg A.toQuadraticMap = 8
  rw [hd] at h ht
  omega

theorem eight : Eight := by
  refine ⟨indices.1, indices.2, embed, ?_, image, gram, ?_, gram_good, gram_signature⟩
  · apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    have h := coord_zero (fun i => (x i : ℚ)) hx
    funext i
    simpa using congrFun h i
  · intro x y
    rw [gram_cast, gram_dot]
    rfl

end IndexGeometry.TOP08.IntegralSplit
