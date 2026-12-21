import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ExteriorDerivative
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.ExteriorAlgebra
import Batteries.Tactic.OpenPrivate
import Mathlib.GroupTheory.Perm.Fin

open scoped ContDiff Manifold Topology TensorProduct
open Set Filter Equiv

namespace GeoEleven.ExteriorAlgebra

open Specs.GeoEleven.ExteriorAlgebra
open GeoEleven.Forms
open private wedgeFiber_comp from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Forms
open private wedgeFiberCLM from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Forms
open private coefficients_exteriorDerivative_center from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ExteriorDerivative

noncomputable section

abbrev regrade := @regradeValue

theorem wedge_smooth : wedge_smoothType := by
  intro E H M _ _ _ _ _ _ I p q α β hα hβ
  exact GeoEleven.Forms.isSmooth_wedge I hα hβ

theorem pullback_wedge : pullback_wedgeType := by
  intro E F H K M N _ _ _ _ _ _ _ _ _ _ I J p q f α β
  funext x
  exact wedgeFiber_comp (α (f x)) (β (f x)) (mfderiv I J f x)

section Alternation

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

private abbrev Multi (p : ℕ) := MultilinearMap ℝ (fun _ : Fin p => X) ℝ
private abbrev Alt (p : ℕ) := X [⋀^Fin p]→ₗ[ℝ] ℝ

private def blockProduct {p q : ℕ} (A : Multi (X := X) p) (B : Multi (X := X) q) :
    Multi (X := X) (p + q) :=
  ((LinearMap.mul' ℝ ℝ).compMultilinearMap (A.domCoprod B)).domDomCongr finSumFinEquiv

private theorem blockProduct_apply {p q : ℕ} (A : Multi (X := X) p) (B : Multi (X := X) q)
    (v : Fin (p + q) → X) :
    blockProduct A B v = A (v ∘ Fin.castAdd q) * B (v ∘ Fin.natAdd p) := rfl

private def shuffleProduct {p q : ℕ} (A : Alt (X := X) p) (B : Alt (X := X) q) :
    Alt (X := X) (p + q) :=
  (LinearMap.mul' ℝ ℝ).compAlternatingMap ((A.domCoprod B).domDomCongr finSumFinEquiv)

private theorem alternatization_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (T : MultilinearMap ℝ (fun _ : ι => X) ℝ) :
    (T.domDomCongr e).alternatization = T.alternatization.domDomCongr e := by
  ext v
  symm
  simp only [AlternatingMap.domDomCongr_apply, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply]
  apply Fintype.sum_equiv e.permCongr
  intro σ
  rw [Equiv.Perm.sign_permCongr]
  congr 2
  funext i
  simp

/-- Alternating the concatenated blocks gives the shuffle product of their alternations. -/
private theorem shuffleProduct_alternatization {p q : ℕ}
    (A : Multi (X := X) p) (B : Multi (X := X) q) :
    shuffleProduct A.alternatization B.alternatization = (blockProduct A B).alternatization := by
  rw [blockProduct, alternatization_reindex, LinearMap.compMultilinearMap_alternatization,
    MultilinearMap.domCoprod_alternatization]
  rfl

private theorem alternatization_smul {p : ℕ} (c : ℝ) (T : Multi (X := X) p) :
    (c • T).alternatization = c • T.alternatization := by
  ext v
  simp only [MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
    smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun σ _ => smul_comm _ _ _

private theorem exists_alternatization {p : ℕ} (A : Alt (X := X) p) :
    ∃ T : Multi (X := X) p, T.alternatization = A := by
  refine ⟨(p.factorial : ℝ)⁻¹ • A.toMultilinearMap, ?_⟩
  rw [alternatization_smul, AlternatingMap.coe_alternatization, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr p.factorial_ne_zero), one_smul]

private theorem blockProduct_assoc {p q r : ℕ}
    (A : Multi (X := X) p) (B : Multi (X := X) q) (C : Multi (X := X) r) :
    (blockProduct (blockProduct A B) C).domDomCongr (finCongr (Nat.add_assoc p q r)) =
      blockProduct A (blockProduct B C) := by
  ext v
  simp only [MultilinearMap.domDomCongr_apply, blockProduct_apply]
  rw [mul_assoc]
  have hC : ((fun i => v (finCongr (Nat.add_assoc p q r) i)) ∘ Fin.natAdd (p + q)) =
      (v ∘ Fin.natAdd p) ∘ Fin.natAdd q := by
    funext i
    apply congrArg v
    apply Fin.ext
    simp [Fin.val_natAdd, Nat.add_assoc]
  rw [hC]
  rfl

private theorem shuffleProduct_assoc {p q r : ℕ}
    (A : Alt (X := X) p) (B : Alt (X := X) q) (C : Alt (X := X) r) :
    (shuffleProduct (shuffleProduct A B) C).domDomCongr (finCongr (Nat.add_assoc p q r)) =
      shuffleProduct A (shuffleProduct B C) := by
  obtain ⟨a, rfl⟩ := exists_alternatization A
  obtain ⟨b, rfl⟩ := exists_alternatization B
  obtain ⟨c, rfl⟩ := exists_alternatization C
  simp only [shuffleProduct_alternatization, ← alternatization_reindex, blockProduct_assoc]

/-- The block exchange rotates by the length of the right block. -/
private theorem sign_blockFlip (p q : ℕ) :
    Perm.sign ((finAddFlip : Fin (p + q) ≃ Fin (q + p)).trans
      (finCongr (Nat.add_comm q p))) = (-1) ^ (p * q) := by
  by_cases hp : p = 0
  · subst p
    have h : ((finAddFlip : Fin (0 + q) ≃ Fin (q + 0)).trans
        (finCongr (Nat.add_comm q 0))) = Equiv.refl _ := by
      ext i
      simp [finAddFlip_apply_mk_right (Nat.zero_le i.val) i.isLt]
    simp [h]
  let k : Fin (p + q) := ⟨q, by omega⟩
  have h : ((finAddFlip : Fin (p + q) ≃ Fin (q + p)).trans
      (finCongr (Nat.add_comm q p))) = finRotate (p + q) ^ q := by
    have hc := finCycle_eq_finRotate_iterate (k := k)
    rw [← Perm.coe_pow] at hc
    have hk : ((finAddFlip : Fin (p + q) ≃ Fin (q + p)).trans
        (finCongr (Nat.add_comm q p))) = finCycle k := by
      ext i
      simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finCycle_apply, Fin.val_add]
      change (finAddFlip i).val = (i.val + q) % (p + q)
      by_cases hi : i.val < p
      · rw [finAddFlip_apply_mk_left hi i.isLt, Nat.mod_eq_of_lt (by omega)]
        simp [Nat.add_comm]
      · rw [finAddFlip_apply_mk_right (by omega) i.isLt, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)]
        simp
        omega
    rw [hk]
    exact DFunLike.coe_injective hc
  rw [h, map_pow, sign_finRotate, ← pow_mul]
  by_cases hq : q = 0
  · simp [hq]
  have hn : (p + q - 1) * q = p * q + (q - 1) * q := by
    rw [show p + q - 1 = p + (q - 1) by omega, Nat.add_mul]
  rw [hn, pow_add]
  suffices he : Even ((q - 1) * q) by rw [he.neg_one_pow, mul_one]
  rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]
  omega

private theorem blockProduct_flip {p q : ℕ} (A : Multi (X := X) p) (B : Multi (X := X) q) :
    (blockProduct A B).domDomCongr (finAddFlip : Fin (p + q) ≃ Fin (q + p)) =
      blockProduct B A := by
  ext v
  rw [MultilinearMap.domDomCongr_apply, blockProduct_apply, blockProduct_apply, mul_comm]
  congr 2
  · funext i
    exact congrArg v (finAddFlip_apply_natAdd i p)
  · funext i
    exact congrArg v (finAddFlip_apply_castAdd i q)

private theorem shuffleProduct_comm {p q : ℕ} (A : Alt (X := X) p) (B : Alt (X := X) q) :
    (shuffleProduct A B).domDomCongr (finCongr (Nat.add_comm p q)) =
      ((-1 : ℝ) ^ (p * q)) • shuffleProduct B A := by
  obtain ⟨a, rfl⟩ := exists_alternatization A
  obtain ⟨b, rfl⟩ := exists_alternatization B
  rw [shuffleProduct_alternatization, shuffleProduct_alternatization]
  rw [← blockProduct_flip a b, alternatization_reindex]
  let σ : Perm (Fin (q + p)) := (finAddFlip : Fin (q + p) ≃ Fin (p + q)).trans
    (finCongr (Nat.add_comm p q))
  have he : (finAddFlip : Fin (p + q) ≃ Fin (q + p)).trans σ =
      finCongr (Nat.add_comm p q) := by
    have hi : (finAddFlip : Fin (p + q) ≃ Fin (q + p)).symm = finAddFlip := by
      rfl
    calc
      _ = (finAddFlip : Fin (p + q) ≃ Fin (q + p)).trans
          ((finAddFlip : Fin (p + q) ≃ Fin (q + p)).symm.trans
            (finCongr (Nat.add_comm p q))) := by rw [hi]
      _ = _ := by ext i; simp
  rw [← he, AlternatingMap.domDomCongr_trans, AlternatingMap.domDomCongr_perm]
  have hs : Perm.sign σ = (-1) ^ (p * q) := by
    simpa [σ, Nat.mul_comm] using sign_blockFlip q p
  rw [hs]
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  rfl

private theorem shuffleProduct_one {p : ℕ} (A : Alt (X := X) p) :
    shuffleProduct A (AlternatingMap.constOfIsEmpty ℝ X (Fin 0) 1) = A := by
  obtain ⟨a, rfl⟩ := exists_alternatization A
  let e : Alt (X := X) 0 := AlternatingMap.constOfIsEmpty ℝ X (Fin 0) 1
  have he : e.toMultilinearMap.alternatization = e := by
    rw [AlternatingMap.coe_alternatization]
    simp
  change shuffleProduct a.alternatization e = a.alternatization
  rw [← he, shuffleProduct_alternatization]
  congr 1
  ext v
  rw [blockProduct_apply]
  change a v * 1 = a v
  exact mul_one _

private def shuffleBilinear {p q : ℕ} :
    Alt (X := X) p →ₗ[ℝ] Alt (X := X) q →ₗ[ℝ] Alt (X := X) (p + q) := by
  refine LinearMap.mk₂ ℝ shuffleProduct ?_ ?_ ?_ ?_
  all_goals
    intros
    simp only [shuffleProduct, ← AlternatingMap.domCoprod'_apply, TensorProduct.add_tmul,
      TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      map_add, map_smul, AlternatingMap.domDomCongr_add, AlternatingMap.domDomCongr_smul,
      LinearMap.compAlternatingMap_add, LinearMap.compAlternatingMap_smul]

private theorem shuffle_smul {p q : ℕ} (c : ℝ) (A : Alt (X := X) p) (B : Alt (X := X) q) :
    shuffleProduct (c • A) B = c • shuffleProduct A B :=
  LinearMap.congr_fun (shuffleBilinear.map_smul c A) B

private theorem shuffle_sum_left {ι : Type*} [Fintype ι] {p q : ℕ}
    (A : ι → Alt (X := X) p) (B : Alt (X := X) q) :
    shuffleProduct (∑ i, A i) B = ∑ i, shuffleProduct (A i) B :=
  map_sum (shuffleBilinear.flip B) A Finset.univ

private theorem shuffle_sum_right {ι : Type*} [Fintype ι] {p q : ℕ}
    (A : Alt (X := X) p) (B : ι → Alt (X := X) q) :
    shuffleProduct A (∑ i, B i) = ∑ i, shuffleProduct A (B i) :=
  map_sum (shuffleBilinear A) B Finset.univ

private def castAlt {p q : ℕ} (h : p = q) (A : Alt (X := X) p) : Alt (X := X) q := h ▸ A

private theorem castAlt_eq {p q : ℕ} (h : p = q) (A : Alt (X := X) p) :
    castAlt h A = A.domDomCongr (finCongr h) := by
  subst q
  rfl

private theorem castAlt_trans {p q r : ℕ} (h : p = q) (k : q = r) (A : Alt (X := X) p) :
    castAlt k (castAlt h A) = castAlt (h.trans k) A := by
  subst q r
  rfl

private theorem castAlt_sum {ι : Type*} [Fintype ι] {p q : ℕ} (h : p = q)
    (A : ι → Alt (X := X) p) :
    castAlt h (∑ i, A i) = ∑ i, castAlt h (A i) := by
  subst q
  rfl

private theorem castAlt_smul {p q : ℕ} (h : p = q) (c : ℝ) (A : Alt (X := X) p) :
    castAlt h (c • A) = c • castAlt h A := by
  subst q
  rfl

private theorem shuffle_cast_left {p p' q : ℕ} (h : p = p')
    (A : Alt (X := X) p) (B : Alt (X := X) q) :
    shuffleProduct (castAlt h A) B = castAlt (congrArg (· + q) h) (shuffleProduct A B) := by
  subst p'
  rfl

private theorem shuffle_cast_right {p q q' : ℕ} (h : q = q')
    (A : Alt (X := X) p) (B : Alt (X := X) q) :
    shuffleProduct A (castAlt h B) = castAlt (congrArg (p + ·) h) (shuffleProduct A B) := by
  subst q'
  rfl

private def prepend {p : ℕ} (L : X →ₗ[ℝ] ℝ) (A : Alt (X := X) p) : Alt (X := X) (p + 1) :=
  castAlt (Nat.add_comm 1 p) (shuffleProduct ((AlternatingMap.ofSubsingleton ℝ X ℝ (0 : Fin 1) L)) A)

private theorem prepend_add {p : ℕ} (L : X →ₗ[ℝ] ℝ) (A B : Alt (X := X) p) :
    prepend L (A + B) = prepend L A + prepend L B := by
  unfold prepend
  let l := AlternatingMap.ofSubsingleton ℝ X ℝ (0 : Fin 1) L
  have h : shuffleProduct l (A + B) = shuffleProduct l A + shuffleProduct l B :=
    (shuffleBilinear l).map_add A B
  change castAlt _ (shuffleProduct l (A + B)) =
    castAlt _ (shuffleProduct l A) + castAlt _ (shuffleProduct l B)
  rw [h]
  simp only [castAlt_eq, AlternatingMap.domDomCongr_add]

/-- The product with a one-form is the signed sum over its choice of slot. -/
private theorem prepend_apply {p : ℕ} (L : X →ₗ[ℝ] ℝ) (A : Alt (X := X) p)
    (v : Fin (p + 1) → X) :
    prepend L A v = ∑ i : Fin (p + 1), (-1 : ℝ) ^ i.val * (L (v i) * A (i.removeNth v)) := by
  obtain ⟨a, rfl⟩ := exists_alternatization A
  have hL : (AlternatingMap.ofSubsingleton ℝ X ℝ (0 : Fin 1) L).toMultilinearMap.alternatization = (AlternatingMap.ofSubsingleton ℝ X ℝ (0 : Fin 1) L) := by
    rw [AlternatingMap.coe_alternatization]
    simp
  unfold prepend
  conv_lhs => rw [← hL]
  rw [shuffleProduct_alternatization, castAlt_eq, ← alternatization_reindex]
  have hv (w : Fin (p + 1) → X) :
      ((blockProduct (AlternatingMap.ofSubsingleton ℝ X ℝ (0 : Fin 1) L).toMultilinearMap a).domDomCongr
        (finCongr (Nat.add_comm 1 p))) w = L (w 0) * a (w ∘ Fin.succ) := by
    rw [MultilinearMap.domDomCongr_apply, blockProduct_apply]
    change L (w 0) * a _ = L (w 0) * a _
    apply congrArg (L (w 0) * ·)
    apply congrArg (fun u => a u)
    funext i
    apply congrArg w
    apply Fin.ext
    exact Nat.one_add i.val
  rw [MultilinearMap.alternatization_apply]
  change (∑ σ : Perm (Fin (p + 1)), σ.sign •
    ((blockProduct (AlternatingMap.ofSubsingleton ℝ X ℝ (0 : Fin 1) L).toMultilinearMap a).domDomCongr
      (finCongr (Nat.add_comm 1 p))) (v ∘ σ)) = _
  simp only [hv]
  cases p with
  | zero =>
    simpa [MultilinearMap.alternatization_apply, Function.comp_def] using
      (congrArg (fun u : Fin 0 → X => L (v 0) * a u)
        (Subsingleton.elim (fun i => v i.succ) (Fin.tail v)))
  | succ n =>
    rw [← Equiv.sum_comp (Perm.decomposeFin' (n := n)).symm]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [MultilinearMap.alternatization_apply, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Perm.decomposeFin'_symm, Perm.sign_decomposeFin'Symm, Perm.decomposeFin'Symm_zero,
      Function.comp_apply, Fin.removeNth, MultilinearMap.domDomCongr_apply,
      Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    have he : (v ∘ ⇑(Perm.decomposeFin'Symm i σ)) ∘ Fin.succ =
        fun j => v (i.succAbove (σ j)) := by
      funext j
      exact congrArg v (Perm.decomposeFin'Symm_succ i σ j)
    rw [he]
    ring

private theorem prepend_shuffle_left {p q : ℕ} (L : X →ₗ[ℝ] ℝ)
    (A : Alt (X := X) p) (B : Alt (X := X) q) :
    prepend L (shuffleProduct A B) =
      castAlt (by omega : (p + 1) + q = (p + q) + 1) (shuffleProduct (prepend L A) B) := by
  unfold prepend
  rw [← shuffleProduct_assoc, ← castAlt_eq, shuffle_cast_left, castAlt_trans, castAlt_trans]

private theorem prepend_shuffle_right {p q : ℕ} (L : X →ₗ[ℝ] ℝ)
    (A : Alt (X := X) p) (B : Alt (X := X) q) :
    prepend L (shuffleProduct A B) = (-1 : ℝ) ^ p • shuffleProduct A (prepend L B) := by
  unfold prepend
  rw [← shuffleProduct_assoc, ← castAlt_eq, castAlt_trans]
  have h := shuffleProduct_comm (AlternatingMap.ofSubsingleton ℝ X ℝ (0 : Fin 1) L) A
  rw [← castAlt_eq, Nat.one_mul] at h
  calc
    _ = castAlt (by omega : (p + 1) + q = (p + q) + 1)
        (shuffleProduct (castAlt (Nat.add_comm 1 p)
          (shuffleProduct (AlternatingMap.ofSubsingleton ℝ X ℝ (0 : Fin 1) L) A)) B) := by
      rw [shuffle_cast_left, castAlt_trans]
    _ = _ := by
      rw [h, shuffle_smul, castAlt_smul, shuffle_cast_right, ← shuffleProduct_assoc,
        ← castAlt_eq, castAlt_trans]

end Alternation

section Coordinate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem alternatize_basis {ι : Type*} [Fintype ι] {p : ℕ}
    (b : Module.Basis ι ℝ E) (D : E →L[ℝ] E [⋀^Fin p]→L[ℝ] ℝ) :
    (ContinuousAlternatingMap.alternatizeUncurryFin D).toAlternatingMap =
      ∑ i, prepend (b.coord i) (D (b i)).toAlternatingMap := by
  classical
  ext v
  simp only [ContinuousAlternatingMap.coe_toAlternatingMap,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, sum_apply, prepend_apply,
    ← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  congr 1
  calc
    D (v j) (j.removeNth v) = D (∑ i, (b.repr (v j) i) • b i) (j.removeNth v) :=
      congrArg (fun x => D x (j.removeNth v)) (b.sum_repr (v j)).symm
    _ = _ := by
      simp only [map_sum, map_smul, ContinuousAlternatingMap.sum_apply]
      rfl

set_option maxHeartbeats 600000 in
private theorem extDerivWithin_wedge {p q : ℕ} {s : Set E} {x : E}
    {A : E → E [⋀^Fin p]→L[ℝ] ℝ} {B : E → E [⋀^Fin q]→L[ℝ] ℝ}
    (hs : UniqueDiffWithinAt ℝ s x) (hA : DifferentiableWithinAt ℝ A s x)
    (hB : DifferentiableWithinAt ℝ B s x) :
    (extDerivWithin (fun y => wedgeFiber (A y) (B y)) s x).toAlternatingMap =
      castAlt (by omega : (p + 1) + q = (p + q) + 1)
        (shuffleProduct (extDerivWithin A s x).toAlternatingMap (B x).toAlternatingMap) +
      (-1 : ℝ) ^ p •
        shuffleProduct (A x).toAlternatingMap (extDerivWithin B s x).toAlternatingMap := by
  classical
  let b := Module.finBasis ℝ E
  let W : (E [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ]
      ((E [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin (p + q)]→L[ℝ] ℝ)) :=
    wedgeFiberCLM (E := E) p q
  have hWAt : HasFDerivAt (⇑W) W (A x) := by
    exact ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
      (F := (E [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin (p + q)]→L[ℝ] ℝ)) W
  have hW : HasFDerivWithinAt (fun y => W (A y)) (W.comp (fderivWithin ℝ A s x)) s x := by
    exact HasFDerivAt.comp_hasFDerivWithinAt
      (G := (E [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin (p + q)]→L[ℝ] ℝ))
      x hWAt hA.hasFDerivWithinAt
  have hD := (hW.clm_apply hB.hasFDerivWithinAt).fderivWithin hs
  change fderivWithin ℝ (fun y => wedgeFiber (A y) (B y)) s x = _ at hD
  simp only [extDerivWithin, alternatize_basis b, hD]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousAlternatingMap.toAlternatingMap_add]
  change (∑ i, prepend (b.coord i)
    (shuffleProduct (A x).toAlternatingMap ((fderivWithin ℝ B s x) (b i)).toAlternatingMap +
     shuffleProduct ((fderivWithin ℝ A s x) (b i)).toAlternatingMap (B x).toAlternatingMap)) = _
  simp only [prepend_add, Finset.sum_add_distrib, shuffle_sum_left, shuffle_sum_right, castAlt_sum,
    Finset.smul_sum]
  refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact Finset.sum_congr rfl fun i _ => prepend_shuffle_left _ _ _
  · exact Finset.sum_congr rfl fun i _ => prepend_shuffle_right _ _ _

end Coordinate

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H)

private theorem regrade_apply {p q : ℕ} (h : p = q) (α : Form (M := M) I p ℝ)
    (x : M) (v : Fin q → TangentSpace I x) :
    regrade I h α x v = α x (v ∘ finCongr h) := by
  subst q
  rfl

theorem wedge_assoc : wedge_assocType := by
  intro E H M _ _ _ _ _ I p q r α β γ
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [regrade_apply]
  exact DFunLike.congr_fun (shuffleProduct_assoc (α x).toAlternatingMap
    (β x).toAlternatingMap (γ x).toAlternatingMap) v

theorem wedge_comm : wedge_commType := by
  intro E H M _ _ _ _ _ I p q α β
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [regrade_apply]
  exact DFunLike.congr_fun (shuffleProduct_comm (α x).toAlternatingMap
    (β x).toAlternatingMap) v

theorem wedge_one : wedge_oneType := by
  intro E H M _ _ _ _ _ I p α
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  exact DFunLike.congr_fun (shuffleProduct_one (α x).toAlternatingMap) v

theorem one_wedge : one_wedgeType := by
  intro E H M _ _ _ _ _ I p α
  rw [wedge_comm I (ofFunction I (fun _ => 1)) α, Nat.zero_mul, pow_zero, one_smul,
    wedge_one I α]

/-- The constant unit is smooth also in a chart with boundary. -/
theorem isSmooth_unit : isSmooth_unitType := by
  intro E H M _ _ _ _ _ I
  apply (GeoEleven.Forms.isSmooth_ofFunction_iff I _).2
  intro a z hz
  exact ⟨univ, fun _ => 1, isOpen_univ, mem_univ _, contDiff_const.contDiffOn,
    fun _ _ => rfl, rfl⟩

private theorem coefficients_wedge {p q : ℕ} (α : Form (M := M) I p ℝ)
    (β : Form (M := M) I q ℝ) (a : M) (z : E) :
    coefficients I (wedge I α β) a z =
      wedgeFiber (coefficients I α a z) (coefficients I β a z) :=
  wedgeFiber_comp _ _ _

theorem exteriorDerivative_wedge : exteriorDerivative_wedgeType := by
  intro E H M _ _ _ _ _ _ I _ p q α β hα hβ
  funext x
  let c := extChartAt I x
  have hx : c x ∈ c.target := mem_extChartAt_target x
  have hs : UniqueDiffWithinAt ℝ c.target (c x) := uniqueDiffOn_extChartAt_target x _ hx
  have hdα := (GeoEleven.smoothExtensionAt_contDiffWithinAt (hα x (c x) hx)).differentiableWithinAt
    (by simp)
  have hdβ := (GeoEleven.smoothExtensionAt_contDiffWithinAt (hβ x (c x) hx)).differentiableWithinAt
    (by simp)
  have h := extDerivWithin_wedge hs hdα hdβ
  rw [show (fun y => wedgeFiber (coefficients I α x y) (coefficients I β x y)) =
      coefficients I (wedge I α β) x from (funext (coefficients_wedge I α β x)).symm,
    ← coefficients_exteriorDerivative_center, ← coefficients_exteriorDerivative_center,
    ← coefficients_exteriorDerivative_center, castAlt_eq] at h
  change (coefficients I (exteriorDerivative I (wedge I α β)) x (c x)).toAlternatingMap =
    (wedgeFiber (coefficients I (exteriorDerivative I α) x (c x)) (coefficients I β x (c x)) :
      E [⋀^Fin ((p + 1) + q)]→L[ℝ] ℝ).toAlternatingMap.domDomCongr
      (finCongr (by omega : (p + 1) + q = (p + q) + 1)) +
    (-1 : ℝ) ^ p •
      (wedgeFiber (coefficients I α x (c x))
        (coefficients I (exteriorDerivative I β) x (c x))).toAlternatingMap at h
  rw [← coefficients_wedge, ← coefficients_wedge] at h
  have hcenter {k : ℕ} (η : Form (M := M) I k ℝ) (u : Fin k → TangentSpace I x) :
      coefficients I η x (c x) (mvfderiv I c x ∘ u) = η x u := by
    change η (c.symm (c x)) (fun i =>
      mfderivWithin 𝓘(ℝ, E) I c.symm (range I) (c x) (mvfderiv I c x (u i))) = η x u
    rw [c.left_inv (mem_extChartAt_source x)]
    apply congrArg (fun v => η x v)
    funext i
    exact DFunLike.congr_fun (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
      (I := I) (mem_extChartAt_source x)) (u i)
  apply ContinuousAlternatingMap.ext
  intro v
  have hv := DFunLike.congr_fun h (mvfderiv I c x ∘ v)
  simp only [add_apply, smul_apply, AlternatingMap.domDomCongr_apply,
    ContinuousAlternatingMap.coe_toAlternatingMap] at hv
  change coefficients I (exteriorDerivative I (wedge I α β)) x (c x) (mvfderiv I c x ∘ v) =
    coefficients I (wedge I (exteriorDerivative I α) β) x (c x)
      (mvfderiv I c x ∘ (v ∘ finCongr (by omega : (p + 1) + q = (p + q) + 1))) +
    (-1 : ℝ) ^ p •
      coefficients I (wedge I α (exteriorDerivative I β)) x (c x) (mvfderiv I c x ∘ v) at hv
  simp only [hcenter] at hv
  change exteriorDerivative I (wedge I α β) x v =
    regrade I (by omega : (p + 1) + q = (p + q) + 1) (wedge I (exteriorDerivative I α) β) x v +
    (-1 : ℝ) ^ p • wedge I α (exteriorDerivative I β) x v
  rw [regrade_apply]
  exact hv

end Manifold

end

end GeoEleven.ExteriorAlgebra
