import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RegularDeterminant
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegDepth
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.RegularLocalLocalization
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
open Matrix LinearMap Module
namespace GeoVolumeTwo.RegularDeterminant
universe u
variable {A K : Type u} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
variable {m n k l : Type} [Fintype m] [Fintype n] [Fintype k] [Fintype l]
set_option linter.unusedSectionVars false

def Good (D : Matrix m n A) (L : Matrix n k A) : Prop :=
  Function.Injective (D * L).mulVecLin ∧ range (D * L).mulVecLin = range D.mulVecLin

lemma good_exists [IsPrincipalIdealRing A] (D : Matrix m n A) :
    ∃ L : Matrix n (Fin D.rank) A, Good D L := by
  let Z := range D.mulVecLin
  let b := Module.finBasis A Z
  choose v hv using fun i => (b i).property
  let L : Matrix n (Fin D.rank) A := Matrix.of fun a i => v i a
  have eq : (D * L).col = Z.subtype ∘ b := by
    funext i
    exact hv i
  refine ⟨L, mulVec_injective_iff.mpr ?_, ?_⟩
  · rw [eq]
    exact b.linearIndependent.map' _ (ker_eq_bot.mpr Z.subtype_injective)
  · erw [range_mulVecLin, eq, Set.range_comp, ← Submodule.map_span, b.span_eq,
      Submodule.map_top, Submodule.range_subtype]

lemma factor {B : Matrix m k A} {D : Matrix m n A}
    (h : range D.mulVecLin ≤ range B.mulVecLin) : ∃ P : Matrix k n A, B * P = D := by
  classical
  have aux (i : n) : D.col i ∈ range B.mulVecLin := by
    apply h
    exact ⟨Pi.single i 1, mulVec_single_one D i⟩
  choose v hv using aux
  exact ⟨Matrix.of fun a i => v i a, Matrix.ext fun a i => congrFun (hv i) a⟩

lemma range_mul_le (B : Matrix m k A) (P : Matrix k n A) :
    range (B * P).mulVecLin ≤ range B.mulVecLin := by
  rw [mulVecLin_mul]
  exact range_comp_le_range _ _

lemma Good.extend (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
    {D : Matrix m n A} {L : Matrix n k A} (h : Good D L) :
    Good (D.map (algebraMap A K)) (L.map (algebraMap A K)) := by
  constructor
  · rw [← Matrix.map_mul]
    let f : (m → A) →ₗ[A] (m → K) :=
      { toFun := fun v i => algebraMap A K (v i)
        map_add' := by intros; ext; simp
        map_smul' := by intros; ext; simp [Algebra.smul_def] }
    have hf : Function.Injective f := fun _ _ e =>
      funext fun i => IsFractionRing.injective A K (congrFun e i)
    apply mulVec_injective_iff.mpr
    exact (LinearIndependent.iff_fractionRing A K).mp
      ((mulVec_injective_iff.mp h.1).map' f (ker_eq_bot.mpr hf))
  · refine le_antisymm (range_mul_le _ _) ?_
    obtain ⟨P, hP⟩ := factor h.2.ge
    have e := congrArg (fun M => Matrix.map M (algebraMap A K)) hP
    simp only [Matrix.map_mul] at e
    conv => lhs; rw [← e]
    exact range_mul_le ((D.map (algebraMap A K)) * L.map (algebraMap A K))
      (P.map (algebraMap A K))

lemma Good.card {D : Matrix m n A} {L : Matrix n k A} (h : Good D L) :
    D.rank = Fintype.card k := by
  rw [Matrix.rank, ← h.2, finrank_range_of_inj h.1, Module.finrank_pi]

lemma Good.exists_fin [IsPrincipalIdealRing A] (D : Matrix m n A) (a : ℕ)
    (e : a = D.rank) : ∃ L : Matrix n (Fin a) A, Good D L := by
  subst a
  exact good_exists D

lemma block_inj {D : Matrix m n A} {L : Matrix n k A} {B : Matrix n l A}
    (h : Good D L) (hb : Function.Injective B.mulVecLin) (hz : D * B = 0) :
    Function.Injective (fromCols B L).mulVec := by
  intro x y e
  rw [fromCols_mulVec, fromCols_mulVec] at e
  have t := congrArg D.mulVec e
  simp only [mulVec_add, mulVec_mulVec, hz, zero_mulVec, zero_add] at t
  have ht : x ∘ Sum.inr = y ∘ Sum.inr := h.1 t
  rw [ht] at e
  have hs : x ∘ Sum.inl = y ∘ Sum.inl := hb (add_right_cancel e)
  exact funext (Sum.rec (congrFun hs) (congrFun ht))

lemma reindex_inj {B : Matrix m n A} (e : m ≃ n) (hb : Function.Injective B.mulVec) :
    Function.Injective (Matrix.reindex e (Equiv.refl _) B).mulVec := by
  intro x y h
  apply hb
  funext i
  have t := congrFun h (e i)
  change (B *ᵥ x) (e.symm (e i)) = (B *ᵥ y) (e.symm (e i)) at t
  rwa [e.symm_apply_apply] at t

variable {R : Type u} [CommRing R] [IsDomain R]
namespace Based
variable (C : Based R) (h : C.Exact)
lemma dsq (S : Type u) [CommRing S] [Algebra R S] (i : ℕ) :
    C.D S i * C.D S (i+1) = 0 := by
  unfold D
  rw [← Matrix.map_mul, C.sq]
  ext; simp

lemma exists_valid : ∃ L, C.Valid L := by
  choose L hL using fun i => good_exists (C.F i)
  exact ⟨L, hL⟩

lemma det_ne {L : C.Lifts} (hl : C.Valid L) (i : ℕ) : (C.block h L i).det ≠ 0 := by
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  apply reindex_inj
  apply block_inj (show Good _ _ from hl i) (hl (i+1)).1
  rw [← Matrix.mul_assoc, show C.F i * C.F (i+1) = 0 from C.dsq _ i, Matrix.zero_mul]

lemma change {L M : C.Lifts} (hl : C.Valid L) (hm : C.Valid M) :
    ∃ T : ∀ i, Matrix (Fin (C.r i)) (Fin (C.r i)) (FractionRing R),
      ∀ i, (C.block h M i).det = (C.block h L i).det * ((T (i+1)).det * (T i).det) := by
  choose T ht using fun i => factor ((hm i).2.trans (hl i).2.symm).le
  refine ⟨T, fun i => ?_⟩
  have hr : range (M i - L i * T i).mulVecLin ≤
      range (C.F (i+1) * L (i+1)).mulVecLin := by
    rw [(hl _).2, h i, range_le_ker_iff, ← mulVecLin_mul, Matrix.mul_sub,
      ← Matrix.mul_assoc, ht, sub_self, mulVecLin_zero]
  obtain ⟨P,hp⟩ := factor hr
  let U := fromBlocks (T (i+1)) P 0 (T i)
  have eq : C.block h M i = C.block h L i * U := by
    unfold block
    have a : fromCols (C.F (i+1) * M (i+1)) (M i) =
        fromCols (C.F (i+1) * L (i+1)) (L i) * U := by
      unfold U
      rw [fromCols_mul_fromBlocks, ht, Matrix.mul_zero, add_zero, hp, sub_add_cancel]
    rw [a]
    exact Matrix.submatrix_mul (fromCols (C.F (i+1) * L (i+1)) (L i)) U (C.rows h i).symm _root_.id _root_.id Function.bijective_id
  rw [eq, Matrix.det_mul, det_fromBlocks_zero₂₁]

lemma independent {L M : C.Lifts} (hl : C.Valid L) (hm : C.Valid M) :
    C.torsion h L = C.torsion h M := by
  obtain ⟨T, ht⟩ := C.change h hl hm
  have nz (i : ℕ) : (T i).det ≠ 0 := by
    intro e
    apply C.det_ne h hm i
    rw [ht, e, mul_zero, mul_zero]
  have start : C.r 0 = 0 := by
    simpa [C.low, r] using (C.F 0).rank_le_card_height
  have last : C.r C.N = 0 := by
    simpa [C.high _ (Nat.lt_succ_self C.N), r] using (C.F C.N).rank_le_card_width
  have edge (i : ℕ) (e : C.r i = 0) : (T i).det = 1 := by
    let : IsEmpty (Fin (C.r i)) := by rw [e]; infer_instance
    exact det_isEmpty
  have tel (a : ℕ) :
      (∏ i ∈ Finset.range a, ((T (i+1)).det * (T i).det) ^ ((-1 : ℤ)^i)) =
        ((T a).det ^ ((-1 : ℤ)^a))⁻¹ := by
    induction a with
    | zero => simp [edge 0 start]
    | succ a ih =>
      rw [Finset.prod_range_succ, ih, mul_zpow, pow_succ, mul_neg_one, zpow_neg,
        inv_inv, mul_comm ((T (a+1)).det ^ _), inv_mul_cancel_left₀ (zpow_ne_zero _ (nz a))]
  unfold torsion
  simp only [ht, mul_zpow, Finset.prod_mul_distrib] at tel ⊢
  rw [tel C.N, edge _ last, one_zpow, inv_one, mul_one]

end Based

lemma ord_prod (a : n → A) (ha : ∀ i, a i ≠ 0) (s : Finset n) :
    Ring.ord A (∏ i ∈ s, a i) = ∑ i ∈ s, Ring.ord A (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      Ring.ord_mul' A (mem_nonZeroDivisors_of_ne_zero (ha i)), ih]

open Submodule in
lemma ord_coker [IsPrincipalIdealRing A] [DecidableEq n] (M : Matrix n n A)
    (hi : Function.Injective M.mulVec) :
    Ring.ord A M.det = Module.length A ((n → A) ⧸ range M.mulVecLin) := by
  let N := range M.mulVecLin
  let e : (n → A) ≃ₗ[A] N := LinearEquiv.ofInjective M.mulVecLin hi
  let b := Pi.basisFun A n
  have h : finrank A N = finrank A (n → A) := e.symm.finrank_eq
  let a := smithNormalFormCoeffs b h
  let c := smithNormalFormTopBasis b h
  let d := smithNormalFormBotBasis b h
  let g := c.equiv d (Equiv.refl _)
  let f := N.subtype.comp g.toLinearMap
  have ha (i : n) : f (c i) = a i • c i := by
    change (c.equiv d (Equiv.refl _) (c i) : N).val = _
    rw [Basis.equiv_apply, Equiv.refl_apply]
    exact smithNormalFormBotBasis_def b h i
  have hf : LinearMap.toMatrix c c f = Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply, ha, map_smul, Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    by_cases he : i = j
    · rw [he, Matrix.diagonal_apply_eq, Finsupp.single_eq_same]
    · rw [Matrix.diagonal_apply_ne _ he, Finsupp.single_eq_of_ne he]
  have he : Matrix.toLin' M = N.subtype.comp e.toLinearMap := by ext; rfl
  rw [← LinearMap.det_toLin', he,
    Ring.ord_eq_of_associated (LinearMap.associated_det_comp_equiv N.subtype e g),
    ← LinearMap.det_toMatrix c f, hf, Matrix.det_diagonal,
    ord_prod a (smithNormalFormCoeffs_ne_zero b h),
    (quotientEquivPiSpan N b h).length_eq, Module.length_pi_of_fintype]
  rfl

/-- Modulo lifts every class has a cycle representative. The only cycles
killed by the enlarged presentation are the boundaries. -/
lemma block_length [IsPrincipalIdealRing A] [DecidableEq l] [DecidableEq k]
    {D : Matrix m n A} {L : Matrix n k A} {B : Matrix n l A}
    (h : Good D L) (hb : Function.Injective B.mulVecLin) (hz : D * B = 0)
    (e : n ≃ l ⊕ k) :
    Ring.ord A (Matrix.reindex e (Equiv.refl _) (fromCols B L)).det =
      Module.length A (ker D.mulVecLin ⧸ (range B.mulVecLin).comap (ker D.mulVecLin).subtype) := by
  let Z := ker D.mulVecLin
  let M := Matrix.reindex e (Equiv.refl _) (fromCols B L)
  let P := range M.mulVecLin
  let E := LinearEquiv.funCongrLeft A A e.symm
  let f := P.mkQ.comp (E.toLinearMap.comp Z.subtype)
  have eq (v : l ⊕ k → A) :
      M.mulVecLin v = E (B *ᵥ (v ∘ Sum.inl) + L *ᵥ (v ∘ Sum.inr)) := by
    rw [← fromCols_mulVec]; rfl
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective P y
    obtain ⟨x,rfl⟩ := E.surjective w
    have hd : D *ᵥ x ∈ range (D * L).mulVecLin := by rw [h.2]; exact ⟨x,rfl⟩
    obtain ⟨t,ht⟩ := hd
    have hx : x - L *ᵥ t ∈ Z := by
      change D *ᵥ (x - L *ᵥ t) = 0
      rw [mulVec_sub, mulVec_mulVec, show (D * L) *ᵥ t = _ from ht, sub_self]
    refine ⟨⟨x - L *ᵥ t,hx⟩, ?_⟩
    change Submodule.Quotient.mk (E (x - L *ᵥ t)) = _
    symm
    apply (Submodule.Quotient.eq P).mpr
    refine ⟨Sum.elim 0 t, ?_⟩
    change E ((fromCols B L) *ᵥ Sum.elim 0 t) = E x - E (x - L *ᵥ t)
    rw [fromCols_mulVec_sumElim, mulVec_zero, zero_add, ← map_sub, sub_sub_cancel]
  have hk : ker f = (range B.mulVecLin).comap Z.subtype := by
    ext x
    rw [mem_ker]
    change Submodule.Quotient.mk (E x.val) = 0 ↔ x.val ∈ range B.mulVecLin
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨v,hv⟩
      rw [eq, E.injective.eq_iff] at hv
      have hx : D *ᵥ x.val = 0 := x.property
      rw [← hv, mulVec_add, mulVec_mulVec, hz, zero_mulVec, zero_add, mulVec_mulVec] at hx
      have ht : v ∘ Sum.inr = 0 := h.1 (hx.trans (mulVec_zero _).symm)
      rw [ht, mulVec_zero, add_zero] at hv
      exact ⟨_,hv⟩
    · rintro ⟨v,hv⟩
      refine ⟨Sum.elim v 0, ?_⟩
      change E ((fromCols B L) *ᵥ Sum.elim v 0) = _
      rw [fromCols_mulVec_sumElim, mulVec_zero, add_zero, show B *ᵥ v = _ from hv]
  rw [ord_coker M (reindex_inj e (block_inj h hb hz)),
    ← (quotKerEquivOfSurjective f hs).length_eq, hk]

lemma signed_prod (a : ℕ → ℤ) (N : ℕ) :
    (∏ i ∈ Finset.range N, (↑(Multiplicative.ofAdd (a i)) : WithZero (Multiplicative ℤ)) ^
      ((-1 : ℤ)^i)) = ↑(Multiplicative.ofAdd (∑ i ∈ Finset.range N, (-1 : ℤ)^i * a i)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, ← WithZero.coe_zpow,
      ← WithZero.coe_mul, ofAdd_add, ← smul_eq_mul ((-1 : ℤ)^n) (a n), ofAdd_zsmul]

namespace Based
variable (C : Based R) (h : C.Exact) (p : Ideal R) [p.IsPrime]
lemma D_map (i : ℕ) :
    (C.D (Localization.AtPrime p) i).map (algebraMap _ (FractionRing R)) = C.F i := by
  ext a b
  exact (IsScalarTower.algebraMap_apply R (Localization.AtPrime p) (FractionRing R) _).symm

lemma local_lifts [IsPrincipalIdealRing (Localization.AtPrime p)] (i : ℕ) :
    ∃ L : Matrix (Fin (C.n (i+1))) (Fin (C.r i)) (Localization.AtPrime p),
      Good (C.D (Localization.AtPrime p) i) L := by
  apply Good.exists_fin
  obtain ⟨L,hl⟩ := good_exists (C.D (Localization.AtPrime p) i)
  have hc := (hl.extend (FractionRing R)).card
  rw [C.D_map p, Fintype.card_fin] at hc
  exact hc

lemma local_formula [IsNoetherianRing R] [IsPrincipalIdealRing (Localization.AtPrime p)]
    (hp : p.height = 1) :
    ∃ M : C.Lifts, C.Valid M ∧ ∀ i, C.len p i ≠ ⊤ ∧
      order p hp (C.block h M i).det = ↑(Multiplicative.ofAdd ((C.len p i).toNat : ℤ)) := by
  let : Ring.KrullDimLE 1 (Localization.AtPrime p) := Ring.krullDimLE_iff.mpr (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, hp]; exact le_rfl)
  let φ := algebraMap (Localization.AtPrime p) (FractionRing R)
  choose L hl using C.local_lifts p
  let M : C.Lifts := fun i => (L i).map φ
  have hm : C.Valid M := by
    intro i
    have hi := (hl i).extend (FractionRing R)
    rw [C.D_map p] at hi
    exact hi
  refine ⟨M, hm, fun i => ?_⟩
  let B := C.D (Localization.AtPrime p) (i+1) * L (i+1)
  let W := Matrix.reindex (C.rows h i) (Equiv.refl _) (fromCols B (L i))
  have hz : C.D (Localization.AtPrime p) i * B = 0 := by
    unfold B
    rw [← Matrix.mul_assoc, C.dsq, Matrix.zero_mul]
  have hw : Ring.ord (Localization.AtPrime p) W.det = C.len p i := by
    have t := block_length (hl i) (hl (i+1)).1 hz (C.rows h i)
    rw [(hl (i+1)).2] at t
    exact t
  have he : φ W.det = (C.block h M i).det := by
    rw [RingHom.map_det]
    congr 1
    have hb : B.map φ = C.F (i+1) * M (i+1) := by
      unfold B φ
      rw [Matrix.map_mul, C.D_map p]
    ext a b
    cases b with
    | inl j => exact congrArg (fun X => X ((C.rows h i).symm a) j) hb
    | inr j => rfl
  have hn : W.det ≠ 0 := fun heq => C.det_ne h hm i (by rw [← he, heq, map_zero])
  have hf : C.len p i ≠ ⊤ := hw ▸ Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hn)
  refine ⟨hf, ?_⟩
  rw [← he]
  exact (Ring.ordFrac_eq_ord (Localization.AtPrime p) hn).trans
    (Ring.ordMonoidWithZeroHom_eq_coe _ (mem_nonZeroDivisors_of_ne_zero hn)
      (hw.trans (ENat.natCast_toNat hf).symm))
end Based

theorem determinant : Specs.GeoVolumeTwo.RegularDeterminant.determinant.{u} := by
  intro R _ _ _ C h
  refine ⟨C.exists_valid, fun L hl => ⟨C.det_ne h hl, ?_, fun M hm =>
    C.independent h hl hm, ?_⟩⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (C.det_ne h hl i)
  intro p _ hp
  have hd : ringKrullDim (Localization.AtPrime p) = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, hp]; rfl
  have hdvr := (RegDepth.dimensionOne (Localization.AtPrime p) hd).2.mp
    (AdvCommAlg.CohenMacaulay.regularLocal_localization_atPrime R p)
  obtain ⟨M,hm,hord⟩ := C.local_formula h p hp
  refine ⟨fun i => (hord i).1, ?_⟩
  rw [C.independent h hl hm, Based.torsion, map_prod]
  simp only [map_zpow₀, fun i => (hord i).2]
  exact signed_prod (fun i => ((C.len p i).toNat : ℤ)) C.N

/-- The domain instance needed to form the fraction field is automatic. -/
theorem determinant_of_regular (S : Type u) [CommRing S] [IsRegularLocalRing S]
    (C : Based S) :
    letI : IsDomain S := AdvCommAlg.Normality.regularLocal_isDomain S
    ∀ h : C.Exact, (∃ L, C.Valid L) ∧
      ∀ L, C.Valid L →
        (∀ i, (C.block h L i).det ≠ 0) ∧ C.torsion h L ≠ 0 ∧
        (∀ M, C.Valid M → C.torsion h L = C.torsion h M) ∧
        ∀ (p : Ideal S) [p.IsPrime] (hp : p.height = 1),
          (∀ i, C.len p i ≠ ⊤) ∧
          Based.order p hp (C.torsion h L) =
            ↑(Multiplicative.ofAdd (∑ i ∈ Finset.range C.N,
              (-1 : ℤ)^i * ((C.len p i).toNat : ℤ))) := by
  let : IsDomain S := AdvCommAlg.Normality.regularLocal_isDomain S
  exact determinant S C

end GeoVolumeTwo.RegularDeterminant
