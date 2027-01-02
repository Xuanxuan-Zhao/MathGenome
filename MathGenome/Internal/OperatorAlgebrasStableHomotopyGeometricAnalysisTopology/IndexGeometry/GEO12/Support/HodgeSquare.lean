import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.HodgeSquare
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Determinant
noncomputable section
namespace IndexGeometry.GEO12.Support.HodgeSquare
open Geometry Module
variable {M : Manifold} {x : M} {V : Type} [AddCommGroup V] [Module ℝ V]
  {q p : ℕ} {g : RiemannianMetric M} {b c : Frame M x}

lemma on_iff : orthonormal g x b ↔ ∀ i j, g.g x (b i) (b j) = if i=j then 1 else 0 := by
  unfold orthonormal
  rw [← Matrix.ext_iff]
  simp only [gram, Matrix.of_apply, Matrix.one_apply]

lemma existsON (g : RiemannianMetric M) (x : M) : ∃ b, orthonormal g x b := by
  have := Module.Finite.of_basis (basis x)
  obtain ⟨a,ha⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := g.g x) ⟨g.symm x⟩
  let d := finCongr ((Module.finrank_eq_card_basis (basis x)).trans (Fintype.card_fin _))
  let u := fun i => (Real.sqrt (g.g x (a i) (a i)))⁻¹
  have hu (i) : 0 < u i := inv_pos.mpr (Real.sqrt_pos.mpr (g.positive x _ (a.ne_zero i)))
  refine ⟨(a.unitsSMul (fun i => Units.mk0 _ (hu i).ne')).reindex d, on_iff.mpr ?_⟩
  intro i j
  simp only [Basis.reindex_apply, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst j
    have hp := g.positive x _ (a.ne_zero (d.symm i))
    unfold u
    field_simp
    rw [Real.sq_sqrt hp.le]
  · rw [show g.g x (a (d.symm i)) (a (d.symm j)) = 0 from ha (d.symm.injective.ne h)]
    simp

lemma coord (hb : orthonormal g x b) (v : Tangent M x) (i) :
    b.repr v i = g.g x (b i) v := by
  conv => rhs; rw [← b.sum_repr v]
  rw [map_sum]
  simp [on_iff.mp hb]


lemma vol (o : Orientation M) (hb : orthonormal g x b) (hc : orthonormal g x c) :
    o.sign x b * b.det c = o.sign x c := by
  have h : (b.toMatrix c).transpose = c.toMatrix b := by
    ext i j
    simp only [Matrix.transpose_apply, Basis.toMatrix_apply, coord hb, coord hc, g.symm x (c _)]
  have hh := congrArg Matrix.det (b.toMatrix_mul_toMatrix c b)
  rw [← h, Matrix.det_mul, Matrix.det_transpose, Basis.toMatrix_self, Matrix.det_one] at hh
  rw [Basis.det_apply, o.change x b c]
  rcases sq_eq_one_iff.mp (show (b.toMatrix c).det ^ 2 = 1 by rw [sq, hh]) with h1|h1 <;> norm_num [h1]

abbrev Alt (W : Type) [AddCommGroup W] [Module ℝ W] (x : M) (ι : Type) :=
  AlternatingMap ℝ (Tangent M x) W ι

def part {I J : Type} (w : Alt ℝ x (I ⊕ J)) (v : I → Tangent M x) :
    Alt ℝ x J :=
  { w.toMultilinearMap.currySum v with
    map_eq_zero_of_eq' := by
      intro z i j h ne
      exact w.map_eq_zero_of_eq (Sum.elim v z) (i := .inr i) (j := .inr j) h
        (fun e => ne (Sum.inr.inj e)) }

lemma expand (a : FormAt x V q) (b : Frame M x) (v : Fin q → Tangent M x) :
    a v = ∑ t : Fin q → Fin M.dim, (∏ i, b.repr (v i) (t i)) • a (b ∘ t) := by
  have h := a.toMultilinearMap.map_sum (α := fun _ => Fin M.dim)
    (fun i j => b.repr (v i) j • b j)
  simp only [Basis.sum_repr, MultilinearMap.map_smul_univ] at h
  exact h

def pair (b : Frame M x) (a : FormAt x V q) (d : FormAt x ℝ q) :=
  ∑ t : Fin q → Fin M.dim, d (b ∘ t) • a (b ∘ t)

lemma invariant (hb : orthonormal g x b) (hc : orthonormal g x c)
    (a : FormAt x V q) (d : FormAt x ℝ q) : pair b a d = pair c a d := by
  unfold pair
  simp_rw [expand a c (b ∘ _), Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [expand d b (c ∘ s), Finset.sum_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Function.comp_apply, coord hb, coord hc, smul_smul, smul_eq_mul]
  rw [mul_comm]
  congr 2
  exact Finset.prod_congr rfl fun i _ => g.symm x _ _


lemma evalPair (c : Frame M x) (a : FormAt x V q) (d : FormAt x ℝ q)
    (E : (Fin q ⊕ Fin p) ≃ Fin M.dim)
    (hz : ∀ (t : Fin q → Fin M.dim) i j, t i = E (.inr j) → d (c ∘ t) = 0) :
    pair c a d = (q.factorial : ℝ) • (d (fun i => c (E (.inl i))) •
      a (fun i => c (E (.inl i)))) := by
  let L : Fin q → Fin M.dim := fun i => E (.inl i)
  have hl : Function.Injective L := E.injective.comp Sum.inl_injective
  let F := fun σ : Equiv.Perm (Fin q) => L ∘ σ
  have hf : Function.Injective F := fun σ τ h => Equiv.ext fun i => hl (congrFun h i)
  let z := d (c ∘ L) • a (c ∘ L)
  have aux : (∑ _ : Equiv.Perm (Fin q), z) = pair c a d := by
    refine Fintype.sum_of_injective F hf _ _ ?_ ?_
    · intro t ht
      by_cases h : Function.Injective t
      · by_cases h' : ∃ i j, t i = E (.inr j)
        · obtain ⟨i,j,hij⟩ := h'
          rw [hz t i j hij, zero_smul]
        exfalso
        have H (i) : ∃ k, L k = t i := by
          obtain ⟨k,hk⟩ := E.surjective (t i)
          cases k with
          | inl k => exact ⟨k,hk⟩
          | inr j => exact (h' ⟨i,j,hk.symm⟩).elim
        choose u hu using H
        have hi : Function.Injective u := fun i j hij =>
          h ((hu i).symm.trans ((congrArg L hij).trans (hu j)))
        exact ht ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp hi), funext hu⟩
      · rw [d.map_eq_zero_of_not_injective _ (fun hc => h (hc.of_comp)), zero_smul]
    · intro σ
      change z = d ((c ∘ L) ∘ σ) • a ((c ∘ L) ∘ σ)
      rw [d.map_perm, a.map_perm]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs,z]
  rw [← aux]
  simp [z,L,Fintype.card_perm, Nat.cast_smul_eq_nsmul, Function.comp_def]

def starForm (b : Frame M x) (a : FormAt x V q) (w : Alt ℝ x (Fin q ⊕ Fin p)) :
    FormAt x V p :=
  (q.factorial : ℝ)⁻¹ • ∑ t : Fin q → Fin M.dim,
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (a (b ∘ t))).compAlternatingMap (part w (b ∘ t))

def leftPart (w : Alt ℝ x (Fin q ⊕ Fin p)) (v : Fin p → Tangent M x) : FormAt x ℝ q :=
  part (w.domDomCongr (Equiv.sumComm _ _)) v

lemma left_apply (w : Alt ℝ x (Fin q ⊕ Fin p)) (v : Fin p → Tangent M x)
    (u : Fin q → Tangent M x) : leftPart w v u = w (Sum.elim u v) := by
  change w (Sum.elim v u ∘ Equiv.sumComm _ _) = _
  congr 1
  funext i
  cases i <;> rfl

lemma star_apply (b : Frame M x) (a : FormAt x V q) (w : Alt ℝ x (Fin q ⊕ Fin p))
    (v : Fin p → Tangent M x) :
    starForm b a w v = (q.factorial : ℝ)⁻¹ • pair b a (leftPart w v) := by
  let ev : FormAt x V p →+ V := ⟨⟨fun f => f v, rfl⟩, fun _ _ => rfl⟩
  unfold starForm pair
  rw [smul_apply]
  congr 1
  change ev (∑ _, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [left_apply]
  rfl

lemma existsStar (g : RiemannianMetric M) (o : Orientation M) (x : M)
    (e : q+p=M.dim) (a : FormAt x V q) :
    ∃ β, hodgeStar g o x e a β := by
  obtain ⟨b,hb⟩ := existsON g x
  let E : (Fin q ⊕ Fin p) ≃ Fin M.dim := finSumFinEquiv.trans (finCongr e)
  let w := (o.sign x b) • (b.det.domDomCongr E.symm)
  refine ⟨starForm b a w, ?_⟩
  intro c hc
  let v := fun j : Fin p => c (E (.inr j))
  have hz (t : Fin q → Fin M.dim) (i j) (h : t i = E (.inr j)) :
      leftPart w v (c ∘ t) = 0 := by
    rw [left_apply]
    exact w.map_eq_zero_of_eq _ (i := .inl i) (j := .inr j) (congrArg c h) (by simp)
  have hw : leftPart w v (fun i => c (E (.inl i))) = o.sign x c := by
    rw [left_apply]
    have he : Sum.elim (fun i => c (E (.inl i))) v ∘ E.symm = c := by
      funext i
      obtain ⟨k,rfl⟩ := E.surjective i
      rw [Function.comp_apply, E.symm_apply_apply]
      cases k <;> rfl
    unfold w
    rw [smul_apply, AlternatingMap.domDomCongr_apply, he]
    exact vol o hb hc
  change starForm b a w v = _
  rw [star_apply, invariant hb hc, evalPair c a _ E hz, hw,
    inv_smul_smul₀ (by positivity : (q.factorial : ℝ) ≠ 0)]
  rfl

lemma reindexON (hb : orthonormal g x b) (σ : Equiv.Perm (Fin M.dim)) :
    orthonormal g x (b.reindex σ.symm) := by
  apply on_iff.mpr
  intro i j
  simp [on_iff.mp hb]

lemma uniqueStar (o : Orientation M) (e : q+p=M.dim) (a : FormAt x V q)
    {β γ : FormAt x V p} (h : hodgeStar g o x e a β) (k : hodgeStar g o x e a γ) : β = γ := by
  obtain ⟨b,hb⟩ := existsON g x
  apply b.ext_alternating
  intro t ht
  let R := fun j : Fin p => Fin.cast e (Fin.natAdd q j)
  have hr : Function.Injective R := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he : q+i.val = q+j.val))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair R t hr ht
  have H := (h _ (reindexON hb σ)).trans (k _ (reindexON hb σ)).symm
  simp only [Basis.reindex_apply, Equiv.symm_symm] at H
  change β (fun j => b (σ (R j))) = γ (fun j => b (σ (R j))) at H
  simpa only [hσ] using H

lemma rotateVal {n : ℕ} (i : Fin n) (k : ℕ) :
    ((finRotate n ^ k) i).val = (i.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih,
      Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

lemma rotSign (e : q+p=M.dim) :
    Equiv.Perm.sign (finRotate M.dim ^ p) = (-1) ^ (q*p) := by
  rw [map_pow, sign_finRotate, ← pow_mul, ← e]
  cases p with
  | zero => simp
  | succ p =>
    rw [show (q+(p+1)-1)*(p+1) = q*(p+1)+p*(p+1) by
          rw [← Nat.add_assoc, Nat.add_sub_cancel, Nat.add_mul],
        pow_add, (Nat.even_mul_succ_self p).neg_one_pow, mul_one]

lemma square (o : Orientation M) (e : q+p=M.dim) (a : FormAt x V q)
    {β : FormAt x V p} (h : hodgeStar g o x e a β) :
    hodgeStar g o x ((Nat.add_comm p q).trans e) β (((-1:ℝ)^(q*p)) • a) := by
  intro b hb
  let σ := finRotate M.dim ^ p
  let c := b.reindex σ.symm
  have hc := reindexON hb σ
  let e' := (Nat.add_comm p q).trans e
  have hl (i : Fin q) : c (Fin.cast e (Fin.castAdd p i)) = b (Fin.cast e' (Fin.natAdd p i)) := by
    unfold c
    rw [Basis.reindex_apply, Equiv.symm_symm]
    apply congrArg b
    apply Fin.ext
    unfold σ
    rw [rotateVal, Nat.mod_eq_of_lt (by simp; omega)]
    simp [Nat.add_comm]
  have hr (j : Fin p) : c (Fin.cast e (Fin.natAdd q j)) = b (Fin.cast e' (Fin.castAdd q j)) := by
    unfold c
    rw [Basis.reindex_apply, Equiv.symm_symm]
    apply congrArg b
    apply Fin.ext
    unfold σ
    rw [rotateVal, show (Fin.cast e (Fin.natAdd q j)).val + p = j.val + M.dim by simp; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rfl
  have hd : b.det c = (-1:ℝ)^(q*p) := by
    have hbc : ⇑c = ⇑b ∘ σ := by funext i; simp [c]
    rw [hbc, b.det.map_perm, Basis.det_self]
    unfold σ
    rw [rotSign e, Units.smul_def, zsmul_eq_mul]
    simp
  have hs : o.sign x b * o.sign x c = (-1:ℝ)^(q*p) := by
    rw [← vol o hb hc, ← mul_assoc, ← sq, ← sq_abs, o.unit, one_pow, one_mul, hd]
  have H := h c hc
  simp only [hl,hr] at H
  rw [smul_apply, H, smul_smul, hs]

theorem starSquare : Specs.IndexGeometry.GEO12.HodgeSquare.starSquare := by
  intro M g o x V _ _ q p e a
  obtain ⟨β,h⟩ := existsStar g o x e a
  exact ⟨⟨β,h,fun _ k => uniqueStar o e a k h⟩,fun _ k => square o e a k⟩

end IndexGeometry.GEO12.Support.HodgeSquare
