import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.OddPair
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D04.Sign
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Fredholm
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Basics
import Mathlib.Topology.Algebra.Module.Equiv.Pi

noncomputable section
namespace IndexGeometry.AN10.OddPair
open ExpandedFA.Fredholm StableData.Spec StableOperations.Spec D01.Groups.Spec InvertiblePicture.Spec
open Spec
universe u v
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : StarSubalgebra ℂ (H →L[ℂ] H)} [IsClosed (B : Set (H →L[ℂ] H))]
  {P : H →L[ℂ] H} (hp : P * P = P) {m n : ℕ}

section
variable {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X]

def act (a : Fin n → Fin n → (X →L[ℂ] X)) :
    (Fin n → X) →L[ℂ] (Fin n → X) :=
  ∑ i, ∑ j, (ContinuousLinearMap.single ℂ (fun _ : Fin n => X) i).comp
    ((a i j).comp (ContinuousLinearMap.proj j))

lemma act_apply (a : Fin n → Fin n → (X →L[ℂ] X)) (ξ : Fin n → X) (i : Fin n) :
    act a ξ i = ∑ j, a i j (ξ j) := by
  simp [act, sum_apply, Finset.sum_apply, Pi.single_apply]

lemma compactSum {ι : Type} [Fintype ι] (a : ι → (X →L[ℂ] X))
    (h : ∀ i, IsCompactOperator (a i)) : IsCompactOperator (∑ i, a i : X →L[ℂ] X) :=
  (compactOperator (RingHom.id ℂ) X X).sum_mem fun i _ => h i

lemma compactAct (a : Fin n → Fin n → (X →L[ℂ] X))
    (h : ∀ i j, IsCompactOperator (a i j)) : IsCompactOperator (act a) := by
  unfold act
  apply compactSum
  intro i
  apply compactSum
  intro j
  exact ((h i j).comp_clm (ContinuousLinearMap.proj j :
    (Fin n → X) →L[ℂ] X)).clm_comp (ContinuousLinearMap.single ℂ (fun _ : Fin n => X) i)
end

def project (hp : P * P = P) : H →L[ℂ] fixed P :=
  P.codRestrict _ fun x => by
    change P (P x) - P x = 0
    exact sub_eq_zero.mpr (DFunLike.congr_fun hp x)

lemma fixed_eq (ξ : fixed P) : P ξ = ξ :=
  sub_eq_zero.mp (show P ξ - (ξ : H) = 0 from ξ.property)

def entry (hp : P * P = P) (a : B) : fixed P →L[ℂ] fixed P :=
  (project hp).comp (a.val.comp (fixed P).subtypeL)

def compress (hp : P * P = P) (x : Mat B n) :=
  act (fun i j => entry hp (x i j))

lemma formula (x : Mat B n) (ξ : Fin n → fixed P) (i : Fin n) :
    (compress hp x ξ i : H) = P (∑ j, (x i j).val (ξ j)) := by
  rw [compress, act_apply, Submodule.coe_sum, map_sum]
  rfl

lemma one : compress hp (1 : Mat B n) = ContinuousLinearMap.id ℂ _ := by
  ext ξ i
  rw [formula, Finset.sum_eq_single i]
  · rw [CStarMatrix.one_apply_eq]
    exact fixed_eq _
  · intro j _ h
    rw [CStarMatrix.one_apply_ne (Ne.symm h)]
    rfl
  · simp

lemma cont : Continuous (compress hp (B := B) (n := n)) := by
  unfold compress act entry
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hc : Continuous (fun x : Mat B n => (x i j).val) :=
    continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))
  exact continuous_const.clm_comp ((continuous_const.clm_comp
    (hc.clm_comp continuous_const)).clm_comp continuous_const)

lemma entry_sum (f : Fin n → B) (ξ : fixed P) :
    entry hp (∑ j, f j) ξ = ∑ j, entry hp (f j) ξ := by
  apply Subtype.ext
  change P ((B.subtype (∑ j, f j)) ξ) = _
  rw [map_sum, sum_apply, map_sum, Submodule.coe_sum]
  rfl

variable (hc : ∀ b : B, IsCompactOperator (P * b.val - b.val * P))
include hc

lemma defect (a b : B) :
    IsCompactOperator ((entry hp a).comp (entry hp b) - entry hp (a*b)) := by
  have e : (entry hp a).comp (entry hp b) - entry hp (a*b) =
      ((project hp).comp a.val).comp ((P*b.val - b.val*P).comp (fixed P).subtypeL) := by
    apply ContinuousLinearMap.ext
    intro ξ
    apply Subtype.ext
    change P (a.val (P (b.val ξ))) - P (a.val (b.val ξ)) =
      P (a.val (P (b.val ξ) - b.val (P ξ)))
    rw [fixed_eq, map_sub, map_sub]
  rw [e]
  exact ((hc b).comp_clm (fixed P).subtypeL).clm_comp ((project hp).comp a.val)

lemma inverse_error (x y : Mat B n) (h : x*y = 1) :
    ExpandedFA.Compactness.IsCompactLinearMap
      ((compress hp x).comp (compress hp y) - ContinuousLinearMap.id ℂ _).toLinearMap := by
  let d := fun i k => ∑ j, ((entry hp (x i j)).comp (entry hp (y j k)) -
    entry hp (x i j * y j k))
  have hd : IsCompactOperator (act d) :=
    compactAct d fun i k => compactSum _ fun j => defect hp hc _ _
  have he : (compress hp x).comp (compress hp y) - ContinuousLinearMap.id ℂ _ = act d := by
    rw [← one (B := B) hp, ← h]
    apply ContinuousLinearMap.ext
    intro ξ
    funext i
    simp only [compress, sub_apply, Pi.sub_apply,
      ContinuousLinearMap.comp_apply, act_apply, map_sum, CStarMatrix.mul_apply, entry_sum,
      d, sum_apply, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  rw [he]
  exact hd.isCompact_closure_image_closedBall 1

lemma fred (x : Mat B n) (h : x ∈ unitary _) : IsFredholm (compress hp x) :=
  (Fredholm.atkinson _).2 ⟨compress hp (star x), inverse_error hp hc _ _ h.1,
    inverse_error hp hc _ _ h.2⟩

omit hc in
def split (X : Type v) [NormedAddCommGroup X] [NormedSpace ℂ X] (m n : ℕ) :
    (Fin (m+n) → X) ≃L[ℂ] (Fin m → X) × (Fin n → X) :=
  { toFun := fun ξ => (fun i => ξ (i.castAdd n), fun i => ξ (i.natAdd m))
    invFun := fun z i => Sum.elim z.1 z.2 (finSumFinEquiv.symm i)
    left_inv := by
      intro ξ
      funext i
      obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
      simp only [Equiv.symm_apply_apply]
      cases i <;> rfl
    right_inv := by
      intro z
      apply Prod.ext <;> funext i <;> simp
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by
      apply continuous_pi
      intro i
      cases finSumFinEquiv.symm i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop }

omit hc in
lemma split_block (x : Mat B m) (y : Mat B n) (ξ : Fin (m+n) → fixed P) :
    split _ m n (compress hp (StableOperations.B x y) ξ) =
      ((compress hp x).prodMap (compress hp y)) (split _ m n ξ) := by
  apply Prod.ext
  · funext i
    change compress hp (StableOperations.B x y) ξ (i.castAdd n) = compress hp x (fun j => ξ (j.castAdd n)) i
    apply Subtype.ext
    rw [formula, formula, Fin.sum_univ_add]
    simp
  · funext i
    change compress hp (StableOperations.B x y) ξ (i.natAdd m) = compress hp y (fun j => ξ (j.natAdd m)) i
    apply Subtype.ext
    rw [formula, formula, Fin.sum_univ_add]
    simp

open Classical in
def idx {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : X →L[ℂ] X) :=
  if h : IsFredholm T then fredholmIndex T h else 0

omit hc in
lemma idx_eq {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (h : IsFredholm T) : idx T = fredholmIndex T h := by
  unfold idx
  rw [dite_eq_left h]

lemma add {x : Mat B m} {y : Mat B n} (hx : x ∈ unitary _) (hy : y ∈ unitary _) :
    idx (compress hp (blockSum x y)) = idx (compress hp x) + idx (compress hp y) := by
  obtain ⟨ht, et⟩ := Fredholm.productIndex _ (fred hp hc x hx) _ (fred hp hc y hy)
  let e := split (fixed P) m n
  obtain ⟨hs, es⟩ := Fredholm.transportIndex _ ht e e.symm
  have he : compress hp (blockSum x y) = e.symm.toContinuousLinearMap.comp
      (((compress hp x).prodMap (compress hp y)).comp e.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro ξ
    exact (e.eq_symm_apply).mpr (split_block hp x y ξ)
  rw [he, idx_eq _ hs, es, et, idx_eq _ (fred hp hc x hx), idx_eq _ (fred hp hc y hy)]

omit hc in
lemma zero : idx (compress hp (1 : Mat B n)) = 0 := by
  rw [one]
  obtain ⟨h, e⟩ := Fredholm.equivIndex (ContinuousLinearEquiv.refl ℂ (Fin n → fixed P))
  exact (idx_eq _ h).trans e

lemma pad {x : Mat B m} (hx : x ∈ unitary _) (h : m ≤ n) :
    idx (compress hp (identityPad B h x)) = idx (compress hp x) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [InvertiblePicture.padB]
  exact (add hp hc hx (show (1 : Mat B k) ∈ unitary _ from (unitary _).one_mem)).trans
    (by rw [zero, add_zero])

lemma invariant {x : Mat B m} {y : Mat B n} (hx : x ∈ unitary _) (hy : y ∈ unitary _)
    (h : Stable (fun z => z ∈ unitary _) x y) :
    idx (compress hp x) = idx (compress hp y) := by
  obtain ⟨N, a, b, f, hf, h0, h1, hu⟩ := h
  have ht := fun t => fred hp hc (f t) (hu t)
  rw [← pad hp hc hx a, ← pad hp hc hy b, ← h0, ← h1, idx_eq _ (ht 0), idx_eq _ (ht 1)]
  exact Fredholm.homotopy (fun t => compress hp (f t)) ((cont hp).comp hf) ht 0 1

include hp in
lemma descend : pairs B P := by
  intro L
  letI := L.group
  obtain ⟨F, G, bridge⟩ := D01.Basics.pictures.2.2.2.2 B L
  have well : ∀ a : K1 B, ∃ z : ℤ, ∀ {n} (x : Mat B n) (hx : x ∈ unitary _),
      F.cls x hx = a → z = idx (compress hp x) := by
    intro a
    obtain ⟨m,y,hy,rfl⟩ := F.onto a
    exact ⟨idx (compress hp y), fun x hx e =>
      invariant hp hc hy hx ((F.eq_iff hy hx).mp e.symm)⟩
  let g := fun a => (well a).choose
  have val : ∀ {n} (x : Mat B n) (hx : x ∈ unitary _),
      g (F.cls x hx) = idx (compress hp x) :=
    fun x hx => (well _).choose_spec x hx rfl
  have plus : ∀ a b, g (a + b) = g a + g b := by
    intro a b
    obtain ⟨m,x,hx,rfl⟩ := F.onto a
    obtain ⟨n,y,hy,rfl⟩ := F.onto b
    obtain ⟨h,e⟩ := F.sum hx hy
    rw [← e, val, val, val, add hp hc hx hy]
  have gz : g 0 = 0 := by
    have h := plus 0 0
    rw [zero_add] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  refine ⟨F, ⟨⟨g,gz⟩,plus⟩, ?_, ?_⟩
  · intro n x hx
    obtain ⟨b,_,e,_⟩ := bridge hx
    exact ⟨b,e⟩
  · intro n x hx
    exact ⟨compress hp x, fred hp hc x hx, formula hp x,
      (val x hx).trans (idx_eq _ _)⟩

omit hc in
theorem pairing : Spec.pairing.{u,v} := by
  intro A _ _ _ _ H _ _ _ π D ht
  obtain ⟨ex, h⟩ := Sign.compactCommutators π D ht
  refine ⟨ex, ?_⟩
  intro E he
  letI : IsClosed (Triple.Spec.B π : Set (H →L[ℂ] H)) := isClosed_closure
  have hP : E (Set.Ici 0) * E (Set.Ici 0) = E (Set.Ici 0) := by
    rw [E.inter _ _ measurableSet_Ici measurableSet_Ici, Set.inter_self]
  exact descend hP (fun b => (h E he).2.1 b.val b.property)

end IndexGeometry.AN10.OddPair
