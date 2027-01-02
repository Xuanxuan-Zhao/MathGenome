import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_A16
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.WallIdentity

noncomputable section
namespace IndexGeometry.TOP08.Unitary
open Quadratic KTheoryFoundations ElementaryBlockFactorization
open scoped Matrix commutatorElement
open Fin (castAdd natAdd append)
open OddSpec (cls IsSum)
universe u
attribute [-simp] Fin.natAdd_eq_addNat
variable {G : Type u} [Group G] {k n m : ℕ}

abbrev oddL : OddSpec.OddType.{u} := Odd

theorem enlarge (A : finiteSU G k n) (h : n ≤ m) :
    ∃ C : finiteSU G k m, toSU C = toSU A := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨C,hc⟩ := direct_sum A (1 : finiteSU G k r)
  simp only [Subgroup.coe_one,Units.val_one,Matrix.one_mulVec] at hc
  exact ⟨C,left_stable A C hc⟩

theorem finiteStage (x : SU G k) : ∃ n, ∃ A : finiteSU G k n, toSU A = x := by
  have h : ∀ y ∈ SU G k, ∃ n, ∃ A : finiteSU G k n, stabilize A = y := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy => exact hy
    | one => exact ⟨0,1,map_one _⟩
    | inv y _ ih =>
      obtain ⟨n,A,rfl⟩ := ih
      exact ⟨n,A⁻¹,map_inv _ _⟩
    | mul y z _ _ ih jh =>
      obtain ⟨n,A,rfl⟩ := ih
      obtain ⟨m,B,rfl⟩ := jh
      obtain ⟨C,hc⟩ := enlarge A (Nat.le_add_right n m)
      obtain ⟨D,hd⟩ := enlarge B (Nat.le_add_left m n)
      exact ⟨n+m,C*D,congrArg Subtype.val (show toSU (C*D) = toSU A * toSU B by
        rw [map_mul,hc,hd])⟩
  obtain ⟨n,A,ha⟩ := h x.val x.property
  exact ⟨n,A,Subtype.ext ha⟩

theorem sum_product {A B : finiteSU G k n} {D E : finiteSU G k m}
    {X Y : finiteSU G k (n+m)} (hx : IsSum A D X) (hy : IsSum B E Y) :
    IsSum (A*B) (D*E) (X*Y) := by
  intro x y
  simp only [Subgroup.coe_mul,Units.val_mul,← Matrix.mulVec_mulVec,hy x y]
  exact hx _ _

theorem finite_comm (A B : finiteSU G k n) : toSU ⁅A,B⁆ ∈ RU G k := by
  obtain ⟨X,rx,hx⟩ := Wall.stableProof (A*B)
  obtain ⟨Y,ry,hy⟩ := Wall.stableProof A⁻¹
  obtain ⟨Z,rz,hz⟩ := Wall.stableProof B⁻¹
  have h := sum_product (sum_product (show IsSum (A*B) (A*B)⁻¹ X from hx)
    (show IsSum A⁻¹ (A⁻¹)⁻¹ Y from hy)) (show IsSum B⁻¹ (B⁻¹)⁻¹ Z from hz)
  rw [inv_inv,inv_inv,mul_assoc ((A*B)⁻¹) A B,inv_mul_cancel] at h
  unfold IsSum at h
  simp only [Subgroup.coe_one,Units.val_one,Matrix.one_mulVec] at h
  have e : toSU (X*Y*Z) = toSU ⁅A,B⁆ := left_stable ⁅A,B⁆ _ h
  rw [← e,map_mul,map_mul]
  exact mul_mem (mul_mem rx ry) rz

theorem derived_le_RU : OddSpec.derived.{u} := by
  intro G _ k
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  obtain ⟨n,A,rfl⟩ := finiteStage x
  obtain ⟨m,B,rfl⟩ := finiteStage y
  obtain ⟨C,hc⟩ := enlarge A (Nat.le_add_right n m)
  obtain ⟨D,hd⟩ := enlarge B (Nat.le_add_left m n)
  rw [← hc,← hd,← map_commutatorElement]
  exact finite_comm C D

theorem normalRU : OddSpec.normal.{u} := by
  intro G _ k
  exact Subgroup.Normal.of_commutator_le _ (derived_le_RU G k)

theorem abelianRU : OddSpec.abelian.{u} := by
  intro G _ k _
  exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (derived_le_RU G k)

instance ruNormal : (RU G k).Normal := normalRU G k
instance quotientComm : IsMulCommutative (SU G k ⧸ RU G k) := abelianRU G k
open IsMulCommutative in
instance oddComm : AddCommGroup (Odd G k) := inferInstanceAs (AddCommGroup (Additive (SU G k ⧸ RU G k)))


open IsMulCommutative in
theorem perm_class (A : finiteSU G k n) (B : finiteSU G k m) (e : Fin n ≃ Fin m)
    (h : ∀ v, A.val.val *ᵥ planesMap e v = planesMap e (B.val.val *ᵥ v)) :
    cls A = cls B := by
  obtain rfl : n = m := Fin.equiv_iff_eq.mp ⟨e⟩
  let D := blockDiagonal (permGL G e) (permGL G e)
  have act (v : Columns G (n+n)) : D.val *ᵥ v = planesMap e v := by
    obtain ⟨a,b,rfl⟩ := split_vec v
    simp [D,block_val,block_vec,perm_vec,planesMap,Function.comp_def]
  have iso (v w : Columns G (n+n)) : crossTerm (D.val *ᵥ v) (D.val *ᵥ w) = crossTerm v w := by
    simp only [act,planesMap,crossTerm,Fin.append_left,Fin.append_right,Function.comp_apply]
    exact e.sum_comp (fun i => bar (v (castAdd n i)) * w (natAdd n i))
  let F : finiteSU G k n := ⟨D,simple_block (perm_simple _) (perm_simple _),
    by simp [hyperbolic,iso],by simp [hyperbolic,iso]⟩
  have eq : A * F = F * B := by
    apply Subtype.ext
    apply Units.ext
    apply Matrix.mulVec_injective
    funext v
    change (A.val.val * D.val) *ᵥ v = (D.val * B.val.val) *ᵥ v
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,act,act,h]
  let q := (QuotientGroup.mk' (RU G k)).comp (toSU (n:=n))
  have t := congrArg q eq
  rw [map_mul,map_mul,mul_comm (q F)] at t
  exact congrArg Additive.ofMul (mul_right_cancel t)

theorem blockAddition : OddSpec.addition.{u} := by
  intro G _ k n m _ A B
  refine ⟨direct_sum A B,?_⟩
  intro C hc
  obtain ⟨D,hd⟩ := direct_sum A (1 : finiteSU G k m)
  obtain ⟨E,he⟩ := direct_sum (1 : finiteSU G k n) B
  obtain ⟨F,hf⟩ := direct_sum B (1 : finiteSU G k n)
  simp only [Subgroup.coe_one,Units.val_one,Matrix.one_mulVec] at hd he hf
  have eq : C = D * E := by
    apply Wall.extWeave (n:=n) (m:=m)
    intro x y
    simp only [Subgroup.coe_mul,Units.val_mul,← Matrix.mulVec_mulVec,he,hd]
    exact hc x y
  have right : cls E = cls B := by
    have left : cls F = cls B := by unfold cls; rw [left_stable B F hf]
    refine Eq.trans ?_ left
    let e : Fin (n+m) ≃ Fin (m+n) :=
      finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
    apply perm_class E F e
    intro v
    obtain ⟨x,y,rfl⟩ := weave_cases v
    have p (a : Columns G (m+m)) (b : Columns G (n+n)) :
        planesMap e (weave a b) = weave b a := by
      funext i
      induction i using Fin.addCases <;> rename_i j <;> induction j using Fin.addCases <;>
        simp [e,planesMap,weave]
    rw [p,he,hf,p]
  rw [eq,← right]
  unfold cls
  rw [map_mul,left_stable A D hd,QuotientGroup.mk_mul]
  rfl

theorem graphRepresentative (L : Fin m → Columns G (m+m))
    (hl : BasedLagrangian (hyperbolic G k m) L) (hr : OddSpec.relative L) :
    ∃ B : finiteSU G k m, toSU B ∈ RU G k ∧ SameLagrangianBasis L (formation B).2 := by
  obtain ⟨P,hp,pr⟩ := hr
  let f (j : Fin m) := ∑ i, rightMul (L i) ((P⁻¹).val i j)
  have entry (j : Fin m) (r : Fin (m+m)) :
      f j r = ∑ i, L i r * (P⁻¹).val i j := by
    simp only [f,Finset.sum_apply,rightMul_apply]
  have bot (i j : Fin m) : f j (natAdd m i) = (1 : Sq G m) i j := by
    simp only [entry,pr,← Matrix.mul_apply,Units.mul_inv]
  let C : Sq G m := Matrix.of fun i j => f j (castAdd m i)
  let U := upperBlock C
  have col (i : Fin m) (r : Fin (m+m)) : U.val r (natAdd m i) = f i r := by
    induction r using Fin.addCases <;> simp [U,upper_val,block_apply,C,bot]
  have laws := hyp_laws G k m
  have hu : U ∈ finiteSU G k m := by
    apply standard_basis laws U (simple_el (upperBlock_mem C))
      (fun i r => U.val r (castAdd m i)) f (fun _ _ => rfl) col
    · simp [hyperbolic,crossTerm,U,upper_val,block_apply]
    · simp [hyperbolic,crossTerm,U,upper_val,block_apply]
    · exact fun i j => laws.isoSpan L hl.1 (fun t => (P⁻¹).val t i) (fun t => (P⁻¹).val t j)
    · exact fun i => laws.isoRef L hl.1 hl.2.1 (fun t => (P⁻¹).val t i)
    · intro i j
      simp [hyperbolic,crossTerm,U,upper_val,block_apply,bot,Matrix.one_apply,apply_ite bar,eq_comm]
  let V : finiteSU G k m := ⟨U,hu⟩
  have sv : simpleStabilizer V := by
    apply (stab_iff _).mpr
    refine ⟨1,simple_one,?_,?_⟩ <;> simp [V,U,upper_val,block_apply]
  obtain ⟨S,rs,hs⟩ := swapProof G k m
  refine ⟨V*S,?_,?_⟩
  · rw [map_mul]
    exact mul_mem (Subgroup.subset_closure (Or.inl ⟨_,V,sv,rfl⟩)) rs
  have v (j : Fin m) (r : Fin (m+m)) :
      (formation (V*S)).2 j r =
      (blockMatrix 1 C 0 1 * blockMatrix 0 1 (epsilon G k • (1 : Sq G m)) 0) r (castAdd m j) := by
    simp [formation,meridian,unitColumn,V,U,upper_val,hs,Matrix.col]
  rcases epsCases G k with h|h
  · refine ⟨P⁻¹,simple_inv hp,fun j r => ?_⟩
    rw [v,h,one_smul,block_mul,← entry,← col]
    induction r using Fin.addCases <;> simp [U,upper_val,block_apply]
  · refine ⟨-P⁻¹,simple_neg (simple_inv hp),fun j r => ?_⟩
    change _ = ∑ i, L i r * (-(P⁻¹).val i j)
    simp only [v,h,neg_smul,one_smul,block_mul,mul_neg,Finset.sum_neg_distrib,← entry,← col]
    induction r using Fin.addCases <;> simp [U,upper_val,block_apply]

private def frame (L : Fin m → Columns G (m+m)) :
    Matrix (Fin (m+m)) (Fin m) (Lambda G) := Matrix.of fun i j => L j i

theorem sameFormation (L : Fin m → Columns G (m+m)) (A B : finiteSU G k m)
    (ha : SameLagrangianBasis L (formation A).2)
    (hb : SameLagrangianBasis L (formation B).2) :
    simpleStabilizer (A⁻¹*B) := by
  obtain ⟨P,hp,pa⟩ := ha
  obtain ⟨Q,hq,qb⟩ := hb
  let E := frame (meridian G m)
  have a : A.val.val * E = frame L * P.val := by
    ext i j : 1
    exact pa j i
  have b : B.val.val * E = frame L * Q.val := by
    ext i j : 1
    exact qb j i
  have l : (A.val⁻¹).val * frame L = E * (P⁻¹).val := by
    have z := congrArg (fun M => (A.val⁻¹).val * M * (P⁻¹).val) a
    rw [← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul,Matrix.mul_assoc (A.val⁻¹).val
      (frame L * P.val),Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] at z
    exact z.symm
  have e : (A⁻¹*B).val.val * E = E * (P⁻¹*Q).val := by
    change ((A.val⁻¹).val * B.val.val) * E = E * ((P⁻¹).val * Q.val)
    rw [Matrix.mul_assoc,b,← Matrix.mul_assoc,l,Matrix.mul_assoc]
  exact ⟨P⁻¹*Q,simple_mul (simple_inv hp) hq,fun j i => congrFun (congrFun e i) j⟩

theorem complementaryStabilization : OddSpec.complement.{u} := by
  intro G _ k n m A L hl hr
  obtain ⟨D,rd,hd⟩ := graphRepresentative L hl hr
  refine ⟨⟨D,hd⟩,?_⟩
  intro B hb C hc
  have r : toSU (D⁻¹*B) ∈ RU G k :=
    Subgroup.subset_closure (Or.inl ⟨_,_,sameFormation L D B hd hb,rfl⟩)
  have rb : toSU B ∈ RU G k := by
    simpa only [← map_mul,mul_inv_cancel_left] using (RU G k).mul_mem rd r
  have zero : cls B = 0 :=
    congrArg Additive.ofMul ((QuotientGroup.eq_one_iff (N:=RU G k) (toSU B)).mpr rb)
  rw [(blockAddition A B).2 C hc,zero,add_zero]

end IndexGeometry.TOP08.Unitary
