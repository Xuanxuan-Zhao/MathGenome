import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.UnitaryBlocks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.WallIdentity

noncomputable section
namespace IndexGeometry.TOP08.Unitary.Wall
open Quadratic KTheoryFoundations ElementaryBlockFactorization
open scoped Matrix
open Fin (castAdd natAdd append)
universe u
attribute [-simp] Fin.natAdd_eq_addNat
variable {G : Type u} [Group G] {k n : ℕ}
local notation "B" => blockMatrix
local notation "E" => epsilon G k

theorem block_adj (a b c d : Sq G n) :
    adj (B a b c d) = B (adj a) (adj c) (adj b) (adj d) := by
  ext i j : 1
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [adj,block_apply]

@[simp] theorem adj_neg (a : Sq G n) : adj (-a) = -adj a := by
  ext i j : 1
  simp [adj]

@[simp] theorem adj_zero : adj (0 : Sq G n) = 0 := by
  ext i j : 1
  simp [adj]

theorem bone : B (1 : Sq G n) 0 0 (1 : Sq G n) = 1 := by
  simpa [blockDiagonal_one] using (block_val (1 : FiniteGL (Lambda G) n) (1 : FiniteGL (Lambda G) n)).symm

theorem blocks {a b c d : Sq G n} (h : B a b c d = 1) :
    a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1 := by
  rw [← bone] at h
  refine ⟨?_,?_,?_,?_⟩
  all_goals ext i j : 1
  · simpa [block_apply] using congrFun (congrFun h (castAdd n i)) (castAdd n j)
  · simpa [block_apply] using congrFun (congrFun h (castAdd n i)) (natAdd n j)
  · simpa [block_apply] using congrFun (congrFun h (natAdd n i)) (castAdd n j)
  · simpa [block_apply] using congrFun (congrFun h (natAdd n i)) (natAdd n j)

structure Laws (k : ℕ) (a b c d : Sq G n) : Prop where
  ac : adj a * c + epsilon G k • (adj c * a) = 0
  bd : adj b * d + epsilon G k • (adj d * b) = 0
  ad : adj a * d + epsilon G k • (adj c * b) = 1
  da : adj d * a + epsilon G k • (adj b * c) = 1
  qa : ∀ i, project k ((adj a * c) i i) = 0
  qb : ∀ i, project k ((adj b * d) i i) = 0

variable {a b c d : Sq G n}

set_option maxHeartbeats 800000 in
theorem laws (A : finiteSU G k n) (h : A.val.val = B a b c d) : Laws k a b c d := by
  obtain ⟨_,pa,qa⟩ : SimpleIsometry (hyperbolic G k n) (hyperbolic G k n) A.val := A.property
  have pair (i j : Fin (n+n)) := pa (unitColumn G i) (unitColumn G j)
  have qu (i : Fin (n+n)) := qa (unitColumn G i)
  simp only [h,unitColumn,Matrix.mulVec_single_one] at pair qu
  have z (i : Fin (n+n)) : crossTerm (n:=n) (unitColumn G i) (unitColumn G i) = 0 := by
    induction i using Fin.addCases with
    | left i =>
      have u (j : Fin n) : unitColumn G (castAdd n i) (natAdd n j) = 0 := congrFun (left_zero i) j
      simp [crossTerm,u]
    | right i =>
      have u (j : Fin n) : unitColumn G (natAdd n i) (castAdd n j) = 0 := congrFun (right_zero i) j
      simp [crossTerm,u]
  have p (i j : Fin (n+n)) := pair i j
  change ∀ i j, _ = gram (hyperbolic G k n) i j at p
  rw [hyp_gram] at p
  have q (i : Fin (n+n)) :
      project k (crossTerm (n:=n) ((B a b c d).col i) ((B a b c d).col i)) = 0 := by
    unfold unitColumn at z
    simpa only [hyperbolic,z,map_zero,unitColumn] using qu i
  have ac (i j : Fin n) := p (castAdd n i) (castAdd n j)
  have bd (i j : Fin n) := p (natAdd n i) (natAdd n j)
  have ad (i j : Fin n) := p (castAdd n i) (natAdd n j)
  simp only [hyperbolic,crossTerm,Matrix.col,block_apply,finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₂] at ac bd ad
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · ext i j : 1
    simpa [block_apply,adj,Matrix.mul_apply,map_sum,bar_mul] using ac i j
  · ext i j : 1
    simpa [block_apply,adj,Matrix.mul_apply,map_sum,bar_mul] using bd i j
  · ext i j : 1
    simpa [block_apply,adj,Matrix.mul_apply,map_sum,bar_mul] using ad i j
  · ext i j : 1
    have g := congrArg bar (ad j i)
    simpa [block_apply,adj,Matrix.mul_apply,map_sum,bar_mul,eps_comm,Matrix.one_apply,apply_ite bar,eq_comm] using g
  · intro i
    simpa [adj,Matrix.mul_apply,crossTerm,Matrix.col,block_apply] using q (castAdd n i)
  · intro i
    simpa [adj,Matrix.mul_apply,crossTerm,Matrix.col,block_apply] using q (natAdd n i)

set_option maxHeartbeats 1200000
theorem inverse (A : finiteSU G k n) (h : A.val.val = B a b c d) :
    (A⁻¹).val.val = B (adj d) (E • adj b) (E • adj c) (adj a) := by
  obtain ⟨ac,bd,ad,da,_,_⟩ := laws A h
  symm
  apply_fun fun M => M * A.val.val
  · change _ = (A.val⁻¹).val * A.val.val
    dsimp only
    rw [Units.inv_mul,h,block_mul,← bone (G:=G) (n:=n)]
    have l := eq_neg_of_add_eq_zero_left ac
    have r := eq_neg_of_add_eq_zero_left bd
    congr 1
    all_goals rcases epsCases G k with e|e <;> simp [e,l,r,add_comm] at ad da ⊢ <;> simp [ad,da]
  · intro x y eq
    simpa [Matrix.mul_assoc] using congrArg (fun z => z * (A.val⁻¹).val) eq

theorem simpleA (A : finiteSU G k n) : Simple A.val :=
  (show SimpleIsometry (hyperbolic G k n) (hyperbolic G k n) A.val from A.property).1

theorem triangular (P R : FiniteGL (Lambda G) n) (Q : Sq G n)
    (hp : Simple P) (hr : Simple R) (h : adj P.val * R.val = 1)
    (sk : adj Q * R.val + E • (adj R.val * Q) = 0)
    (q : ∀ i, project k ((adj Q * R.val) i i) = 0) :
    ∃ T : finiteSU G k n, T.val.val = B P.val Q 0 R.val ∧ simpleStabilizer T := by
  let U := blockDiagonal P R * upperBlock ((P⁻¹).val * Q)
  have su : Simple U := simple_mul (simple_block hp hr) (simple_el (upperBlock_mem _))
  have v : U.val = B P.val Q 0 R.val := by
    simp [U,block_val,upper_val,block_mul]
  suffices hu : U ∈ finiteSU G k n by
    refine ⟨⟨U,hu⟩,v,(stab_iff _).mpr ⟨P,hp,?_,?_⟩⟩ <;> simp [v,block_apply]
  apply standard_basis (hyp_laws G k n) U su
    (fun i r => U.val r (castAdd n i)) (fun i r => U.val r (natAdd n i))
    (fun _ _ => rfl) (fun _ _ => rfl)
  · simp [hyperbolic,crossTerm,v,block_apply]
  · simp [hyperbolic,crossTerm,v,block_apply]
  · intro i j
    simpa [hyperbolic,crossTerm,v,block_apply,adj,Matrix.mul_apply,map_sum,bar_mul]
      using congrFun (congrFun sk i) j
  · intro i
    simpa [hyperbolic,crossTerm,v,block_apply,adj,Matrix.mul_apply] using q i
  · intro i j
    simpa [hyperbolic,crossTerm,v,block_apply,adj,Matrix.mul_apply,Matrix.one_apply]
      using congrFun (congrFun h i) j

theorem blocksum (x y z w r s t u : Sq G n) :
    B x y z w + E • B r s t u = B (x + E • r) (y + E • s) (z + E • t) (w + E • u) := by
  ext i j : 1
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [block_apply]

theorem bzero : B (0 : Sq G n) 0 0 (0 : Sq G n) = 0 := by
  ext i j : 1
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [block_apply]

theorem first (A : finiteSU G k n) (h : A.val.val = B a b c d) :
    ∃ T : finiteSU G k (n+n), T.val.val = mat k a b c d ∧ simpleStabilizer T := by
  obtain ⟨F,_,hf⟩ := swapProof G 1 n
  obtain ⟨D,_,hd⟩ := swapProof G 0 n
  let P := A.val * F.val
  have hp : Simple P := simple_mul (simpleA A) (simpleA F)
  have vp : P.val = B (-b) a (-d) c := by simp [P,h,hf,epsilon,block_mul]
  have rr : ∃ R : FiniteGL (Lambda G) (n+n), Simple R ∧
      R.val = B (-(E • c)) d (-a) (E • b) := by
    rcases epsCases G k with e|e
    · refine ⟨D.val * A.val * (-signGL G n),
        simple_mul (simple_mul (simpleA D) (simpleA A)) (simple_neg sign_simple),?_⟩
      rw [e]; simp [h,hd,sign_val,J,block_mul,epsilon]
      ext i j : 1
      induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [block_apply]
    · refine ⟨signGL G n * D.val * A.val,
        simple_mul (simple_mul sign_simple (simpleA D)) (simpleA A),?_⟩
      rw [e]; simp [h,hd,sign_val,J,block_mul,epsilon]
  obtain ⟨R,hr,vr⟩ := rr
  unfold mat
  rw [← vp,← vr]
  obtain ⟨ac,bd,ad,da,qa,qb⟩ := laws A h
  have l := eq_neg_of_add_eq_zero_left ac
  have r := eq_neg_of_add_eq_zero_left bd
  apply triangular P R _ hp hr
  · rw [vp,vr,block_adj,block_mul,← bone (G:=G) (n:=n)]
    congr 1
    all_goals rcases epsCases G k with e|e <;> simp [e,l,r,add_comm] at ad da ⊢ <;> simp [ad,da]
  · unfold diag
    rw [vr,block_adj,block_adj,block_mul,block_mul,blocksum,← bzero (G:=G) (n:=n)]
    congr 1
    all_goals rcases epsCases G k with e|e <;> simp [e,l,r]
  · intro i
    rw [vr,diag,block_adj,block_mul]
    induction i using Fin.addCases with
    | left i => rcases epsCases G k with e|e <;> simp [e,block_apply,qa]
    | right i =>
      have g := proj_eps (k:=k) ((adj b * d) i i)
      rw [qb] at g
      rcases epsCases G k with e|e <;>
        simpa [e,block_apply,adj,Matrix.mul_apply,map_sum,bar_mul] using g

theorem badd (x y z w r s t u : Sq G n) :
    B x y z w + B r s t u = B (x+r) (y+s) (z+t) (w+u) := by
  ext i j : 1
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [block_apply]

theorem appadd (x y z w : Columns G n) :
    append x y + append z w = append (x+z) (y+w) := by
  funext i
  induction i using Fin.addCases <;> simp

theorem sum_val {p q r s : Sq G n} (C : finiteSU G k (n+n))
    (h : ∀ x y, C.val.val *ᵥ weave x y = weave (B a b c d *ᵥ x) (B p q r s *ᵥ y)) :
    C.val.val = B (diag a p) (diag b q) (diag c r) (diag d s) := by
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨x,y,rfl⟩ := weave_cases v
  obtain ⟨x,z,rfl⟩ := split_vec x
  obtain ⟨y,w,rfl⟩ := split_vec y
  rw [h]
  simp [diag,block_vec,appadd]

theorem raw (A : finiteSU G k n) (h : A.val.val = B a b c d) :
    mat k a b c d *
      B (diag 0 (adj d)) (diag 1 (E • adj b)) (diag (E • (1 : Sq G n)) (E • adj c)) (diag 0 (adj a)) =
    B (diag a 0) (diag (-b) 1) (diag (-c) (E • (1 : Sq G n))) (diag d 0) *
      prime k a b c d := by
  have g : A.val.val * (A⁻¹).val.val = 1 := Units.mul_inv _
  rw [inverse A h,h,block_mul] at g
  obtain ⟨u,v,w,z⟩ := blocks g
  have f := congrArg (fun M => M * b) u
  have j := congrArg (fun M => M * b) w
  rw [add_mul,one_mul] at f
  rw [add_mul,zero_mul] at j
  rcases epsCases G k with e|e <;>
    simp [mat,prime,diag,block_mul,badd,e,← Matrix.mul_assoc] at u v w z f j ⊢
  all_goals
    have nf := congrArg Neg.neg f
    simp only [neg_add,neg_neg] at nf
    rw [w,z,j,nf,eq_neg_of_add_eq_zero_left v,eq_neg_of_add_eq_zero_right w]

theorem second (A : finiteSU G k n) (h : A.val.val = B a b c d)
    (T : finiteSU G k (n+n)) (ht : T.val.val = prime k a b c d) :
    simpleStabilizer T := by
  let P := lowerBlock (-a) * upperBlock (adj d)
  have sp : Simple P := simple_mul (simple_el (lowerBlock_mem _)) (simple_el (upperBlock_mem _))
  have g : A.val.val * (A⁻¹).val.val = 1 := Units.mul_inv _
  rw [inverse A h,h,block_mul] at g
  have eq : a * adj d + E • (b * adj c) = 1 := by
    rcases epsCases G k with e|e <;> simpa [e] using (blocks g).1
  have p : P.val = B 1 (adj d) (-a) (E • (b * adj c)) := by
    simp only [P,Units.val_mul,lower_val,upper_val,block_mul,one_mul,mul_one,zero_mul,add_zero,neg_mul]
    congr 1
    exact neg_add_eq_iff_eq_add.mpr eq.symm
  apply (stab_iff T).mpr
  refine ⟨P,sp,?_,?_⟩ <;> simp [p,ht,prime,block_apply]

theorem identityProof : identitySpec.{u} := by
  intro G _ k n A a b c d h
  obtain ⟨T,ht,st⟩ := first A h
  obtain ⟨S,_,hs⟩ := swapProof G k n
  obtain ⟨D,hd⟩ := sign_su A
  obtain ⟨L,hl⟩ := direct_sum S A⁻¹
  obtain ⟨R,hr⟩ := direct_sum D S
  let V := R⁻¹ * (T * L)
  have eq : T * L = R * V := (mul_inv_cancel_left _ _).symm
  have v : V.val.val = prime k a b c d := by
    have w : D.val.val = B a (-b) (-c) d := by simp [hd,h,J,block_mul]
    rw [hs,inverse A h] at hl
    rw [w,hs] at hr
    have u : T.val.val * L.val.val = R.val.val * prime k a b c d := by
      rw [ht,sum_val L hl,sum_val R hr]
      exact raw A h
    change (R.val⁻¹).val * (T.val.val * L.val.val) = _
    rw [u,← Matrix.mul_assoc,Units.inv_mul,one_mul]
  exact ⟨T,V,S,D,L,R,ht,v,st,second A h V v,hs,hd,hl,hr,eq⟩

def assoc (n : ℕ) : Fin (n+n+n) ≃ Fin (n+(n+n)) :=
  finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans <|
    (Equiv.sumAssoc _ _ _).trans <|
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

def flipLast (n : ℕ) : Fin (n+n+n) ≃ Fin (n+(n+n)) :=
  (assoc n).trans <| finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.symm.trans
      ((Equiv.sumComm _ _).trans finSumFinEquiv))).trans finSumFinEquiv

omit [Group G] in
theorem rebracket (x y z : Columns G (n+n)) :
    planesMap (assoc n).symm (weave (weave x y) z) = weave x (weave y z) := by
  funext i
  induction i using Fin.addCases <;> rename_i j <;> induction j using Fin.addCases
  all_goals try simp [planesMap,weave,assoc]
  all_goals rename_i l; induction l using Fin.addCases <;> simp

omit [Group G] in
theorem reorder (x y z : Columns G (n+n)) :
    planesMap (flipLast n) (weave x (weave y z)) = weave (weave x z) y := by
  funext i
  induction i using Fin.addCases <;> rename_i j <;> induction j using Fin.addCases
  all_goals try simp [planesMap,weave,flipLast,assoc]
  all_goals rename_i l; induction l using Fin.addCases <;> simp

theorem decompose (M : Sq G (n+n)) : ∃ a b c d : Sq G n, M = B a b c d := by
  refine ⟨M.submatrix (castAdd n) (castAdd n), M.submatrix (castAdd n) (natAdd n),
    M.submatrix (natAdd n) (castAdd n), M.submatrix (natAdd n) (natAdd n),?_⟩
  ext i j : 1
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [block_apply]

theorem extWeave {m : ℕ} {X Y : finiteSU G k (n+m)}
    (h : ∀ x y, X.val.val *ᵥ weave (n:=n) (m:=m) x y = Y.val.val *ᵥ weave (n:=n) (m:=m) x y) : X = Y := by
  apply Subtype.ext
  apply Units.ext
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨x,y,rfl⟩ := weave_cases v
  exact h x y

theorem stableProof : stableSpec.{u} := by
  intro G _ k n A
  obtain ⟨a,b,c,d,h⟩ := decompose A.val.val
  obtain ⟨T,V,S,D,L,R,_,_,st,sv,hs,hd,hl,hr,eq⟩ := identityProof A a b c d h
  obtain ⟨S₀,rs,es⟩ := swapProof G k n
  have ss : S₀ = S := Subtype.ext (Units.ext (es.trans hs.symm))
  subst S₀
  obtain ⟨D₀,C,ed,rc,hc⟩ := graphProof A
  have dd : D₀ = D := Subtype.ext (Units.ext (ed.trans hd.symm))
  subst D₀
  change ∀ x y, L.val.val *ᵥ weave x y = weave (S.val.val *ᵥ x) ((A⁻¹).val.val *ᵥ y) at hl
  change ∀ x y, R.val.val *ᵥ weave x y = weave (D.val.val *ᵥ x) (S.val.val *ᵥ y) at hr
  change ∀ x y, C.val.val *ᵥ weave x y = weave (A.val.val *ᵥ x) (D.val.val *ᵥ y) at hc
  obtain ⟨CS,hcs⟩ := direct_sum C S
  obtain ⟨AR,har⟩ := direct_sum A R
  have rar : toSU AR ∈ RU G k := by
    apply perm_ru AR CS (assoc n).symm _ (sum_ru C S CS hcs rc rs)
    intro v
    obtain ⟨p,z,rfl⟩ := weave_cases v
    obtain ⟨x,y,rfl⟩ := weave_cases p
    rw [rebracket,har,hr,hcs,hc,rebracket]
  obtain ⟨AL,hal⟩ := direct_sum A L
  obtain ⟨IT,hit⟩ := direct_sum (1 : finiteSU G k n) T
  obtain ⟨IV,hiv⟩ := direct_sum (1 : finiteSU G k n) V
  simp only [Subgroup.coe_one,Units.val_one,Matrix.one_mulVec] at hit hiv
  have rit := right_ru T IT hit (Subgroup.subset_closure (Or.inl ⟨_,T,st,rfl⟩))
  have riv := right_ru V IV hiv (Subgroup.subset_closure (Or.inl ⟨_,V,sv,rfl⟩))
  have big : IT * AL = AR * IV := by
    apply extWeave (n:=n) (m:=n+n)
    intro x y
    have e : T.val.val * L.val.val = R.val.val * V.val.val :=
      congrArg (fun U => U.val.val) eq
    simp only [Subgroup.coe_mul,Units.val_mul,← Matrix.mulVec_mulVec,hal,hit,hiv,har]
    rw [Matrix.mulVec_mulVec,e,Matrix.mulVec_mulVec]
  have ral : toSU AL ∈ RU G k := by
    rw [eq_inv_mul_of_mul_eq big] -- solve the product equation
    rw [map_mul,map_inv,map_mul]
    exact mul_mem (inv_mem rit) (mul_mem rar riv)
  obtain ⟨X,hx⟩ := direct_sum A A⁻¹
  refine ⟨X,?_,hx⟩
  obtain ⟨XS,hxs⟩ := direct_sum X S
  have rxs : toSU XS ∈ RU G k := by
    apply perm_ru XS AL (flipLast n) _ ral
    intro v
    obtain ⟨x,p,rfl⟩ := weave_cases v
    obtain ⟨y,z,rfl⟩ := weave_cases p
    rw [reorder,hxs,hx,hal,hl,reorder]
  obtain ⟨IS,his⟩ := direct_sum (1 : finiteSU G k (n+n)) S
  obtain ⟨XI,hxi⟩ := direct_sum X (1 : finiteSU G k n)
  simp only [Subgroup.coe_one,Units.val_one,Matrix.one_mulVec] at his hxi
  have ris := right_ru S IS his rs
  have split : XS = XI * IS := by
    apply extWeave (n:=n+n) (m:=n)
    intro x y
    simp only [Subgroup.coe_mul,Units.val_mul,← Matrix.mulVec_mulVec,his,hxi,hxs]
  rw [split,map_mul,left_stable X XI hxi] at rxs
  simpa only [mul_inv_cancel_right] using (RU G k).mul_mem rxs ((RU G k).inv_mem ris)

end IndexGeometry.TOP08.Unitary.Wall
