import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Unitary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.QuadraticAlgebra
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.UnitaryBlocks

noncomputable section
namespace IndexGeometry.TOP08.Unitary
open Quadratic KTheoryFoundations ElementaryBlockFactorization
open scoped Matrix
universe u
attribute [-simp] Fin.natAdd_eq_addNat
variable {G : Type u} [Group G] {k n : ℕ}

theorem adj_mul (X Y : Sq G n) : adj (X * Y) = adj Y * adj X := by
  ext i j : 1
  simp [adj, Matrix.mul_apply, map_sum, bar_mul]

@[simp] theorem adj_one : adj (1 : Sq G n) = 1 := by
  ext i j : 1
  simp [adj, Matrix.one_apply, apply_ite bar, eq_comm]

theorem stab_iff (A : finiteSU G k n) : simpleStabilizer A ↔
    ∃ P : FiniteGL (Lambda G) n, Simple P ∧
      (∀ i j, A.val.val (Fin.castAdd n i) (Fin.castAdd n j) = P.val i j) ∧
      (∀ i j, A.val.val (Fin.natAdd n i) (Fin.castAdd n j) = 0) := by
  have e (P : FiniteGL (Lambda G) n) (j : Fin n) (r : Fin (n+n)) :
      (formation A).2 j r = ∑ i, (formation A).1 i r * P.val i j ↔
      A.val.val r (Fin.castAdd n j) = ∑ i, unitColumn G (Fin.castAdd n i) r * P.val i j := by
    simp [formation,meridian,unitColumn]
  unfold simpleStabilizer SameLagrangianBasis
  refine exists_congr fun P => and_congr_right fun _ => ?_
  simp_rw [e]
  have a (i j : Fin n) : unitColumn G (Fin.castAdd n i) (Fin.natAdd n j) = 0 :=
    congrFun (left_zero i) j
  constructor
  · intro h
    exact ⟨fun i j => by simpa [unitColumn,Pi.single_apply,ite_mul] using h j (Fin.castAdd n i),
      fun i j => by simpa [a] using h j (Fin.natAdd n i)⟩
  · rintro ⟨h,g⟩ j r
    induction r using Fin.addCases
    · simp [h,unitColumn,Pi.single_apply,ite_mul]
    · simp [g,a]

/-- The longitude refinement gives representatives on the diagonal. Fill the strict upper triangle directly. -/
theorem skew_rep (C : Sq G n)
    (h : ∀ i j, bar (C j i) + epsilon G k * C i j = 0)
    (q : ∀ i, project k (bar (C i i)) = 0) :
    ∃ D : Sq G n, D - epsilon G k • adj D = C := by
  choose d hd using fun i => (relation_iff _).mp (q i)
  refine ⟨Matrix.of fun i j => if i = j then bar (d i) else if i < j then C i j else 0, ?_⟩
  ext i j : 1
  rcases lt_trichotomy i j with l|rfl|l
  · simp [adj,l,l.ne,l.ne',l.not_gt]
  · have hh := congrArg bar (hd i)
    simpa [adj,bar_mul,eps_comm] using hh
  · have hh := congrArg bar (h j i)
    simp only [map_add,bar_bar,bar_mul,bar_eps,eps_comm,map_zero] at hh
    simp [adj,l,l.ne,l.ne',l.not_gt]
    rcases epsCases G k with e|e <;> simp [e] at hh ⊢ <;> simpa using (eq_neg_of_add_eq_zero_left hh).symm

theorem factorProof : BlockSpec.factor.{u} := by
  intro G _ k n A
  rw [stab_iff]
  constructor
  · rintro ⟨P,hp,pl,z⟩
    let Q : Sq G n := Matrix.of fun i j => A.val.val (Fin.castAdd n i) (Fin.natAdd n j)
    let T : Sq G n := Matrix.of fun i j => A.val.val (Fin.natAdd n i) (Fin.natAdd n j)
    obtain ⟨hs,pa,qa⟩ : SimpleIsometry (hyperbolic G k n) (hyperbolic G k n) A.val := A.property
    have pair (i j : Fin (n+n)) := pa (unitColumn G i) (unitColumn G j)
    simp only [unitColumn, Matrix.mulVec_single_one] at pair
    have ht : adj P.val * T = 1 := by
      ext i j : 1
      have b := pair (Fin.castAdd n i) (Fin.natAdd n j)
      change _ = gram (hyperbolic G k n) (Fin.castAdd n i) (Fin.natAdd n j) at b
      rw [hyp_gram,block_apply] at b
      simpa [hyperbolic,crossTerm,Matrix.col,pl,z,adj,Matrix.mul_apply,T] using b
    have ti : T = adj (P⁻¹).val := by
      calc
        _ = adj (P⁻¹).val * (adj P.val * T) := by rw [← Matrix.mul_assoc,← adj_mul,Units.mul_inv,adj_one,one_mul]
        _ = _ := by rw [ht,mul_one]
    let C := (P⁻¹).val * Q
    have cp (i j : Fin n) :
        crossTerm (n:=n) (A.val.val.col (Fin.natAdd n i)) (A.val.val.col (Fin.natAdd n j)) =
        bar (C j i) := by
      change (adj Q * T) i j = adj C i j
      rw [ti,show C = (P⁻¹).val * Q from rfl,adj_mul]
    have sk (i j : Fin n) : bar (C j i) + epsilon G k * C i j = 0 := by
      have b := pair (Fin.natAdd n i) (Fin.natAdd n j)
      change _ = gram (hyperbolic G k n) (Fin.natAdd n i) (Fin.natAdd n j) at b
      rw [hyp_gram,block_apply] at b
      simpa [hyperbolic,cp] using b
    have qu (i : Fin n) : project k (bar (C i i)) = 0 := by
      have b := qa (unitColumn G (Fin.natAdd n i))
      have cz : crossTerm (n:=n) (unitColumn G (Fin.natAdd n i)) (unitColumn G (Fin.natAdd n i)) = 0 := by
        have a (j : Fin n) : unitColumn G (Fin.natAdd n i) (Fin.castAdd n j) = 0 := congrFun (right_zero i) j
        simp [crossTerm,a]
      simp only [hyperbolic,cz,map_zero] at b
      simpa only [unitColumn,Matrix.mulVec_single_one,cp] using b
    obtain ⟨D,hd⟩ := skew_rep C sk qu
    refine ⟨P,D,hp,?_⟩
    rw [hd,H,upper_val,block_mul,← ti]
    have pc : P.val * C = Q := by rw [show C = (P⁻¹).val * Q from rfl,← Matrix.mul_assoc,Units.mul_inv,one_mul]
    simp only [pc,mul_one,mul_zero,zero_mul,add_zero,zero_add]
    ext i j : 1
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [block_apply,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,pl,z,Q,T] <;> rfl
  · rintro ⟨P,D,hp,h⟩
    rw [H,upper_val,block_mul] at h
    refine ⟨P,hp,?_,?_⟩ <;>
      simp only [h,block_apply,finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd,mul_one,mul_zero,zero_mul,add_zero] <;>
      intros <;> rfl


variable {m : ℕ}
open Fin (append castAdd natAdd)

theorem split_vec {α : Type*} (x : Fin (n+m) → α) :
    ∃ a b, x = append (m:=n) (n:=m) a b := by
  refine ⟨x ∘ castAdd m,x ∘ natAdd n,?_⟩
  funext i
  induction i using Fin.addCases <;> simp

theorem block_vec (A : Sq G n) (B : Matrix (Fin n) (Fin m) (Lambda G))
    (C : Matrix (Fin m) (Fin n) (Lambda G)) (D : Sq G m)
    (x : Columns G n) (y : Columns G m) :
    blockMatrix A B C D *ᵥ append x y =
      append (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  funext i
  induction i using Fin.addCases <;>
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_add,block_apply]

open private integral from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_2
def permGL (G : Type u) [Group G] (σ : Equiv.Perm (Fin n)) : FiniteGL (Lambda G) n :=
  FiniteGL.map (Int.castRingHom (Lambda G)) n (MatrixCriterion.perm σ)

theorem perm_simple (σ : Equiv.Perm (Fin n)) : Simple (permGL G σ) :=
  integral _

theorem perm_vec (σ : Equiv.Perm (Fin n)) (x : Columns G n) :
    (permGL G σ).val *ᵥ x = x ∘ σ := by
  have eq : (permGL G σ).val = σ.permMatrix (Lambda G) := by
    ext i j : 1
    change (Int.castRingHom (Lambda G)) (σ.permMatrix ℤ i j) = _
    simp [Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,apply_ite]
  rw [eq]
  funext j
  simp [Matrix.mulVec_eq_sum, Pi.single, Function.update, Equiv.eq_symm_apply]

def weave {α : Type*} (x : Fin (n+n) → α) (y : Fin (m+m) → α) :=
  append (append (x ∘ castAdd n) (y ∘ castAdd m))
    (append (x ∘ natAdd n) (y ∘ natAdd m))

@[simp] theorem weave_app {α : Type*} (a c : Fin n → α) (b d : Fin m → α) :
    weave (append a c) (append b d) = append (append a b) (append c d) := by
  simp [weave,Function.comp_def]

theorem weave_cases {α : Type*} (x : Fin ((n+m)+(n+m)) → α) :
    ∃ a : Fin (n+n) → α, ∃ b : Fin (m+m) → α, x = weave a b := by
  obtain ⟨l,r,rfl⟩ := split_vec x
  obtain ⟨a,b,rfl⟩ := split_vec l
  obtain ⟨c,d,rfl⟩ := split_vec r
  exact ⟨append a c,append b d,(weave_app ..).symm⟩


theorem transport {r s : ℕ} (e : Fin r ≃ Fin s) (A : FiniteGL (Lambda G) s)
    (h : Simple A) : ∃ B : FiniteGL (Lambda G) r, Simple B ∧
    ∀ x : Columns G s, B.val *ᵥ (x ∘ e) = (A.val *ᵥ x) ∘ e := by
  obtain rfl : r = s := Fin.equiv_iff_eq.mp ⟨e⟩
  refine ⟨permGL G e * A * permGL G e.symm,
    simple_mul (simple_mul (perm_simple _) h) (perm_simple _),fun x => ?_⟩
  simp only [Units.val_mul,← Matrix.mulVec_mulVec,perm_vec,Function.comp_assoc,
    Equiv.self_comp_symm,Function.comp_id]

def shuffle (n m : ℕ) : Fin ((n+m)+(n+m)) ≃ Fin ((n+n)+(m+m)) :=
  finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans <|
    (Equiv.sumSumSumComm _ _ _ _).trans <|
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

theorem shuffled {α : Type*} (x : Fin (n+n) → α) (y : Fin (m+m) → α) :
    append x y ∘ shuffle n m = weave x y := by
  funext i
  induction i using Fin.addCases <;>
    rename_i j <;> induction j using Fin.addCases <;>
    simp [shuffle,weave,Equiv.sumSumSumComm]

theorem weave_cross (x y : Columns G (n+n)) (z w : Columns G (m+m)) :
    crossTerm (weave x z) (weave y w) = crossTerm x y + crossTerm z w := by
  simp [crossTerm,weave,Fin.sum_univ_add]

/-- Direct sum in meridian-first order, with both summands acting in their own coordinates. -/
theorem direct_sum (A : finiteSU G k n) (B : finiteSU G k m) :
    ∃ C : finiteSU G k (n+m), ∀ x y, C.val.val *ᵥ weave x y =
      weave (A.val.val *ᵥ x) (B.val.val *ᵥ y) := by
  obtain ⟨sa,pa,qa⟩ : SimpleIsometry (hyperbolic G k n) (hyperbolic G k n) A.val := A.property
  obtain ⟨sb,pb,qb⟩ : SimpleIsometry (hyperbolic G k m) (hyperbolic G k m) B.val := B.property
  obtain ⟨C,sc,hc⟩ := transport (shuffle n m) _ (simple_block sa sb)
  have act (x y) : C.val *ᵥ weave x y = weave (A.val.val *ᵥ x) (B.val.val *ᵥ y) := by
    simpa only [shuffled,block_val,block_vec,Matrix.zero_mulVec,add_zero,zero_add] using hc (append x y)
  suffices hh : C ∈ finiteSU G k (n+m) from ⟨⟨C,hh⟩,act⟩
  refine ⟨sc,fun x y => ?_,fun x => ?_⟩
  · obtain ⟨a,b,rfl⟩ := weave_cases x
    obtain ⟨c,d,rfl⟩ := weave_cases y
    simp only [hyperbolic] at pa pb
    simp only [hyperbolic,act,weave_cross,map_add,mul_add]
    rw [add_add_add_comm,pa,pb,add_add_add_comm]
  · obtain ⟨a,b,rfl⟩ := weave_cases x
    simp only [hyperbolic] at qa qb
    simp only [hyperbolic,act,weave_cross,map_add,qa,qb]


theorem planes_act (A : finiteSU G k n) (v : Columns G (n+n)) :
    ((byPlanes A).val *ᵥ v) ∘ planeOrder n = A.val.val *ᵥ (v ∘ planeOrder n) := by
  change (A.val.val.submatrix (planeOrder n).symm (planeOrder n).symm *ᵥ v) ∘ _ = _
  rw [Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_assoc]

theorem stable_ext {a b : ℕ} (e : a = b) (A : FiniteGL (Lambda G) a)
    (B : FiniteGL (Lambda G) b) (h : ∀ v : Columns G b,
      A.val *ᵥ (v ∘ finCongr e) = (B.val *ᵥ v) ∘ finCongr e) :
    StableGL.ofFinite a A = StableGL.ofFinite b B := by
  subst b
  exact congrArg _ (Units.ext (Matrix.mulVec_injective (funext h)))

theorem plane_append (x : Columns G (n+n)) (y : Columns G (m+m))
    (e : n+m+(n+m) = n+n+(m+m)) :
    (append x y ∘ finCongr e) ∘ planeOrder (n+m) =
    weave (x ∘ planeOrder n) (y ∘ planeOrder m) := by
  have l (i : Fin n) :
      finCongr e (planeOrder (n+m) (castAdd _ (castAdd m i))) =
        castAdd (m+m) (planeOrder n (castAdd n i)) := by
    apply Fin.ext
    simp [planeOrder_meridian]
  have r (i : Fin n) :
      finCongr e (planeOrder (n+m) (natAdd _ (castAdd m i))) =
        castAdd (m+m) (planeOrder n (natAdd n i)) := by
    apply Fin.ext
    simp [planeOrder_longitude]
  have l' (i : Fin m) :
      finCongr e (planeOrder (n+m) (castAdd _ (natAdd n i))) =
        natAdd (n+n) (planeOrder m (castAdd m i)) := by
    apply Fin.ext
    simp [planeOrder_meridian]; omega
  have r' (i : Fin m) :
      finCongr e (planeOrder (n+m) (natAdd _ (natAdd n i))) =
        natAdd (n+n) (planeOrder m (natAdd m i)) := by
    apply Fin.ext
    simp [planeOrder_longitude]; omega
  funext i
  induction i using Fin.addCases <;> rename_i j <;> induction j using Fin.addCases <;>
    simp [weave,l,r,l',r']

/-- After plane ordering, adding identity planes on the right is ordinary GL stabilization. -/
theorem left_stable (A : finiteSU G k n) (C : finiteSU G k (n+m))
    (act : ∀ x y, C.val.val *ᵥ weave x (m:=m) y = weave (A.val.val *ᵥ x) y) :
    toSU C = toSU A := by
  apply Subtype.ext
  change StableGL.ofFinite _ (byPlanes C) = StableGL.ofFinite _ (byPlanes A)
  rw [← StableGL.ofFinite_blockGL (Nat.le_add_right (n+n) (m+m)),← blockDiagonal_one]
  apply stable_ext (by omega)
  intro v
  obtain ⟨x,y,rfl⟩ := split_vec v
  suffices ∀ f g : Columns G (n+m+(n+m)), f ∘ planeOrder (n+m) = g ∘ planeOrder (n+m) → f = g by
    apply this
    rw [planes_act,plane_append,act,block_val,block_vec]
    simp only [Matrix.zero_mulVec,Units.val_one,Matrix.one_mulVec,add_zero,zero_add,plane_append,planes_act]
  intro f g h
  funext i
  obtain ⟨j,rfl⟩ := (planeOrder (n+m)).surjective i
  exact congrFun h j

def planesMap (e : Fin n ≃ Fin m) (x : Columns G (m+m)) : Columns G (n+n) :=
  append (x ∘ castAdd m ∘ e) (x ∘ natAdd m ∘ e)

theorem perm_ru (A : finiteSU G k n) (B : finiteSU G k m) (e : Fin n ≃ Fin m)
    (h : ∀ x, A.val.val *ᵥ planesMap e x = planesMap e (B.val.val *ᵥ x))
    (hb : toSU B ∈ RU G k) : toSU A ∈ RU G k := by
  obtain rfl : n = m := Fin.equiv_iff_eq.mp ⟨e⟩
  let P := permGL G e
  let D := blockDiagonal P P
  have pd (x : Columns G (n+n)) : D.val *ᵥ x = planesMap e x := by
    obtain ⟨a,b,rfl⟩ := split_vec x
    simp [D,P,block_val,block_vec,perm_vec,planesMap,Function.comp_def]
  have ct (x y : Columns G (n+n)) : crossTerm (D.val *ᵥ x) (D.val *ᵥ y) = crossTerm x y := by
    simp only [pd,planesMap,crossTerm,Fin.append_left,Fin.append_right,Function.comp_apply]
    exact e.sum_comp (fun i => bar (x (castAdd n i)) * y (natAdd n i))
  have sd : D ∈ finiteSU G k n :=
    ⟨simple_block (perm_simple _) (perm_simple _),by simp [hyperbolic,ct],by simp [hyperbolic,ct]⟩
  let F : finiteSU G k n := ⟨D,sd⟩
  have sf : simpleStabilizer F := by
    apply (stab_iff _).mpr
    refine ⟨P,perm_simple _,?_,?_⟩ <;> simp [F,D,block_val,block_apply]
  have rf : toSU F ∈ RU G k := Subgroup.subset_closure (Or.inl ⟨n,F,sf,rfl⟩)
  have eq : A * F = F * B := by
    apply Subtype.ext
    apply Units.ext
    apply Matrix.mulVec_injective
    funext x
    change (A.val.val * D.val) *ᵥ x = (D.val * B.val.val) *ᵥ x
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,pd,pd,h]
  rw [eq_mul_inv_of_mul_eq eq,map_mul,map_inv,map_mul]
  exact mul_mem (mul_mem rf hb) (inv_mem rf)


theorem right_ru (B : finiteSU G k m) (C : finiteSU G k (n+m))
    (act : ∀ x y, C.val.val *ᵥ weave (n:=n) x y = weave x (B.val.val *ᵥ y))
    (hb : toSU B ∈ RU G k) : toSU C ∈ RU G k := by
  obtain ⟨D,hd⟩ := direct_sum B (1 : finiteSU G k n)
  simp only [Subgroup.coe_one,Units.val_one,Matrix.one_mulVec] at hd
  let e : Fin (n+m) ≃ Fin (m+n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  have p (x : Columns G (m+m)) (y : Columns G (n+n)) :
      planesMap e (weave x y) = weave y x := by
    funext i
    induction i using Fin.addCases <;> rename_i j <;> induction j using Fin.addCases <;>
      simp [e,planesMap,weave]
  apply perm_ru C D e _ (by rwa [left_stable B D hd])
  intro v
  obtain ⟨x,y,rfl⟩ := weave_cases v
  rw [p,act,hd,p]

theorem sum_ru (A : finiteSU G k n) (B : finiteSU G k m) (C : finiteSU G k (n+m))
    (act : ∀ x y, C.val.val *ᵥ weave x y = weave (A.val.val *ᵥ x) (B.val.val *ᵥ y))
    (ha : toSU A ∈ RU G k) (hb : toSU B ∈ RU G k) : toSU C ∈ RU G k := by
  obtain ⟨D,hd⟩ := direct_sum A (1 : finiteSU G k m)
  obtain ⟨E,he⟩ := direct_sum (1 : finiteSU G k n) B
  simp only [Subgroup.coe_one,Units.val_one,Matrix.one_mulVec] at hd he
  have eq : C = D * E := by
    apply Subtype.ext
    apply Units.ext
    apply Matrix.mulVec_injective
    funext v
    obtain ⟨x,y,rfl⟩ := weave_cases v
    change _ = (D.val.val * E.val.val) *ᵥ _
    rw [← Matrix.mulVec_mulVec,he,hd,act]
  rw [eq,map_mul,left_stable A D hd]
  exact mul_mem ha (right_ru B E he hb)

def swapMat (G : Type u) [Group G] (k n : ℕ) :=
  blockMatrix 0 1 (epsilon G k • (1 : Sq G n)) 0

theorem swap_act (x y : Columns G n) :
    swapMat G k n *ᵥ append x y = append y (epsilon G k • x) := by
  simp [swapMat,block_vec,Matrix.smul_mulVec]

theorem swapProof : BlockSpec.swap.{u} := by
  intro G _ k n
  induction n with
  | zero =>
    refine ⟨1,by simp,?_⟩
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨A,ha,ea⟩ := ih
    obtain ⟨B,eb,hb⟩ := interchange_mem G k
    change A.val.val = swapMat G k n at ea
    have b : B.val.val = swapMat G k 1 := by
      rw [eb]
      ext i j : 1
      change Fin (1+1) at i j
      induction i using Fin.addCases <;> rename_i i <;>
        induction j using Fin.addCases <;> rename_i j <;>
        fin_cases i <;> fin_cases j <;>
        simp [swapMat,block_apply,interchange] <;> try rfl
      change epsilon G k = epsilon G k * (1 : Sq G 1) 0 0
      simp
    obtain ⟨C,hc⟩ := direct_sum A B
    refine ⟨C,sum_ru A B C hc ha hb,?_⟩
    change C.val.val = swapMat G k (n+1)
    apply Matrix.mulVec_injective
    funext v
    obtain ⟨x,y,rfl⟩ := weave_cases v
    obtain ⟨a,c,rfl⟩ := split_vec x
    obtain ⟨d,f,rfl⟩ := split_vec y
    rw [hc,ea,b,swap_act,swap_act,weave_app,weave_app,swap_act]
    congr 1
    funext i
    induction i using Fin.addCases <;> simp


def signGL (G : Type u) [Group G] (n : ℕ) : FiniteGL (Lambda G) (n+n) :=
  blockDiagonal 1 (-1 : FiniteGL (Lambda G) n)

theorem sign_simple : Simple (signGL G n) :=
  simple_block simple_one (simple_neg simple_one)

theorem sign_val : (signGL G n).val = J G n := rfl

theorem sign_act (x y : Columns G n) :
    J G n *ᵥ append x y = append x (-y) := by
  simp [J,block_vec,Matrix.neg_mulVec]

theorem sign_twice (x : Columns G (n+n)) : J G n *ᵥ J G n *ᵥ x = x := by
  obtain ⟨a,b,rfl⟩ := split_vec x
  rw [sign_act,sign_act,neg_neg]

theorem sign_cross (x y : Columns G (n+n)) :
    crossTerm (J G n *ᵥ x) (J G n *ᵥ y) = -crossTerm x y := by
  obtain ⟨a,b,rfl⟩ := split_vec x
  obtain ⟨c,d,rfl⟩ := split_vec y
  simp [sign_act,crossTerm,Finset.sum_neg_distrib]

theorem sign_su (A : finiteSU G k n) :
    ∃ B : finiteSU G k n, B.val.val = J G n * A.val.val * J G n := by
  obtain ⟨sa,pa,qa⟩ : SimpleIsometry (hyperbolic G k n) (hyperbolic G k n) A.val := A.property
  let D := signGL G n * A.val * signGL G n
  suffices D ∈ finiteSU G k n from ⟨⟨D,this⟩,rfl⟩
  refine ⟨simple_mul (simple_mul sign_simple sa) sign_simple,fun x y => ?_,fun x => ?_⟩
  · have negP (v w : Columns G (n+n)) :
        (hyperbolic G k n).pairing (J G n *ᵥ v) (J G n *ᵥ w) =
        -(hyperbolic G k n).pairing v w := by
      simp [hyperbolic,sign_cross,add_comm]
    simp only [D,Units.val_mul,← Matrix.mulVec_mulVec,sign_val,negP,pa,neg_neg]
  · simp only [hyperbolic] at qa
    simp only [D,Units.val_mul,← Matrix.mulVec_mulVec,sign_val,hyperbolic,sign_cross,map_neg,qa,neg_neg]

def P₀ (G : Type u) [Group G] (n : ℕ) :=
  lowerBlock (1 : Sq G n) * signGL G n

def Q₀ (G : Type u) [Group G] (n : ℕ) :=
  signGL G n * upperBlock (1 : Sq G n)

theorem P_act (a b : Columns G n) :
    (P₀ G n).val *ᵥ append a b = append a (a + -b) := by
  simp [P₀,← Matrix.mulVec_mulVec,sign_val,sign_act,lower_val,block_vec]

theorem Q_act (a b : Columns G n) :
    (Q₀ G n).val *ᵥ append a b = append (a+b) (-b) := by
  simp [Q₀,← Matrix.mulVec_mulVec,sign_val,sign_act,upper_val,block_vec]

/-- Apply the inverse interchange on the primed planes, then the hyperbolic lift of P₀. The inverse avoids an epsilon on the second family of graph generators. -/
theorem graph_change (G : Type u) [Group G] (k n : ℕ) :
    ∃ D : finiteSU G k (n+n), toSU D ∈ RU G k ∧
      ∀ x : Columns G (n+n), D.val.val *ᵥ append x 0 = weave x (J G n *ᵥ x) := by
  let F := blockDiagonal (P₀ G n) (Q₀ G n)
  have sp : Simple (P₀ G n) := simple_mul (simple_el (lowerBlock_mem _)) sign_simple
  have sq : Simple (Q₀ G n) := simple_mul sign_simple (simple_el (upperBlock_mem _))
  have act (a b c d : Columns G n) :
      F.val *ᵥ append (append a b) (append c d) =
        append (append a (a + -b)) (append (c+d) (-d)) := by
    simp [F,block_val,block_vec,P_act,Q_act]
  have ct (x y : Columns G ((n+n)+(n+n))) :
      crossTerm (F.val *ᵥ x) (F.val *ᵥ y) = crossTerm x y := by
    obtain ⟨a,b,rfl⟩ := split_vec x
    obtain ⟨c,d,rfl⟩ := split_vec y
    obtain ⟨a₁,a₂,rfl⟩ := split_vec a
    obtain ⟨b₁,b₂,rfl⟩ := split_vec b
    obtain ⟨c₁,c₂,rfl⟩ := split_vec c
    obtain ⟨d₁,d₂,rfl⟩ := split_vec d
    simp [act,crossTerm,Fin.sum_univ_add,mul_add,add_mul,Finset.sum_add_distrib]
    abel
  have sf : F ∈ finiteSU G k (n+n) :=
    ⟨simple_block sp sq,by simp [hyperbolic,ct],by simp [hyperbolic,ct]⟩
  let U : finiteSU G k (n+n) := ⟨F,sf⟩
  have su : simpleStabilizer U := by
    apply (stab_iff _).mpr
    refine ⟨P₀ G n,sp,?_,?_⟩ <;> simp [U,F,block_val,block_apply]
  have ru : toSU U ∈ RU G k := Subgroup.subset_closure (Or.inl ⟨_,U,su,rfl⟩)
  obtain ⟨S,hs,es⟩ := swapProof G k n
  change S.val.val = swapMat G k n at es
  obtain ⟨V,hv⟩ := direct_sum (1 : finiteSU G k n) S
  simp only [Subgroup.coe_one,Units.val_one,Matrix.one_mulVec] at hv
  have rv := right_ru S V hv hs
  refine ⟨U * V⁻¹,by rw [map_mul,map_inv]; exact mul_mem ru (inv_mem rv),?_⟩
  intro x
  obtain ⟨a,b,rfl⟩ := split_vec x
  have zero : append (0 : Columns G n) (0 : Columns G n) = 0 := by
    funext i
    induction i using Fin.addCases <;> simp
  have pre : V.val.val *ᵥ weave (append a 0) (append 0 b) = append (append a b) 0 := by
    rw [hv,es,swap_act,smul_zero,weave_app,zero]
  change (F.val * (V.val⁻¹).val) *ᵥ _ = _
  rw [← pre,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec _ (V.val⁻¹).val,Units.inv_mul,
    Matrix.one_mulVec,weave_app,act,sign_act,weave_app]
  simp


theorem stab_of_action (A : finiteSU G k n) (P : FiniteGL (Lambda G) n) (hp : Simple P)
    (h : ∀ x : Columns G n, A.val.val *ᵥ append x 0 = append (P.val *ᵥ x) 0) :
    simpleStabilizer A := by
  have col (i : Fin n) : A.val.val.col (castAdd n i) = append (P.val.col i) 0 := by
    have eq : append (unitColumn G i) (0 : Columns G n) = unitColumn G (castAdd n i) := by
      funext j
      induction j using Fin.addCases with
      | left j => rw [Fin.append_left]; exact (congrFun (left_unit i) j).symm
      | right j => rw [Fin.append_right]; exact (congrFun (left_zero i) j).symm
    have b := h (unitColumn G i)
    rw [eq] at b
    simpa only [unitColumn,Matrix.mulVec_single_one] using b
  apply (stab_iff _).mpr
  refine ⟨P,hp,fun i j => ?_,fun i j => ?_⟩
  · simpa [Matrix.col] using congrFun (col j) (castAdd n i)
  · simpa [Matrix.col] using congrFun (col j) (natAdd n i)

theorem graphProof : BlockSpec.graph.{u} := by
  intro G _ k n A
  obtain ⟨B,hb⟩ := sign_su A
  obtain ⟨C,hc⟩ := direct_sum A B
  refine ⟨B,C,hb,?_,hc⟩
  obtain ⟨D,rd,hd⟩ := graph_change G k n
  have stab : simpleStabilizer (D⁻¹ * (C * D)) := by
    apply stab_of_action _ A.val
    · exact (show SimpleIsometry (hyperbolic G k n) (hyperbolic G k n) A.val from A.property).1
    intro x
    change ((D.val⁻¹).val * (C.val.val * D.val.val)) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hd,hc,hb,
      ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,sign_twice,← hd,
      Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec]
  have r : toSU (D⁻¹ * (C * D)) ∈ RU G k :=
    Subgroup.subset_closure (Or.inl ⟨_,_,stab,rfl⟩)
  have q := (RU G k).mul_mem ((RU G k).mul_mem rd r) ((RU G k).inv_mem rd)
  simpa only [map_mul,map_inv,mul_inv_cancel_left,mul_inv_cancel_right] using q

end IndexGeometry.TOP08.Unitary

