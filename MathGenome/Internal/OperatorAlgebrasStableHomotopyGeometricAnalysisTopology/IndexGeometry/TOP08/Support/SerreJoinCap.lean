import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SerreJoinCap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SerreJoin
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.AlexanderWhitney

noncomputable section
namespace IndexGeometry.TOP08.SerreJoinCap
open Classical Convexity DualCells SerreJoin ThickCap
open P202Specs.SingularChains (face simplexEquiv)
open P202Specs.AlexanderWhitney P202.AlexanderWhitney
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
variable {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
  {R : C(P,Y)} {B : Set P} {k p i j q : ℕ}

/-- Keep the entire horizontal face and skip the first k vertical vertices. -/
def cut (i : ℕ) (e : i+j+1 = p+k) (a : Fin (p+1)) : Fin (i+j+1+1) :=
  ⟨if a.val ≤ i then a.val else a.val+k, by split <;> omega⟩

def coeff (V : Co (integers P) k) (l : k ≤ j) (s : S P j) : ℤ :=
  V (interval s 0 k (by omega))

def T (V : Co (integers P) k) (l : k ≤ j) (e : i+j+1 = p+k)
    (s : Simplex R i j) : ZChain Y p :=
  Finsupp.single (SerreJoin.pull (cut i e) s.θ) (coeff V l s.τ)

def sign (i k : ℕ) := (-1 : ℤ)^i * (-1 : ℤ)^(i*k)

variable (R B) (V : Co (integers P) k)
def E (i : ℕ) : J R B i k →+ ZChain Y i :=
  SerreJoin.extend fun s => Finsupp.single s.val.σ (V s.val.τ)

/-- The join has sign (-1)^i after the signed vertical cap. Moving the
    degree-k differential past the homotopy gives the additional (-1)^k. -/
def H (p : ℕ) : Family R B p := fun i j =>
  if l : k ≤ j then
    if e : i+j+1 = p+k then
      SerreJoin.extend fun s => ((-1 : ℤ)^k * sign i k) • T V l e s.val
    else 0
  else 0

variable {R B V} (hv : cocycle (integers P) B V)
include hv
lemma E_gen (s : Simplex R i k) :
    E R B V i (gen B s) = Finsupp.single s.σ (V s.τ) := by
  by_cases hs : inside B s.τ
  · rw [gen_zero R B s hs,map_zero,hv.1 _ hs,Finsupp.single_zero]
  simp [gen,hs,E,extend_single]

lemma H_gen (l : k ≤ j) (e : i+j+1 = p+k) (s : Simplex R i j) :
    H R B V p i j (gen B s) = ((-1 : ℤ)^k * sign i k) • T V l e s := by
  by_cases hs : inside B s.τ
  · have hz : coeff V l s.τ = 0 := hv.1 _ (fun x =>
      hs ((SimplexCategory.toTop₀.map (intervalInclusion 0 k j (by omega))).hom x))
    rw [gen_zero R B s hs,map_zero,T,hz,Finsupp.single_zero,smul_zero]
  simp [H,l,e,gen,hs,extend_single]
omit hv

local macro "vertices" : tactic => `(tactic|
  (funext x; apply Fin.ext
   simp only [Function.comp_apply,cut,delH,delV,skipVertex,left,right,
     Fin.succAbove,Fin.lt_def,Fin.val_castSucc,Fin.val_succ,Fin.val_zero]
   split_ifs <;> (try simp only [Fin.val_castSucc,Fin.val_succ] at *) <;> omega))

def piece (V : Co (integers P) k) (l : k ≤ j) (e : i+j = p+k)
    (s : Simplex R i j) (a : Fin (p+2)) : ZChain Y p :=
  Finsupp.single (face a (SerreJoin.pull (cut i (p := p+1) (k := k) (j := j)
    (by omega)) s.θ)) (coeff V l s.τ)

def F (V : Co (integers P) k) (s : Simplex R i (k+q)) : ZChain Y (i+q) :=
  ∑ a : Fin (i+1), (-1 : ℤ)^a.val • piece V (by omega) (by omega) s ⟨a.val,by omega⟩

def G (V : Co (integers P) k) (s : Simplex R i (k+q)) : ZChain Y (i+q) :=
  ∑ a : Fin (q+1), (-1 : ℤ)^a.val • piece V (by omega) (by omega) s ⟨i+1+a.val,by omega⟩

lemma bd_single (t : S Y (p+1)) (m : ℤ) :
    SerreJoin.bd Y p (Finsupp.single t m) = ∑ a : Fin (p+2),
    (-1 : ℤ)^a.val • Finsupp.single (face a t) m :=
  P202.SingularChains.boundary_single ℤ ℤ _ _ _ _

lemma split_bd (s : Simplex R i (k+q)) :
    SerreJoin.bd Y (i+q) (T V (by omega) (by omega) s) =
    F V s + (-1 : ℤ)^(i+1) • G V s := by
  unfold T
  rw [bd_single,sum_split i q]
  unfold F G piece
  simp only [Finset.smul_sum,pow_add,mul_smul]

lemma face_h (s : Simplex R (i+1) (k+q)) (a : Fin (i+2)) :
    T (p := i+1+q) V (by omega) (by omega) (Simplex.hFace a s) =
    piece V (p := i+1+q) (by omega) (by omega) s ⟨a.val,by omega⟩ := by
  unfold T piece
  rw [thetaH,tauH,pull_face,pull_pull,pull_pull]
  congr 2
  vertices

lemma face_v_right (s : Simplex R i (k+q+1)) (a : Fin (q+1)) :
    T (p := i+(q+1)) V (by omega) (by omega)
      (Simplex.vFace ⟨k+1+a.val,by omega⟩ s) =
    piece V (p := i+(q+1)) (by omega) (by omega) s ⟨i+1+a.succ.val,by omega⟩ := by
  unfold T piece coeff
  simp only [Simplex.vFace]
  refine congrArg₂ Finsupp.single ?_ (congrArg V (interval_face_front_right k q s.τ a))
  rw [pull_face,pull_pull,pull_pull]
  apply congrArg (fun f => SerreJoin.pull f s.θ)
  vertices

def common (s : Simplex R i (k+q+1)) : S Y (i+(q+1)) :=
  face ⟨i+1,by omega⟩ (SerreJoin.pull
    (cut i (p := i+(q+1)+1) (j := k+q+1) (k := k) (by omega)) s.θ)

lemma face_v_left (s : Simplex R i (k+q+1)) (a : Fin (k+1)) :
    T (p := i+(q+1)) V (by omega) (by omega)
      (Simplex.vFace ⟨a.val,by omega⟩ s) =
    Finsupp.single (common s) (V (face a.castSucc (interval s.τ 0 (k+1) (by omega)))) := by
  unfold T common coeff
  simp only [Simplex.vFace]
  refine congrArg₂ Finsupp.single ?_ (congrArg V (interval_face_front_left k q s.τ a))
  rw [pull_face,pull_pull,pull_pull]
  apply congrArg (fun f => SerreJoin.pull f s.θ)
  vertices

include hv
/-- The first k+1 terms combine by the cocycle equation to give face zero
    of the remaining vertical simplex. The later faces retain their order. -/
lemma v_sum (s : Simplex R i (k+q+1)) :
    (∑ a : Fin (k+q+2), (-1 : ℤ)^a.val •
      T (p := i+(q+1)) V (by omega) (by omega) (Simplex.vFace a s)) =
    (-1 : ℤ)^k • G (q := q+1) V s := by
  let t := interval s.τ 0 (k+1) (by omega)
  have h0 : (∑ a : Fin (k+2), (-1 : ℤ)^a.val • (V (face a t) : ℤ)) = 0 :=
    congrFun hv.2 t
  have hh := congrArg (Finsupp.singleAddHom (common s)) h0
  rw [Fin.sum_univ_castSucc] at hh
  rw [map_add,map_sum,map_zero] at hh
  simp only [map_zsmul] at hh
  dsimp only [t] at hh
  rw [face_interval_front_last k q s.τ] at hh
  simp only [Finsupp.singleAddHom_apply,
    Fin.val_castSucc,Fin.val_last,pow_succ,
    mul_neg_one,neg_smul,← sub_eq_add_neg,sub_eq_zero] at hh
  rw [sum_split k q]
  simp only [face_v_left,face_v_right]
  rw [hh,G,Fin.sum_univ_succ (n := q+1)]
  simp only [Fin.val_zero,Fin.val_succ,pow_zero,one_smul,smul_add,Finset.smul_sum,
    ← mul_smul,← pow_add,show ∀ n : ℕ, k+1+n = k+(n+1) from fun n => by omega]
  rfl

omit hv
lemma last_piece (s : Simplex R i k) :
    G (q := 0) V s = Finsupp.single s.σ (V s.τ) := by
  rw [G,Fin.sum_univ_one]
  simp only [Fin.val_zero,pow_zero,one_smul,piece,coeff]
  refine congrArg₂ Finsupp.single ?_ (congrArg V ?_)
  · rw [pull_face,pull_pull,Simplex.σ]
    apply congrArg (fun f => SerreJoin.pull f s.θ)
    vertices
  · have h : intervalInclusion 0 k k (by omega) = CategoryTheory.CategoryStruct.id _ := by
      ext x
      simp [intervalInclusion]
    simp [interval,h]

lemma first_piece (s : Simplex R 0 (k+q)) :
    F V s = Finsupp.single (mapped R (back (p := k) (q := 0+q) (by omega) s.τ))
      (coeff V (by omega) s.τ) := by
  rw [F,Fin.sum_univ_one]
  simp only [Fin.val_zero,pow_zero,one_smul,piece]
  apply congrArg (fun t => Finsupp.single t (coeff V (by omega) s.τ))
  rw [pull_face,pull_pull]
  let g : Fin (0+q+1) → Fin (k+q+1) := fun a => ⟨k+a.val,by omega⟩
  have e : cut 0 (p := 0+q+1) (j := k+q) (k := k) (by omega) ∘
      (⟨0,by omega⟩ : Fin (0+q+2)).succAbove = right 0 (k+q) ∘ g := by
    dsimp [g]
    vertices
  rw [e]
  apply (simplexEquiv (TopCat.of Y) (0+q)).injective
  ext x
  change eval _ x = _
  rw [eval_pull,StdSimplex.map_comp,s.back]
  unfold mapped
  rw [Equiv.apply_symm_apply]
  rfl

lemma square (n : ℕ) : (-1 : ℤ)^n * (-1 : ℤ)^n = 1 := by
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

include hv
lemma vertical_eq (s : Simplex R i (k+q)) :
    (-1 : ℤ)^(i*k) • G V s =
    row (E R B V) (i+q) i (k+q) (gen B s) +
    vertical (H R B V (i+q)) i (k+q) (gen B s) := by
  cases q with
  | zero =>
    have hz : vertical (H R B V i) i k (gen B s) = 0 := by
      cases k with
      | zero => rfl
      | succ k => simp [vertical,H]
    rw [last_piece]
    simp only [Nat.add_zero,hz,add_zero,row,dite_true]
    rw [E_gen hv]
  | succ q =>
    have hr : i ≠ i+(q+1) := by omega
    rw [row,dite_eq_right hr,zero_add]
    change _ = H R B V (i+(q+1)) i (k+q) (v R B i (k+q) (gen B s))
    rw [v_gen,map_zsmul,map_sum]
    simp only [map_zsmul,H_gen hv (j := k+q) (p := i+(q+1)) (i := i) (by omega) (by omega)]
    have swap (a : ℤ) (z : ZChain Y (i+(q+1))) :
        a • (((-1 : ℤ)^k * sign i k) • z) = ((-1 : ℤ)^k * sign i k) • a • z :=
      smul_comm _ _ _
    simp only [swap,← Finset.smul_sum]
    rw [v_sum hv,← mul_smul,← mul_smul,sign]
    congr 1
    symm
    calc
      _ = ((-1 : ℤ)^i * (-1)^i) * ((-1)^k * (-1)^k) * (-1)^(i*k) := by ring
      _ = _ := by rw [square,square,one_mul,one_mul]

lemma horizontal_eq (s : Simplex R i (k+q)) (hs : ¬ inside B s.τ) :
    sign i k • F V s =
    aug V (i+q) i (k+q) (gen B s) -
    horizontal (H R B V (i+q)) i (k+q) (gen B s) := by
  cases i with
  | zero =>
    have he : k+(0+q) = k+q := by omega
    rw [first_piece,aug,dite_eq_left rfl,dite_eq_left he,horizontal]
    simp only [sign,pow_zero,zero_mul,one_mul,one_smul,AddMonoidHom.zero_apply,sub_zero]
    rw [ε_gen,ite_eq_right hs,integralImage,Finsupp.sum_single_index]
    · rw [one_mul]; rfl
    · simp
  | succ i =>
    rw [aug,dite_eq_right (Nat.succ_ne_zero i),zero_sub,horizontal,AddMonoidHom.comp_apply,
      h_gen,map_sum]
    simp only [map_zsmul,H_gen hv (j := k+q) (p := i+1+q) (i := i) (by omega) (by omega),
      face_h]
    have swap (a : ℤ) (z : ZChain Y (i+1+q)) :
        a • (((-1 : ℤ)^k * sign i k) • z) = ((-1 : ℤ)^k * sign i k) • a • z :=
      smul_comm _ _ _
    simp only [swap,← Finset.smul_sum]
    have es : sign (i+1) k = -((-1 : ℤ)^k * sign i k) := by
      unfold sign
      rw [Nat.succ_mul,pow_add,pow_succ]
      ring
    rw [es,neg_smul]
    rfl

lemma generator (s : Simplex R i (k+q)) (hs : ¬ inside B s.τ) :
    ∃ w : ZChain Y (i+q+1), SerreJoin.bd Y (i+q) w =
      aug V (i+q) i (k+q) (gen B s) - row (E R B V) (i+q) i (k+q) (gen B s) -
      horizontal (H R B V (i+q)) i (k+q) (gen B s) -
      vertical (H R B V (i+q)) i (k+q) (gen B s) := by
  refine ⟨sign i k • T V (by omega) (by omega) s, ?_⟩
  have e : sign i k * (-1 : ℤ)^(i+1) = -((-1 : ℤ)^(i*k)) := by
    rw [sign,pow_succ]
    calc
      _ = -(((-1 : ℤ)^i * (-1)^i) * (-1)^(i*k)) := by ring
      _ = _ := by rw [square,one_mul]
  rw [map_zsmul,split_bd,smul_add,← mul_smul,e,neg_smul,horizontal_eq hv s hs,vertical_eq hv]
  abel

omit hv
lemma aug_map (R : C(P,Y)) (B : Set P) (V : Co (integers P) k) (p i j : ℕ) :
    ∃ A : J R B i j →+ ZChain Y p, ∀ z, aug V p i j z = A z := by
  by_cases a : i = 0
  · subst i
    by_cases b : k+p = j
    · let f : S P j → ZChain Y p := fun t => Finsupp.single (mapped R (back b t)) (V (front b t))
      refine ⟨(SerreJoin.extend f).comp (ε R B j),fun z => ?_⟩
      rw [aug,dite_eq_left rfl,dite_eq_left b,AddMonoidHom.comp_apply]
      unfold integralImage SerreJoin.extend
      simp only [Finsupp.liftAddHom_apply,Finsupp.sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [zmultiplesHom_apply]
      dsimp only [f]
      rw [Finsupp.smul_single]
      rfl
    exact ⟨0,fun z => by simp [aug,b]⟩
  exact ⟨0,fun z => by simp [aug,a]⟩

lemma row_map (R : C(P,Y)) (B : Set P) (V : Co (integers P) k) (p i j : ℕ) :
    ∃ A : J R B i j →+ ZChain Y p, ∀ z, row (E R B V) p i j z = A z := by
  by_cases a : i = p
  · subst i
    by_cases b : j = k
    · subst j
      exact ⟨(-1 : ℤ)^(p*k) • E R B V p,fun z => by simp [row]⟩
    exact ⟨0,fun z => by simp [row,b]⟩
  exact ⟨0,fun z => by simp [row,a]⟩

theorem comparison : Expected := by
  intro P Y _ _ R B k V hv
  refine ⟨E R B V,fun _ s => E_gen hv s,fun p => ⟨H R B V p,?_⟩⟩
  intro i j e l z
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le l
  have hj : j = k+q := by omega
  subst j
  obtain ⟨A,ha⟩ := aug_map R B V (i+q) i (k+q)
  obtain ⟨D,hd⟩ := row_map R B V (i+q) i (k+q)
  have hg (s : Kept R B i (k+q)) := generator hv s.val s.property
  choose w hw using hg
  refine ⟨∑ s ∈ z.support, z s • w s, ?_⟩
  rw [ha,hd]
  conv_rhs => rw [expansion R B z]
  simp only [map_sum,map_zsmul,hw,ha,hd,smul_sub,Finset.sum_sub_distrib]

end IndexGeometry.TOP08.SerreJoinCap
