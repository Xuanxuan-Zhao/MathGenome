import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MUExterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomEdgeComparison

noncomputable section
namespace IndexGeometry.TOP05.MUExterior
open MilnorGradedModelSpec ThomCobarChangeSpec ThomEdgeComparisonSpec MUAdamsSpec
open MilnorGradedModel MilnorGradedModel.Linear MilnorCoextension
open ThomStableCoactionSpec (pExp variableExp)
open ThomComoduleSpec (special)
open ThomHomologySpec (weight)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {p : ℕ} (hp : p.Prime) (M : Model p)
attribute [local simp] ext_b ext_zero ext_add ext_smul ten_basis

lemma exp_cons (j : ℕ) (l : List ℕ) (c : C p) :
    exponent p (j::l) c = pExp p j + exponent p l c := by
  simp only [exponent,List.map_cons,List.sum_cons]
  rw [show (if j = 0 then (0 : Exp) else pExp p j) = pExp p j by
    by_cases h : j = 0 <;> simp [pExp,h]]
  ac_rfl

lemma cost_add (x y : Exp) : cost p (x+y) = cost p x + cost p y :=
  Finsupp.sum_add_index' (h := fun i a => if special p i then a else 0)
    (by simp) (by intros; split <;> simp)

include hp in
lemma grading (l : List ℕ) (c : C p) :
    (l.map (fun j => deg (t p j))).sum + cd c =
    l.length + 2 * weight (exponent p l c) := by
  induction l with
  | nil => simp [exponent,cd,ThomEdgeComparisonSpec.wt]
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,exp_cons,ThomHomology.add_weight,
      ThomEdgeComparison.dt hp]
    by_cases h : j = 0
    · simp [h,pExp,weight] at *; omega
    have := ThomStableCoaction.power_ge hp h
    simp [pExp,h,variableExp,weight] at *
    omega

include hp in
lemma cost_eq (l : List ℕ) (c : C p) :
    cost p (exponent p l c) + l.count 0 = l.length := by
  induction l with
  | nil =>
    simp [exponent,cost]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i _
    dsimp only
    split
    · exact c.property i ‹_›
    · rfl
  | cons j l ih =>
    rw [exp_cons,cost_add,List.length_cons,List.count_cons]
    by_cases h : j = 0
    · simp [h,pExp,show cost p 0 = 0 by simp [cost]]; omega
    have e : cost p (pExp p j) = 1 := by
      simp [cost,pExp,h,variableExp,ThomStableCoaction.special_power hp h]
    simp [e,h]; omega

include hp in
lemma read_exp (l : List ℕ) (c : C p) {j : ℕ} (hj : j ≠ 0) :
    exponent p l c (p^j-2) = l.count j := by
  induction l with
  | nil => simp [exponent,c.property _ (ThomStableCoaction.special_power hp hj)]
  | cons i l ih =>
    rw [exp_cons,Finsupp.add_apply,ih,List.count_cons]
    by_cases h : i = j
    · simp [h,pExp,hj,variableExp,add_comm]
    by_cases hi : i = 0
    · simp [hi,pExp,Ne.symm hj]
    have ne : p^j-2 ≠ p^i-2 := by
      have := ThomStableCoaction.power_ge hp hi
      have := ThomStableCoaction.power_ge hp hj
      intro eq
      exact h ((pow_right_strictMono₀ hp.one_lt).injective (by omega))
    simp [h,pExp,hi,variableExp,ne]

include hp in
lemma unique_word (l k : List ℕ) (c a : C p) (hs : l.length = k.length)
    (he : exponent p l c = exponent p k a) : l.Perm k ∧ c = a := by
  have perm : l.Perm k := by
    apply List.perm_iff_count.mpr
    intro j
    by_cases h : j = 0
    · subst j
      have u := cost_eq hp l c
      rw [he] at u
      have := cost_eq hp k a
      omega
    rw [← read_exp hp l c h,← read_exp hp k a h,he]
  refine ⟨perm,Subtype.ext ?_⟩
  unfold exponent at he
  rw [(perm.map _).sum_eq] at he
  exact add_right_cancel he

lemma exp_append (l k : List ℕ) (a c : C p) :
    exponent p (l++k) ⟨a.val+c.val,fun i hi => by simp [a.property i hi,c.property i hi]⟩ =
      exponent p l a + exponent p k c := by
  simp only [exponent,List.map_append,List.sum_append]
  ac_rfl

lemma represent (p : ℕ) (x : Exp) :
    ∃ (l : List ℕ) (c : C p), exponent p l c = x ∧ l.length = cost p x := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨[],emptyC p,by simp [emptyC,exponent],by simp [cost]⟩
  | add x y hx hy =>
    obtain ⟨l,a,hl,el⟩ := hx
    obtain ⟨k,c,hk,ek⟩ := hy
    exact ⟨l++k,_,(exp_append l k a c).trans (by rw [hl,hk]),by simp [cost_add,el,ek]⟩
  | single i n =>
    by_cases hi : special p i
    · obtain ⟨j,hj⟩ := hi
      have e : p^(j+1)-2 = i := by omega
      refine ⟨List.replicate n (j+1),emptyC p,?_,?_⟩
      · induction n with
        | zero => simp [exponent,emptyC]
        | succ n ih =>
          rw [List.replicate_succ,exp_cons,ih]
          simp [pExp,e,variableExp,← Finsupp.single_add,add_comm]
      · simp [cost,Finsupp.sum_single_index,show special p i from ⟨j,hj⟩]
    · refine ⟨[],⟨Finsupp.single i n,fun k hk =>
        Finsupp.single_eq_of_ne (by rintro rfl; contradiction)⟩,by simp [exponent],?_⟩
      simp [cost,Finsupp.sum_single_index,hi]

include hp in
lemma realize {s d : ℕ} (a : Cell p s (s-(d:ℤ))) :
    ∃ (l : List ℕ) (c : C p), l.length = s ∧ exponent p l c = a.val ∧
      (l.map (fun j => deg (t p j))).sum + cd c = d := by
  obtain ⟨l,c,e,h⟩ := represent p a.val
  let k := List.replicate (s-l.length) 0 ++ l
  have hk : k.length = s := by
    have := a.property.2
    simp only [k,List.length_append,List.length_replicate]; omega
  have he : exponent p k c = a.val := by simp [k,exponent] at *; assumption
  refine ⟨k,c,hk,he,?_⟩
  rw [grading hp,hk,he]
  have := a.property.1
  unfold column at this
  omega

abbrev V (p : ℕ) := Vec p (Word p (C p))
def front (a : B p) : Module.End (ZMod p) (V p) :=
  lin (fun z => b p (a::z.1,z.2))
@[simp] lemma front_b (a : B p) (l : List (B p)) (c : C p) :
    front a (b p (l,c)) = b p (a::l,c) := ext_b _ _

lemma D_front (j : ℕ) (x : V p) :
    (exterior M).D (front (t p j) x) = -front (t p j) ((exterior M).D x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,neg_add]
  | single z s =>
    obtain ⟨l,c⟩ := z
    rw [show Finsupp.single (l,c) s = s • b p (l,c) by simp [b],map_smul,map_smul,
      map_smul,map_smul,← smul_neg]
    congr 1
    rw [front_b]
    change ext _ _ = -front _ (ext _ _)
    rw [ext_b,ext_b,tailD,delta,M.primitive,ext_add,ext_b,ext_b,map_sub,front_b]
    change _ - (_ + _ - front _ _) = _
    abel

def bar (l : List ℕ) (c : C p) := b p (l.map (t p),c)
lemma closed (l : List ℕ) (c : C p) : (exterior M).D (bar l c) = 0 := by
  induction l with
  | nil =>
    unfold bar
    change ext _ _ = _
    simp [tailD,ThomCobarChangeSpec.trivial]
  | cons j l ih =>
    rw [show bar (j::l) c = front (t p j) (bar l c) from (front_b _ _ _).symm,
      D_front,ih,map_zero,neg_zero]

lemma bar_cycle (l : List ℕ) (c : C p) (d : ℕ)
    (hd : (l.map (fun j => deg (t p j))).sum + cd c = d) :
    bar l c ∈ cycles (exterior M) l.length d := by
  refine ⟨Submodule.subset_span ⟨l.map (t p),b p c,cd c,by simp,?_,?_,
    Submodule.mem_top,?_,(ten_basis _ _).symm⟩,closed M l c⟩
  · simp [E,t]
  · simpa [Function.comp_def] using hd
  · intro i hi
    by_contra h
    exact Finsupp.mem_support_iff.mp hi (by simp [b,show c ≠ i by rintro rfl; contradiction])

include hp in
lemma cell_valid (l : List ℕ) (c : C p) {s d : ℕ}
    (hs : l.length = s) (hd : (l.map (fun j => deg (t p j))).sum + cd c = d) :
    column (exponent p l c) = (s:ℤ)-d ∧ cost p (exponent p l c) ≤ s := by
  have := grading hp l c
  have := cost_eq hp l c
  unfold column
  omega

abbrev Idx (p s d : ℕ) := Cell p s (s-(d:ℤ))

def readWord (p s d : ℕ) (z : Word p (C p)) : Vec p (Idx p s d) :=
  if h : ∃ l : List ℕ, l.map (t p) = z.1 then
    let l := h.choose
    if e : column (exponent p l z.2) = (s:ℤ)-d ∧ cost p (exponent p l z.2) ≤ s then
      (l.map (sgn p)).prod • b p (⟨_,e⟩ : Idx p s d)
    else 0
  else 0

def readMap (p s d : ℕ) := lin (readWord p s d)

lemma t_inj (p : ℕ) : Function.Injective (t p) := by
  intro i j e
  have eq := congrArg (fun a : B p => a.val.2 (slot p i)) e
  by_contra h
  have ne : slot p i ≠ slot p j := by unfold slot; split <;> simp [h]
  simp [t,ne] at eq

lemma read_bar (l : List ℕ) (c : C p) {s d : ℕ} (a : Idx p s d)
    (ha : a.val = exponent p l c) :
    readMap p s d (bar l c) = (l.map (sgn p)).prod • b p a := by
  change ext _ (b p _) = _
  rw [ext_b,readWord,dite_eq_left (show ∃ k, List.map (t p) k = l.map (t p) from ⟨l,rfl⟩)]
  have e : ∃ k, List.map (t p) k = l.map (t p) := ⟨l,rfl⟩
  have u : e.choose = l := List.map_injective_iff.mpr (t_inj p) e.choose_spec
  dsimp only
  rw [u,← ha,dite_eq_left a.property]

lemma sgn_sq (p : ℕ) (l : List ℕ) :
    (l.map (sgn p)).prod * (l.map (sgn p)).prod = 1 := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons,List.prod_cons,mul_mul_mul_comm,ih]; simp [sgn]; split <;> simp

def Vanishes (s d : ℕ) := boundaries (exterior M) s d ≤ LinearMap.ker (readMap p s d)
def Detects (s d : ℕ) := ∀ x ∈ cycles (exterior M) s d,
  readMap p s d x = 0 → x ∈ boundaries (exterior M) s d

def inducedRead (s d : ℕ) (h : Vanishes M s d) :
    H (exterior M) s d →ₗ[ZMod p] Vec p (Idx p s d) :=
  ((boundaries (exterior M) s d).liftQ (readMap p s d) h).comp
    (classes (exterior M) s d).subtype

lemma induced_cls (s d : ℕ) (h : Vanishes M s d) (x : cycles (exterior M) s d) :
    inducedRead M s d h (cls _ _ _ x) = readMap p s d x.val := rfl

include hp in
lemma onto (s d : ℕ) (h : Vanishes M s d) :
    Function.Surjective (inducedRead M s d h) := by
  intro y
  change y ∈ LinearMap.range (inducedRead M s d h)
  induction y using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | single a r =>
    obtain ⟨l,c,hs,he,hd⟩ := realize hp a
    have hc : bar l c ∈ cycles (exterior M) s d := hs ▸ bar_cycle M l c d hd
    refine ⟨(r * (l.map (sgn p)).prod) • cls _ _ _ ⟨_,hc⟩,?_⟩
    rw [map_smul,induced_cls]
    change _ • readMap p s d (bar l c) = _
    rw [read_bar l c a he.symm,smul_smul,mul_assoc,sgn_sq,mul_one]
    simp [b]

lemma injective (s d : ℕ) (h : Vanishes M s d) (k : Detects M s d) :
    Function.Injective (inducedRead M s d h) := by
  rintro ⟨_,x,hx,rfl⟩ ⟨_,y,hy,rfl⟩ e
  change readMap p s d x = readMap p s d y at e
  apply Subtype.ext
  apply (Submodule.Quotient.eq _).mpr
  exact k _ ((cycles (exterior M) s d).sub_mem hx hy) (by rw [map_sub,e,sub_self])

include hp in
lemma basis_of_detection (h : ∀ s d, Vanishes M s d) (k : ∀ s d, Detects M s d) :
    ExteriorBasis M := by
  refine ⟨fun s d => LinearEquiv.ofBijective (inducedRead M s d (h s d))
    ⟨injective M s d _ (k s d),onto hp M s d _⟩,?_⟩
  intro l c d hd
  let a : Idx p l.length d := ⟨_,cell_valid hp l c rfl hd⟩
  exact ⟨bar_cycle M l c d hd,a,rfl,read_bar l c a rfl⟩

section Pairing
variable {J : Type}

def Atomic (p : ℕ) (a : B p) := ∃ j, t p j = a

lemma unit_not_atomic (p : ℕ) : ¬ Atomic p (one p) := by
  rintro ⟨j,h⟩
  have e := congrArg (fun z : B p => z.val.2 (slot p j)) h
  simp [one,t] at e

lemma restrict_ext {I : Type} (q : I → Prop) [DecidablePred q] (f : I → Vec p J)
    (hf : ∀ i, ¬q i → f i = 0) (x : Vec p I) :
    ext f (x.filter q) = ext f x := by
  rw [mask,← ext_comp]
  congr 1
  funext i
  by_cases h : q i <;> simp [h,hf]

lemma dual_eval (g : B p → Vec p J) (hg : ∀ i, ¬Atomic p i → g i = 0)
    (x y : B p) : ext g (M.mul x y) = M.eps x • g y + M.eps y • g x := by
  have e : (M.mul x y).filter (Atomic p) =
      (M.eps x • b p y + M.eps y • b p x).filter (Atomic p) := by
    ext i
    by_cases h : Atomic p i
    · obtain ⟨j,rfl⟩ := h
      simp [show Atomic p (t p j) from ⟨j,rfl⟩,M.dual,mul_comm]
    simp [h]
  rw [← restrict_ext _ g hg,e,restrict_ext _ g hg,ext_add,ext_smul,ext_smul,ext_b,ext_b]

variable (f : B p × B p → Vec p J)
  (hf : ∀ z, ¬(Atomic p z.1 ∧ Atomic p z.2) → f z = 0)
  (hs : ∀ a b, f (a,b) = f (b,a))

include hf in
lemma restrict_pair (x : Tensor p (B p) (B p)) :
    ext f (project₂ E x) = ext f x := by
  apply restrict_ext
  intro z h
  apply hf
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  exact h (by rw [← hi,← hj]; exact ⟨rfl,rfl⟩)

include hf in
lemma pair_product (a b' c d : B p) :
    ext f (ten (M.mul a c) (M.mul b' d)) =
    M.eps a • (M.eps b' • f (c,d) + M.eps d • f (c,b')) +
    M.eps c • (M.eps b' • f (a,d) + M.eps d • f (a,b')) := by
  simp only [ten,← ext_comp,ext_b]
  rw [dual_eval M _ ?_ a c,dual_eval M _ ?_ b' d,dual_eval M _ ?_ b' d]
  all_goals
    intro i hi
    try exact hf _ (fun h => hi h.2)
  simp only [show ∀ j, f (i,j) = 0 from fun j => hf _ (fun h => hi h.1)]
  exact ThomCobarChange.extNil _

lemma eps_t (i : ℕ) : M.eps (t p i) = 0 := by
  rw [M.aug,ite_eq_right (fun h => unit_not_atomic p ⟨i,h⟩)]

include hp in
lemma odd_sign (i j : ℕ) : sign p (deg (t p i)) (deg (t p j)) = -1 := by
  rw [sign,ThomEdgeComparison.dt hp,ThomEdgeComparison.dt hp]
  exact Odd.neg_one_pow (by exact (odd_two_mul_add_one _).mul (odd_two_mul_add_one _))


def crossTest (a z : B p × B p) :=
  sign p (deg a.2) (deg z.1) • ext f (ten (M.mul a.1 z.1) (M.mul a.2 z.2))

include hf in
lemma cross_support (a z : B p × B p) (h : ¬(E a.1 ∧ E a.2)) :
    crossTest M f a z = 0 := by
  have u (x : B p) (hx : ¬ E x) : M.eps x = 0 ∧
      (∀ y, f (x,y) = 0) ∧ (∀ y, f (y,x) = 0) := by
    have na : ¬Atomic p x := by rintro ⟨i,rfl⟩; exact hx rfl
    exact ⟨by rw [M.aug,ite_eq_right (show x ≠ one p by rintro rfl; exact hx rfl)],
      fun y => hf _ (fun e => na e.1),fun y => hf _ (fun e => na e.2)⟩
  rw [crossTest,pair_product M f hf]
  rcases not_and_or.mp h with h|h
  · obtain ⟨e,g,_⟩ := u _ h
    simp [e,g]
  obtain ⟨e,_,g⟩ := u _ h
  simp [e,g]

include hp hf hs in
lemma pair_cancel (j : ℕ) (y : B p) :
    ext f (ext M.comul (M.mul (t p j) y)) = 0 := by
  rw [M.compat,ttimes]
  simp only [← ext_comp,ext_smul]
  change ext (fun a => ext (crossTest M f a) (M.comul y)) (M.comul (t p j)) = _
  rw [← restrict_ext (fun a : B p × B p => E a.1 ∧ E a.2) _ (by
    intro a h
    simp only [show crossTest M f a = fun _ => 0 from funext fun z => cross_support M f hf a z h]
    exact ThomCobarChange.extNil _) (M.comul (t p j))]
  change ext (fun a => ext (crossTest M f a) (M.comul y)) (project₂ E (M.comul (t p j))) = _
  rw [M.primitive,ext_add,ext_b,ext_b]
  have first : ext (crossTest M f (t p j,one p)) (M.comul y) = f (t p j,y) := by
    conv => rhs; rw [← ext_b (fun z => f (t p j,z)) y,← M.left y,← ext_comp]
    congr 1
    funext z
    simp [crossTest,M.unit,bt,← ext_comp,dual_eval M (fun i => f (i,z.2))
      (fun i hi => hf _ (fun e => hi e.1)),eps_t,ThomEdgeComparison.du,sign]
  have second : ext (crossTest M f (one p,t p j)) (M.comul y) = -f (t p j,y) := by
    rw [hs]
    conv => rhs; arg 1; rw [← ext_b (fun z => f (z,t p j)) y,← M.right y,← ext_comp]
    rw [← ThomCobarChange.Resolution.ext_negate]
    congr 1
    funext z
    simp only [crossTest,M.unit,tb,← ext_comp,dual_eval M (fun i => f (z.1,i))
      (fun i hi => hf _ (fun e => hi e.2)),eps_t,zero_smul,zero_add,ext_b,ext_smul]
    by_cases h : Atomic p z.1
    · obtain ⟨i,hi⟩ := h
      rw [← hi,odd_sign hp,neg_one_smul]
    simp [hf (z.1,t p j) (fun e => h e.1)]
  rw [first,second,add_neg_cancel]

lemma split_bar (k : B p) (he : E k) (hk : k ≠ one p) :
    ∃ j y n, project E (M.mul (t p j) y) = (-1 : ZMod p)^n • b p k := by
  obtain ⟨a,ha⟩ : ∃ a, k.val.2 a ≠ 0 := by
    by_contra! h
    exact hk (Subtype.ext (Prod.ext he (Finsupp.ext h)))
  have ha1 : k.val.2 a = 1 := by have := k.property.2.1 a; omega
  obtain ⟨j,hj⟩ : ∃ j, slot p j = a := by
    by_cases e : p = 2
    · have nz : a ≠ 0 := fun eq => ha (eq.symm ▸ k.property.2.2 e)
      exact ⟨a-1,by simp [slot,e]; omega⟩
    exact ⟨a,by simp [slot,e]⟩
  let y : B p := ⟨(0,k.val.2.erase a),rfl,fun i => by
    rw [Finsupp.erase_apply]; split
    · exact Nat.zero_le _
    exact k.property.2.1 _,fun e => by simp [Finsupp.erase_apply,k.property.2.2 e]⟩
  have key : k.val.2 = (t p j).val.2 + y.val.2 := by
    ext i
    by_cases eq : a = i
    · subst i; simp [t,y,hj,ha1]
    simp [t,y,hj,Ne.symm eq]
  refine ⟨j,y,inversions (t p j).val.2 y.val.2,?_⟩
  rw [M.exterior (t p j) y rfl rfl,exteriorMul,dite_eq_left (by rw [← key]; exact k.property.2.1)]
  congr 2
  exact Subtype.ext (Prod.ext (Eq.symm he) key.symm)

include hp hf hs in
lemma pair_delta (k : B p) : ext f (delta M E k) = 0 := by
  have proj (x : Vec p (B p)) :
      ext f (ext M.comul x) = ext f (ext M.comul (project E x)) := by
    refine vector_induction x (by simp [project,Finsupp.filter_zero]) ?_ ?_ ?_
    · intros a b' ha hb
      rw [show project E (a+b') = project E a + project E b' from Finsupp.filter_add ..]
      simp only [ext_add,ha,hb]
    · intros r a ha
      rw [show project E (r • a) = r • project E a from Finsupp.filter_smul ..]
      simp only [ext_smul,ha]
    · intro i _
      rw [ext_b,← restrict_pair f hf,M.quotient.2,restrict_pair f hf]
  rw [delta,restrict_pair f hf]
  by_cases he : E k
  · by_cases hk : k = one p
    · rw [hk,M.unital,ext_b]
      exact hf _ (fun h => unit_not_atomic p h.1)
    obtain ⟨j,y,n,e⟩ := split_bar M k he hk
    have h := pair_cancel hp M f hf hs j y
    rw [proj,e,ext_smul,ext_smul] at h
    have v := congrArg (fun x : Vec p J => (-1 : ZMod p)^n • x) h
    simpa only [ext_b,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul,smul_zero] using v
  rw [← ext_b M.comul k,proj,project_basis,ite_eq_right he,ext_zero,ext_zero]
end Pairing

variable (s d : ℕ)

lemma read_nonatomic (l : List (B p)) (c : C p) (a : B p)
    (ha : a ∈ l) (hna : ¬Atomic p a) : readWord p s d (l,c) = 0 := by
  unfold readWord
  split
  · next h =>
      obtain ⟨k,hk⟩ := h
      change k.map (t p) = l at hk
      rw [← hk] at ha
      exact (hna ((List.mem_map.mp ha).imp (fun _ e => e.2))).elim
  · rfl

def decode (p : ℕ) := Function.invFun (t p)
lemma decode_map (k : List ℕ) : (k.map (t p)).map (decode p) = k := by
  simp [List.map_map,decode,Function.LeftInverse.id (Function.leftInverse_invFun (t_inj p))]

lemma perm_exists (l k : List (B p)) (e : l.Perm k) (h : ∃ a, List.map (t p) a = l) :
    ∃ a, List.map (t p) a = k := by
  refine ⟨k.map (decode p),?_⟩
  rw [List.map_map]
  conv => rhs; rw [← List.map_id k]
  apply List.map_congr_left
  intro i hi
  obtain ⟨a,rfl⟩ := h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (e.mem_iff.mpr hi)
  exact Function.leftInverse_invFun (t_inj p) j |> congrArg (t p)

lemma read_perm (l k : List (B p)) (c : C p) (e : l.Perm k) :
    readWord p s d (l,c) = readWord p s d (k,c) := by
  unfold readWord
  by_cases h : ∃ a, List.map (t p) a = l
  · have h' := perm_exists l k e h
    rw [dite_eq_left h,dite_eq_left h']
    have eq (v : List (B p)) (g : ∃ a, List.map (t p) a = v) :
        g.choose = v.map (decode p) :=
      (decode_map g.choose).symm.trans (congrArg (List.map (decode p)) g.choose_spec)
    have perm : h.choose.Perm h'.choose := by
      rw [eq l h,eq k h']
      exact e.map _
    have ex : exponent p h.choose c = exponent p h'.choose c := by
      unfold exponent
      rw [(perm.map _).sum_eq]
    dsimp only
    simp only [ex,(perm.map (sgn p)).prod_eq]
  · have h' := mt (perm_exists k l e.symm) h
    rw [dite_eq_right h,dite_eq_right h']

def afterPrefix (p s d : ℕ) (k : List (B p)) (z : Word p (C p)) :=
  readWord p s d (k ++ z.1,z.2)

include hp in
lemma read_tail (l : List (B p)) (c : C p) (k : List (B p)) :
    ext (afterPrefix p s d k) (tailD M E (ThomCobarChangeSpec.trivial p) c l) = 0 := by
  induction l generalizing k with
  | nil =>
    simp only [tailD,ThomCobarChangeSpec.trivial,ext_b,afterPrefix]
    exact read_nonatomic s d _ _ (one p) (by simp) (unit_not_atomic p)
  | cons a l ih =>
    rw [tailD,exsub]
    simp only [prepend,← ext_comp,ext_b,afterPrefix]
    have h := ih (k ++ [a])
    unfold afterPrefix at h
    simp only [List.append_assoc,List.singleton_append] at h
    rw [h,sub_zero]
    apply pair_delta hp M
    · intro z hz
      by_cases e : Atomic p z.1
      · exact read_nonatomic s d _ _ z.2 (by simp) (fun u => hz ⟨e,u⟩)
      exact read_nonatomic s d _ _ z.1 (by simp) e
    intro x y
    exact read_perm s d _ _ _ ((List.Perm.swap y x l).append_left k)

include hp in
lemma read_D (x : V p) : readMap p s d ((exterior M).D x) = 0 := by
  refine vector_induction x (by simp) ?_ ?_ ?_
  · intro a c ha hc; rw [map_add,map_add,ha,hc,add_zero]
  · intro r a ha; rw [map_smul,map_smul,ha,smul_zero]
  rintro ⟨l,c⟩ _
  change ext (readWord p s d) (ext _ (b p (l,c))) = 0
  rw [ext_b,exsub,ext_b,read_nonatomic s d _ _ (one p) (by simp) (unit_not_atomic p)]
  have h := read_tail hp M s d l c []
  unfold afterPrefix at h
  simp only [List.nil_append] at h
  rw [h,sub_zero]

include hp in
lemma vanishes : Vanishes M s d := by
  cases s with
  | zero => exact bot_le
  | succ s =>
    rintro _ ⟨x,_,rfl⟩
    exact read_D hp M _ d x

include hp in
lemma signed_surjection :
    ∃ g : H (exterior M) s d →ₗ[ZMod p] Vec p (Idx p s d),
      Function.Surjective g ∧ ∀ x : cycles (exterior M) s d,
        g (cls _ _ _ x) = readMap p s d x.val :=
  ⟨_,onto hp M s d (vanishes hp M s d),induced_cls M s d _⟩

def Normal (a : Idx p s d) (x : V p) : Prop :=
  ∃ (l : List ℕ) (c : C p), l.length = s ∧ l.Pairwise (· ≤ ·) ∧
    exponent p l c = a.val ∧ x = (l.map (sgn p)).prod • bar l c

def reconstruct (p s d : ℕ) := lin (fun a : Idx p s d =>
  if h : ∃ x, Normal s d a x then h.choose else 0)

include hp in
lemma normal_unique (a : Idx p s d) (x y : V p) (h : Normal s d a x)
    (g : Normal s d a y) : x = y := by
  obtain ⟨l,c,hl,sl,el,rfl⟩ := h
  obtain ⟨k,b',hk,sk,ek,rfl⟩ := g
  obtain ⟨perm,rfl⟩ := unique_word hp l k c b' (hl.trans hk.symm) (el.trans ek.symm)
  rw [perm.eq_of_pairwise' sl sk]

def sortedSpan (p s d : ℕ) : Space p (Word p (C p)) :=
  Submodule.span (ZMod p) {x | ∃ (l : List ℕ) (c : C p), l.length = s ∧
    l.Pairwise (· ≤ ·) ∧ (l.map (fun j => deg (t p j))).sum + cd c = d ∧ x = bar l c}

include hp in
lemma recover (x : V p) (hx : x ∈ sortedSpan p s d) :
    reconstruct p s d (readMap p s d x) = x := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,map_add,h,k]
  | smul _ _ _ h => rw [map_smul,map_smul,h]
  | mem x hx =>
    obtain ⟨l,c,hl,sl,hd,rfl⟩ := hx
    let a : Idx p s d := ⟨_,cell_valid hp l c hl hd⟩
    have hn : Normal s d a ((l.map (sgn p)).prod • bar l c) := ⟨l,c,hl,sl,rfl,rfl⟩
    have he : ∃ x, Normal s d a x := ⟨_,hn⟩
    have u : reconstruct p s d (b p a) = (l.map (sgn p)).prod • bar l c := by
      change ext _ (b p a) = _
      rw [ext_b,dite_eq_left he]
      exact normal_unique hp s d a _ _ he.choose_spec hn
    rw [read_bar l c a rfl,map_smul,u,smul_smul,sgn_sq,one_smul]

def Spans : Prop := cycles (exterior M) s d ≤
    sortedSpan p s d ⊔ boundaries (exterior M) s d

include hp in
lemma detects_of_spans (h : Spans M s d) : Detects M s d := by
  intro x hx e
  obtain ⟨a,ha,b',hb,rfl⟩ := Submodule.mem_sup.mp (h hx)
  have z : readMap p s d b' = 0 := vanishes hp M s d hb
  rw [map_add,z,add_zero] at e
  have k := recover hp s d _ ha
  rw [e,map_zero] at k
  rwa [← k,zero_add]

lemma spans_zero : Spans M 0 d := by
  intro x hx
  apply (le_sup_left : sortedSpan p 0 d ≤ sortedSpan p 0 d ⊔ boundaries (exterior M) 0 d)
  have h : x ∈ chains E cd ⊤ 0 d := hx.1
  clear hx
  induction h using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ a b' => exact Submodule.add_mem _ a b'
  | smul _ _ _ a => exact Submodule.smul_mem _ _ a
  | mem x h =>
    obtain ⟨l,v,k,hl,_,hd,_,hv,rfl⟩ := h
    obtain rfl := List.length_eq_zero_iff.mp hl
    rw [tb]
    apply ThomCobarChange.ext_mem
    intro c hc
    exact Submodule.subset_span ⟨[],c,rfl,List.Pairwise.nil,by simpa [hv c hc] using hd,rfl⟩

include hp in
lemma basis_of_spans (h : ∀ n d, Spans M (n+1) d) : ExteriorBasis M := by
  apply basis_of_detection hp M (vanishes hp M)
  intro n k
  apply detects_of_spans hp M
  cases n with
  | zero => exact spans_zero M k
  | succ n => exact h n k

section Units
local notation "u" => one p
local notation "tr" => ThomCobarChangeSpec.trivial p
def stripBasis (z : Word p (C p)) : V p :=
  match z.1 with
  | [] => 0
  | a::l => M.eps a • b p (l,z.2)
def strip : Module.End (ZMod p) (V p) := lin (stripBasis M)
def rest : Module.End (ZMod p) (V p) := front u - (exterior M).D

lemma rest_b (l : List (B p)) (c : C p) :
    rest M (b p (l,c)) = tailD M E tr c l := by
  rw [rest,LinearMap.sub_apply,front_b]
  change _ - ext _ (b p (l,c)) = _
  rw [ext_b,sub_sub_cancel]

lemma strip_front (a : B p) (x : V p) : strip M (front a x) = M.eps a • x := by
  refine vector_induction x (by simp) ?_ ?_ ?_
  · intro y z hy hz; rw [map_add,map_add,hy,hz,smul_add]
  · intro r y hy; rw [map_smul,map_smul,hy,smul_comm]
  rintro ⟨l,c⟩ _
  rw [front_b]
  change ext (stripBasis M) _ = _
  rw [ext_b]; rfl

lemma unit_D (x : V p) : (exterior M).D (front u x) = front u (rest M x) := by
  refine vector_induction x (by simp) ?_ ?_ ?_
  · intro y z hy hz; rw [map_add,map_add,hy,hz,map_add,map_add]
  · intro r y hy; rw [map_smul,map_smul,hy,map_smul,map_smul]
  rintro ⟨l,c⟩ _
  rw [front_b,rest_b]
  change ext _ (b p (u::l,c)) = _
  have e : delta M E u = b p (u,u) := by
    simp [delta,M.unital,project₂,mask,show E u from rfl]
  rw [ext_b,tailD,e,ext_b,sub_sub_cancel]
  rfl

lemma contracting (x : V p) (hx : x ∈ (exterior M).C s d) :
    strip M (rest M x) + rest M (strip M x) = x := by
  change x ∈ chains E cd ⊤ s d at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => simp only [map_add]; rw [add_add_add_comm,h,k]
  | smul _ _ _ h => simp only [map_smul,← smul_add,h]
  | mem x hx =>
    obtain ⟨l,v,k,_,hl,_,_,_,rfl⟩ := hx
    refine vector_induction v (by simp [tb]) ?_ ?_ ?_
    · intro a c ha hc; simp only [tb,ext_add,map_add] at *; rw [add_add_add_comm,ha,hc]
    · intro r a ha; simp only [tb,ext_smul,map_smul] at *; rw [← smul_add,ha]
    intro c _
    rw [ten_basis,rest_b]
    cases l with
    | nil =>
      change ext (stripBasis M) _ + rest M (ext (stripBasis M) _) = _
      simp [tailD,ThomCobarChangeSpec.trivial,stripBasis,M.aug]
    | cons a l =>
      have e := congrArg (ext (fun i => b p (i::l,c)))
        (ThomCobarChange.counit_delta M E (show E u from rfl) a (hl a (by simp)))
      simp only [← ext_comp,ext_smul,ext_b] at e
      rw [tailD,map_sub,← front_b a l c,strip_front,map_smul,rest_b]
      change ext (stripBasis M) _ - strip M (front a _) + _ = _
      rw [← ext_comp,strip_front,sub_add_cancel,front_b]
      simpa only [ext_b,stripBasis] using e

lemma strip_mem (x : V p) (hx : x ∈ (exterior M).C s d) :
    strip M x ∈ (exterior M).C (s-1) d := by
  change x ∈ chains E cd ⊤ s d at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨l,v,k,rfl,hl,rfl,hv,hd,rfl⟩ := hx
    cases l with
    | nil =>
      change ext (stripBasis M) _ ∈ _
      simp only [tb,← ext_comp,ext_b,stripBasis,ThomCobarChange.extNil]
      exact Submodule.zero_mem _
    | cons a l =>
      have h : ten (b p (a::l)) v = front a (ten (b p l) v) := by
        change _ = ext _ _
        simp only [tb,← ext_comp,ext_b]
      rw [h,strip_front,M.aug]
      split
      · next e =>
          subst a
          rw [one_smul,List.map_cons,List.sum_cons,ThomEdgeComparison.du,zero_add]
          exact ThomCobarChange.word_mem E ⊤ cd l (fun i hi => hl i (by simp [hi])) v hv k hd
      rw [zero_smul]
      exact Submodule.zero_mem _

lemma strip_nil (x : V p) (hx : x ∈ (exterior M).C 0 d) : strip M x = 0 := by
  change x ∈ chains E cd ⊤ 0 d at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,h,k,add_zero]
  | smul _ _ _ h => rw [map_smul,h,smul_zero]
  | mem x hx =>
    obtain ⟨l,v,k,hl,_,_,_,_,rfl⟩ := hx
    obtain rfl := List.length_eq_zero_iff.mp hl
    change ext (stripBasis M) _ = _
    simp only [tb,← ext_comp,ext_b,stripBasis,ThomCobarChange.extNil]

lemma unit_boundary (x : V p) (hx : x ∈ cycles (exterior M) (s+1) d) :
    front u (strip M x) ∈ boundaries (exterior M) (s+1) d := by
  have h : rest M (strip M x) = 0 := by
    have e := contracting M (s+1) d x hx.1
    have z := LinearMap.mem_ker.mp hx.2
    have r : rest M x = front u x := by rw [rest,LinearMap.sub_apply,z,sub_zero]
    rw [r,strip_front,M.aug,ite_eq_left rfl,one_smul] at e
    exact add_left_cancel (e.trans (add_zero x).symm)
  have hm : strip M x ∈ (exterior M).C s d := strip_mem M (s+1) d x hx.1
  have e := contracting M s d _ hm
  rw [h,map_zero,zero_add] at e
  refine ⟨front u (strip M (strip M x)),?_,by rw [unit_D,e]⟩
  cases s with
  | zero => rw [strip_nil M d _ hm,map_zero]; exact Submodule.zero_mem _
  | succ s =>
    have g := ThomCobarChange.prepend_mem E ⊤ cd u rfl s d _ (strip_mem M (s+1) d _ hm)
    rw [ThomEdgeComparison.du,zero_add] at g
    exact g

end Units
end IndexGeometry.TOP05.MUExterior

namespace IndexGeometry.TOP05.MUExterior
open MilnorGradedModelSpec ThomCobarChangeSpec ThomEdgeComparisonSpec MUAdamsSpec
open MilnorGradedModel MilnorGradedModel.Linear MilnorCoextension
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {p : ℕ} (hp : p.Prime) (M : Model p)
attribute [local simp] ext_b ext_zero ext_add ext_smul ten_basis
local notation "u" => one p

section ExteriorCoproduct

/- Decompose a nonempty exterior monomial into its least generator and the remaining factors.
The right tensorand of least positive degree in its coproduct is exactly that generator. -/
def Above (j : ℕ) (a : B p) := ∀ i ∈ a.val.2.support, slot p j < i
structure Step (j : ℕ) (a k : B p) : Prop where
  left : E a
  full : E k
  high : Above j a
  eq : k.val.2 = (t p j).val.2 + a.val.2

lemma slot_lt (i j : ℕ) : slot p i < slot p j ↔ i < j := by
  unfold slot; split <;> simp

lemma Step.deg_eq {j : ℕ} {a k : B p} (h : Step j a k) :
    deg k = deg (t p j) + deg a := by
  simp [deg,h.eq,show k.val.1 = 0 from h.full,show a.val.1 = 0 from h.left,
    t,ThomComoduleSpec.degreeSum]

lemma Step.low {j : ℕ} {a k : B p} (h : Step j a k) (i : ℕ) (hi : i < j) :
    Above i k := by
  intro b hb
  have e := (slot_lt (p:=p) i j).mpr hi
  by_cases g : slot p j = b
  · exact g ▸ e
  apply e.trans
  apply h.high
  simpa [h.eq,t,g,Ne.symm g] using hb

lemma step_exists (k : B p) (he : E k) (hk : k ≠ u) :
    ∃ j a, Step j a k := by
  have hn : k.val.2.support.Nonempty := by
    by_contra h
    apply hk
    exact Subtype.ext (Prod.ext he (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)))
  let i := k.val.2.support.min' hn
  have hi : i ∈ k.val.2.support := Finset.min'_mem _ hn
  have hv := Finsupp.mem_support_iff.mp hi
  have hi1 : k.val.2 i = 1 := by have := k.property.2.1 i; omega
  obtain ⟨j,hj⟩ : ∃ j, slot p j = i := by
    by_cases e : p = 2
    · have nz : i ≠ 0 := fun eq => hv (eq.symm ▸ k.property.2.2 e)
      exact ⟨i-1,by simp [slot,e]; omega⟩
    exact ⟨i,by simp [slot,e]⟩
  let a : B p := ⟨(0,k.val.2.erase i),rfl,fun m => by
    rw [Finsupp.erase_apply]; split
    · exact Nat.zero_le _
    exact k.property.2.1 _,fun e => by simp [Finsupp.erase_apply,k.property.2.2 e]⟩
  refine ⟨j,a,rfl,he,?_,?_⟩
  · intro b hb
    simp only [a,Finsupp.support_erase,Finset.mem_erase] at hb
    rw [hj]
    exact lt_of_le_of_ne (Finset.min'_le _ _ hb.2) (Ne.symm hb.1)
  ext m
  by_cases e : i = m
  · subst m; simp [t,a,hj,hi1]
  simp [t,a,hj,Ne.symm e]

lemma step_make (j : ℕ) (a : B p) (ha : E a) (hi : Above j a) : ∃ k, Step j a k := by
  have g : ∀ i, ((t p j).val.2 + a.val.2) i ≤ 1 := by
    intro i
    by_cases e : slot p j = i
    · subst i
      have z : a.val.2 (slot p j) = 0 :=
        Finsupp.notMem_support_iff.mp (fun h => lt_irrefl _ (hi _ h))
      simp [t,z]
    simpa [t,e,Ne.symm e] using a.property.2.1 i
  exact ⟨⟨(0,_),rfl,g,fun e => by simp [(t p j).property.2.2 e,a.property.2.2 e]⟩,ha,rfl,hi,rfl⟩

lemma Step.product {j : ℕ} {a k : B p} (h : Step j a k) :
    project E (M.mul (t p j) a) = b p k := by
  have z : inversions (t p j).val.2 a.val.2 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [t] at hi
    subst i
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i e => not_lt.mpr (h.high _ e).le)
  rw [M.exterior (t p j) a rfl h.left,exteriorMul,dite_eq_left (by rw [← h.eq]; exact k.property.2.1),
    z,pow_zero,one_smul]
  exact congrArg (b p) (Subtype.ext (Prod.ext (Eq.symm h.full) h.eq.symm))

include hp in
lemma dt_strict : StrictMono (fun i => deg (t p i)) := by
  intro i j h
  dsimp only
  rw [ThomEdgeComparison.dt hp,ThomEdgeComparison.dt hp]
  have : p^i < p^j := pow_right_strictMono₀ hp.one_lt h
  have := pow_pos hp.pos i
  omega

include hp in
lemma dt_pos (i : ℕ) : 0 < deg (t p i) := by rw [ThomEdgeComparison.dt hp]; omega

abbrev Pair (p : ℕ) := B p × B p
def crossE (x y : Pair p) :=
  sign p (deg x.2) (deg y.1) • ten (project E (M.mul x.1 y.1)) (project E (M.mul x.2 y.2))

lemma ten_proj (x y : Vec p (B p)) :
    project₂ E (ten x y) = ten (project E x) (project E y) := by
  simp only [project₂,project,ten,mask,← ext_comp,apply_ite (ext _),ext_zero,ext_b]
  congr 1
  funext a
  by_cases ha : E a <;> simp [ha,ThomCobarChange.extNil]

lemma proj_cross (x y : Vec p (Pair p)) :
    project₂ E (ttimes M.mul x y) = bil (crossE M) (project₂ E x) (project₂ E y) := by
  change project₂ E (bil _ x y) = _
  unfold project₂
  refine vector_induction x (by simp [bil_zeroL,Finsupp.filter_zero])
    (by intros; simp_all only [bil_addL,Finsupp.filter_add])
    (by intros; simp_all only [bil_smulL,Finsupp.filter_smul]) ?_
  intro a _
  refine vector_induction y (by simp [bil_zeroR,Finsupp.filter_zero])
    (by intros; simp_all only [bil_addR,Finsupp.filter_add])
    (by intros; simp_all only [bil_smulR,Finsupp.filter_smul]) ?_
  intro z _
  rw [bil_b,Finsupp.filter_smul,mask,mask,mask,ext_b,ext_b]
  rw [← mask]
  change _ • project₂ E (ten _ _) = _
  rw [ten_proj]
  by_cases h : E a.1 ∧ E a.2
  · by_cases g : E z.1 ∧ E z.2
    · simp [h,g,bil_b,crossE]
    rw [ite_eq_left h,ite_eq_right g,bil_zeroR]
    rcases not_and_or.mp g with g|g
    · rw [ThomCobarChange.project_mul_zero M E M.quotient a.1 z.1 (fun e => g e.2)]
      simp [ten]
    rw [ThomCobarChange.project_mul_zero M E M.quotient a.2 z.2 (fun e => g e.2)]
    simp [ten,ThomCobarChange.extNil]
  rw [ite_eq_right h,bil_zeroL]
  rcases not_and_or.mp h with h|h
  · rw [ThomCobarChange.project_mul_zero M E M.quotient a.1 z.1 (fun e => h e.1)]
    simp [ten]
  rw [ThomCobarChange.project_mul_zero M E M.quotient a.2 z.2 (fun e => h e.1)]
  simp [ten,ThomCobarChange.extNil]

def branch (j : ℕ) (z : Pair p) :=
  crossE M (t p j,u) z + crossE M (u,t p j) z

lemma Step.delta_eq {j : ℕ} {a k : B p} (h : Step j a k) :
    delta M E k = ext (branch M j) (delta M E a) := by
  have proj (x : Vec p (B p)) :
      project₂ E (ext M.comul x) = project₂ E (ext M.comul (project E x)) := by
    refine vector_induction x (by simp [project,Finsupp.filter_zero]) ?_ ?_ ?_
    · intros v w hv hw
      unfold project₂ project at *
      rw [Finsupp.filter_add,ext_add,ext_add,Finsupp.filter_add,Finsupp.filter_add,hv,hw]
    · intros r v hv
      unfold project₂ project at *
      rw [Finsupp.filter_smul,ext_smul,ext_smul,Finsupp.filter_smul,Finsupp.filter_smul,hv]
    · intro i _
      rw [ext_b,M.quotient.2]
  have e := proj (M.mul (t p j) a)
  rw [M.compat,proj_cross,M.primitive,h.product M,ext_b,bil_addL] at e
  rw [delta,← e]
  unfold bil branch
  unfold delta
  -- align both projections
  simp only [ext_b]
  simp only [ext,Finsupp.linearCombination_apply,Finsupp.sum,smul_add,Finset.sum_add_distrib]

lemma step_t (j : ℕ) : Step j u (t p j) :=
  ⟨rfl,rfl,by simp [Above,one],by simp [one]⟩

lemma branch_eq {j : ℕ} {a b' k l : B p} (h : Step j a k) (g : Step j b' l) :
    branch M j (a,b') = b p (k,b') + sign p (deg (t p j)) (deg a) • b p (a,l) := by
  simp only [branch,crossE,h.product M,g.product M,M.unit,project_basis,ite_eq_left h.left,
    ite_eq_left g.left,ten_basis,ThomEdgeComparison.du]
  simp [sign]

structure Partition (k : B p) (z : Pair p) : Prop where
  left : E z.1
  right : E z.2
  eq : k.val.2 = z.1.val.2 + z.2.val.2

def pieces (k : B p) (d : ℕ) : Space p (Pair p) :=
  Submodule.span (ZMod p) {x | ∃ z, Partition k z ∧ d < deg z.2 ∧ x = b p z}

lemma Partition.deg_eq {k : B p} {z : Pair p} (h : Partition k z) (e : E k) :
    deg k = deg z.1 + deg z.2 := by
  simp [deg,h.eq,show k.val.1 = 0 from e,show z.1.val.1 = 0 from h.left,
    show z.2.val.1 = 0 from h.right,ThomComoduleSpec.degreeSum]

include hp in
lemma above_deg (j : ℕ) (a : B p) (he : E a) (hi : Above j a) (hn : 0 < deg a) :
    deg (t p j) < deg a := by
  obtain ⟨i,c,g⟩ := step_exists a he (by rintro rfl; simp [ThomEdgeComparison.du] at hn)
  have e : slot p i ∈ a.val.2.support := by simp [g.eq,t]
  exact lt_of_lt_of_le (dt_strict hp ((slot_lt _ _).mp (hi _ e))) (by rw [g.deg_eq]; exact Nat.le_add_right _ _)

include hp in
lemma branch_lower {j : ℕ} {a k : B p} (h : Step j a k) (x : Vec p (Pair p))
    (hx : x ∈ pieces a 0) : ext (branch M j) x ∈ pieces k (deg (t p j)) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h g => rw [ext_add]; exact Submodule.add_mem _ h g
  | smul _ _ _ h => rw [ext_smul]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨⟨r,s⟩,hz,hd,rfl⟩ := hx
    have e : a.val.2 = r.val.2 + s.val.2 := hz.eq
    have hr : Above j r := fun i hi => h.high i (by simp [e, Finsupp.mem_support_iff.mp hi])
    have hs : Above j s := fun i hi => h.high i (by simp [e, Finsupp.mem_support_iff.mp hi])
    obtain ⟨v,hv⟩ := step_make j r hz.left hr
    obtain ⟨w,hw⟩ := step_make j s hz.right hs
    rw [ext_b,branch_eq M hv hw]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨(v,s),⟨hv.full,hz.right,?_⟩,
      above_deg hp j s hz.right hs hd,rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨(r,w),⟨hz.left,hw.full,?_⟩,?_,rfl⟩))
    · simp only [h.eq,e,hv.eq,add_assoc]
    · simp only [h.eq,e,hw.eq]; ac_rfl
    · change deg (t p j) < deg w
      rw [hw.deg_eq]
      exact Nat.lt_add_of_pos_right hd

include hp in
lemma parts (k : B p) (hk : E k) : delta M E k - b p (k,u) ∈ pieces k 0 := by
  induction k using WellFounded.induction (measure (fun a : B p => deg a)).wf with
  | h k ih =>
    by_cases e : k = u
    · subst k; simp [delta,M.unital,project₂,mask,show E u from rfl]
    obtain ⟨j,a,h⟩ := step_exists k hk e
    have lt : deg a < deg k := by rw [h.deg_eq]; exact Nat.lt_add_of_pos_left (dt_pos hp j)
    have lower := branch_lower hp M h _ (ih a lt h.left)
    rw [exsub,ext_b,branch_eq M h (step_t j),← h.delta_eq M] at lower
    have sub : pieces k (deg (t p j)) ≤ pieces k 0 := by
      apply Submodule.span_mono
      rintro _ ⟨z,hz,hg,rfl⟩
      exact ⟨z,hz,(dt_pos hp j).trans hg,rfl⟩
    rw [← sub_sub] at lower
    have m : b p (a,t p j) ∈ pieces k 0 := Submodule.subset_span
      ⟨(a,t p j),⟨h.left,rfl,h.eq.trans (add_comm _ _)⟩,dt_pos hp j,rfl⟩
    exact (Submodule.sub_mem_iff_left _ ((pieces k 0).smul_mem
      (sign p (deg (t p j)) (deg a)) m)).mp (sub lower)

include hp in
lemma leading {j : ℕ} {a k : B p} (h : Step j a k) :
    delta M E k - b p (k,u) - sign p (deg (t p j)) (deg a) • b p (a,t p j)
      ∈ pieces k (deg (t p j)) := by
  have lower := branch_lower hp M h _ (parts hp M a h.left)
  rw [exsub,ext_b,branch_eq M h (step_t j),← h.delta_eq M,← sub_sub] at lower
  exact lower

end ExteriorCoproduct

section FirstBar

/- Filter positive-length chains by the internal degree of the first bar. Low uses a strict
bound. The differential of the tail is the only term that preserves a positive first degree. -/
abbrev Ch (p s d : ℕ) := chains (p:=p) (I:=C p) E cd ⊤ s d
def Low (p n s d : ℕ) : Space p (Word p (C p)) :=
  Submodule.span (ZMod p) {x | ∃ (a : B p) (y : V p) (r : ℕ),
    E a ∧ deg a < n ∧ deg a + r = d ∧ y ∈ Ch p s r ∧ x = front a y}
variable {n s d r : ℕ}

lemma low_mem (a : B p) (x : V p) (ha : E a) (hn : deg a < n)
    (hd : deg a + r = d) (hx : x ∈ Ch p s r) : front a x ∈ Low p n s d :=
  Submodule.subset_span ⟨a,x,r,ha,hn,hd,hx,rfl⟩

lemma front_mem (a : B p) (x : V p) (ha : E a)
    (hd : deg a + r = d) (hx : x ∈ Ch p s r) : front a x ∈ Ch p (s+1) d := by
  subst d; exact ThomCobarChange.prepend_mem E ⊤ cd a ha s r x hx

lemma chain_low : Ch p (s+1) d ≤ Low p (d+1) s d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,v,k,hl,he,hd,hv,hg,rfl⟩
  cases l with
  | nil => simp at hl
  | cons a l =>
    simp only [List.length_cons,Nat.succ.injEq] at hl
    simp only [List.map_cons,List.sum_cons,add_assoc] at hd
    rw [show ten (b p (a::l)) v = front a (ten (b p l) v) by
      change _ = ext _ _
      simp only [tb,← ext_comp,ext_b]]
    apply low_mem _ _ (he a (by simp)) (by omega) hd
    subst s
    exact ThomCobarChange.word_mem E ⊤ cd l (fun i hi => he i (by simp [hi])) v hv k hg

def cut (a : B p) : Module.End (ZMod p) (V p) :=
  lin (fun z => match z.1 with
    | [] => 0
    | i::l => if i = a then b p (l,z.2) else 0)

lemma cut_front (a k : B p) (x : V p) :
    cut a (front k x) = if k = a then x else 0 := by
  refine vector_induction x (by simp) ?_ ?_ ?_
  · intro y z hy hz; rw [map_add,map_add,hy,hz]; split <;> simp
  · intro r y hy; rw [map_smul,map_smul,hy]; split <;> simp
  rintro ⟨l,c⟩ _
  rw [front_b]; change ext _ _ = _
  rw [ext_b]

lemma cut_mem (a : B p) {x : V p} (hx : x ∈ Low p n s d) :
    cut a x ∈ Ch p s (d - deg a) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨b',y,r,_,_,rfl,hy,rfl⟩ := hx
    rw [cut_front]
    split
    · subst b'; simpa using hy
    exact Submodule.zero_mem _

lemma cut_zero (a : B p) {x : V p} (hx : x ∈ Low p n s d)
    (ha : ¬ (E a ∧ deg a < n ∧ deg a ≤ d)) : cut a x = 0 := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h g => rw [map_add,h,g,add_zero]
  | smul _ _ _ h => rw [map_smul,h,smul_zero]
  | mem x hx =>
    obtain ⟨b',y,r,e,g,rfl,_,rfl⟩ := hx
    rw [cut_front,ite_eq_right (by rintro rfl; exact ha ⟨e,g,by omega⟩)]

lemma decomposition {x : V p} (hx : x ∈ Low p n s d) :
    ∃ S : Finset (B p), ∀ T : Finset (B p), S ⊆ T → ∑ a ∈ T, front a (cut a x) = x := by
  induction hx using Submodule.span_induction with
  | zero => exact ⟨∅,by simp⟩
  | add _ _ _ _ h g =>
    obtain ⟨S,h⟩ := h
    obtain ⟨U,g⟩ := g
    refine ⟨S ∪ U,fun T ht => ?_⟩
    simp only [map_add,Finset.sum_add_distrib,h T (Finset.union_subset_iff.mp ht).1,
      g T (Finset.union_subset_iff.mp ht).2]
  | smul r _ _ h =>
    obtain ⟨S,h⟩ := h
    refine ⟨S,fun T ht => ?_⟩
    simp only [map_smul,← Finset.smul_sum,h T ht]
  | mem x hx =>
    obtain ⟨a,y,_,_,_,_,_,rfl⟩ := hx
    refine ⟨{a},fun T ht => ?_⟩
    simp [cut_front,apply_ite (front _),Finset.singleton_subset_iff.mp ht]

lemma low_induct {x : V p} (hx : x ∈ Low p n s d) (W : Space p (Word p (C p)))
    (h : ∀ a, E a → deg a < n → deg a ≤ d → front a (cut a x) ∈ W) : x ∈ W := by
  obtain ⟨S,e⟩ := decomposition hx
  rw [← e S (by exact le_rfl)]
  apply W.sum_mem
  intro a _
  by_cases g : E a ∧ deg a < n ∧ deg a ≤ d
  · exact h _ g.1 g.2.1 g.2.2
  rw [cut_zero _ hx g,map_zero]
  exact W.zero_mem

def splitAt (x : V p) (z : Pair p) := front z.1 (front z.2 x)

lemma differential (a : B p) (x : V p) :
    (exterior M).D (front a x) =
      front u (front a x) - ext (splitAt x) (delta M E a - b p (a,u)) -
        front a ((exterior M).D x) := by
  have er (y : V p) : rest M y = ThomCobarChange.Tdiff M E (ThomCobarChangeSpec.trivial p) y := by
    refine vector_induction y (by simp [ThomCobarChange.Tdiff]) ?_ ?_ ?_
    · intros; simp_all only [map_add,ThomCobarChange.Tdiff,ext_add]
    · intros; simp_all only [map_smul,ThomCobarChange.Tdiff,ext_smul]
    · rintro ⟨l,c⟩ _; simp [rest_b,ThomCobarChange.Tdiff]
  have e : rest M (front a x) = ext (splitAt x) (delta M E a) - front a (rest M x) := by
    rw [er,er]
    exact ThomCobarChange.T_prepend M E (ThomCobarChangeSpec.trivial p) a x
  rw [rest,LinearMap.sub_apply,LinearMap.sub_apply,map_sub] at e
  rw [exsub,ext_b,splitAt]
  calc
    _ = front u (front a x) - (front u (front a x) - (exterior M).D (front a x)) := by abel
    _ = _ := by rw [e]; abel

lemma split_low {k : B p} {m : ℕ} {v : Vec p (Pair p)} (hv : v ∈ pieces k m)
    (he : E k) (hn : deg k ≤ n + m) (hd : deg k + r = d)
    {x : V p} (hx : x ∈ Ch p s r) : ext (splitAt x) v ∈ Low p n (s+1) d := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ g h => rw [ext_add]; exact Submodule.add_mem _ g h
  | smul _ _ _ g => rw [ext_smul]; exact Submodule.smul_mem _ _ g
  | mem v hv =>
    obtain ⟨z,hz,hg,rfl⟩ := hv
    rw [ext_b,splitAt]
    have := hz.deg_eq he
    exact low_mem _ _ hz.left (by omega) (by omega : deg z.1 + (deg z.2 + r) = d)
      (front_mem _ _ hz.right rfl hx)

include hp in
lemma differential_low {k : B p} (he : E k) (hn : deg k ≤ n) (hn' : 0 < n)
    (hd : deg k + r = d) {x : V p} (hx : x ∈ Ch p s r) :
    (exterior M).D (front k x) + front k ((exterior M).D x) ∈ Low p n (s+1) d := by
  rw [differential,sub_add_cancel]
  exact Submodule.sub_mem _ (low_mem _ _ rfl (by rwa [ThomEdgeComparison.du])
    (by simp [ThomEdgeComparison.du] : deg u + d = d) (front_mem _ _ he hd hx))
    (split_low (parts hp M k he) he hn hd hx)

include hp in
lemma cut_cycle {x : V p} (hx : x ∈ Low p (n+1) s d) (hz : (exterior M).D x = 0)
    {a : B p} (ha : deg a = n) (hn : 0 < n) :
    cut a x ∈ cycles (exterior M) s (d-deg a) := by
  refine ⟨cut_mem _ hx,LinearMap.mem_ker.mpr ?_⟩
  have e : cut a ((exterior M).D x) + (exterior M).D (cut a x) = 0 := by
    clear hz
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ g h => simp only [map_add]; rw [add_add_add_comm,g,h,zero_add]
    | smul _ _ _ g => simp only [map_smul,← smul_add,g,smul_zero]
    | mem x hx =>
      obtain ⟨k,y,r,hk,hg,hd,hy,rfl⟩ := hx
      have g := cut_zero a (differential_low hp M hk (Nat.le_of_lt_succ hg) hn hd hy)
        (fun v => by omega)
      rw [map_add,cut_front] at g
      rw [cut_front]
      by_cases e : k = a <;> simpa [e] using g
  simpa [hz] using e

lemma complex_ok : IsComplex (exterior M) :=
  ThomCobarChange.target_complex M E M.quotient rfl cd _
    (ThomCobarChange.trivValid M E rfl cd)

lemma boundaries_cycles : boundaries (exterior M) s d ≤ cycles (exterior M) s d := by
  cases s with
  | zero => exact bot_le
  | succ s =>
    rintro _ ⟨x,hx,rfl⟩
    exact complex_ok M s d x hx

lemma sorted_cycles : sortedSpan p s d ≤ cycles (exterior M) s d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,c,rfl,_,hd,rfl⟩
  exact bar_cycle M l c d hd

abbrev Done (M : Model p) (s d : ℕ) :=
  sortedSpan p s d ⊔ boundaries (exterior M) s d
abbrev Reduce (M : Model p) (n s d : ℕ) := Low p n s d ⊔ Done M (s+1) d

include hp in
lemma reduce_boundary {a : B p} (ha : E a) (hn : 0 < deg a) (hd : deg a + r = d)
    {x : V p} (hx : x ∈ boundaries (exterior M) s r) :
    front a x ∈ Reduce M (deg a) s d := by
  cases s with
  | zero =>
    change x ∈ (⊥ : Space p _) at hx
    rw [show x = 0 from hx,map_zero]; exact Submodule.zero_mem _
  | succ s =>
    obtain ⟨y,hy,rfl⟩ := hx
    have g := differential_low hp M ha le_rfl hn hd hy
    exact Submodule.mem_sup.mpr ⟨_,g,_,show -(exterior M).D (front a y) ∈ Done M (s+1+1) d from
      Submodule.neg_mem _ (Submodule.mem_sup_right (show _ ∈ boundaries (exterior M) (s+1+1) d from
        ⟨_,front_mem a y ha hd hy,rfl⟩)),by abel⟩

lemma sign_cancel (i j : ℕ) (x : V p) :
    sign p i j • sign p i j • x = x := by
  rw [smul_smul,ThomCobarChange.sign_sq,one_smul]

include hp in
lemma reduce_bad {a : B p} (ha : E a) (hn : 0 < deg a)
    {j : ℕ} (hi : Above j a) (l : List ℕ) (c : C p)
    (hd : deg a + ((List.map (fun i => deg (t p i)) (j::l)).sum + cd c) = d) :
    front a (bar (j::l) c) ∈ Reduce M (deg a) (j::l).length d := by
  obtain ⟨k,h⟩ := step_make j a ha hi
  let r := (l.map (fun i => deg (t p i))).sum + cd c
  have hr : deg k + r = d := by
    simp only [List.map_cons,List.sum_cons] at hd
    dsimp [r]; rw [h.deg_eq]; omega
  have hx : bar l c ∈ Ch p l.length r := (bar_cycle M l c r rfl).1
  have hk := front_mem k _ h.full hr hx
  have z : (exterior M).D (front k (bar l c)) ∈ Done M ((j::l).length+1) d :=
    Submodule.mem_sup_right (show _ ∈ boundaries (exterior M) (l.length+1+1) d from ⟨_,hk,rfl⟩)
  rw [differential,closed,map_zero,sub_zero] at z
  have w := split_low (leading hp M h) h.full (by rw [h.deg_eq]; omega :
    deg k ≤ deg a + deg (t p j)) hr hx
  rw [exsub,ext_smul,ext_b,splitAt] at w
  have g := low_mem u _ rfl (by rwa [ThomEdgeComparison.du] : deg u < deg a)
    (by simp [ThomEdgeComparison.du] : deg u + d = d) hk
  have m : sign p (deg (t p j)) (deg a) • front a (front (t p j) (bar l c)) ∈
      Reduce M (deg a) (j::l).length d :=
    Submodule.mem_sup.mpr ⟨_,Submodule.sub_mem _ g w,_,Submodule.neg_mem _ z,by abel⟩
  have v := Submodule.smul_mem _ (sign p (deg (t p j)) (deg a)) m
  rw [sign_cancel,show front (t p j) (bar l c) = bar (j::l) c from front_b _ _ _] at v
  exact v

end FirstBar

section SortedProjection

/- Read a class, reconstruct its sorted representative and remove the first generator if it has
index j. A word containing a smaller index contributes zero. -/
variable {n s d r j : ℕ}

def pick (p j s d : ℕ) : Module.End (ZMod p) (V p) :=
  (cut (t p j)).comp ((reconstruct p s d).comp (readMap p s d))

lemma pick_D (x : V p) (hp : p.Prime) : pick p j s d ((exterior M).D x) = 0 := by
  simp [pick,read_D hp]

lemma cons_bar (i : ℕ) (l : List ℕ) (c : C p) :
    front (t p i) (bar l c) = bar (i::l) c := front_b _ _ _

include hp in
lemma pick_good (l : List ℕ) (c : C p) (hl : l.length = s)
    (hg : l.Pairwise (· ≤ ·)) (hj : ∀ i ∈ l, j ≤ i)
    (hd : deg (t p j) + ((l.map (fun i => deg (t p i))).sum + cd c) = d) :
    pick p j (s+1) d (front (t p j) (bar l c)) = bar l c := by
  have h : front (t p j) (bar l c) ∈ sortedSpan p (s+1) d :=
    Submodule.subset_span ⟨j::l,c,by simp [hl],List.pairwise_cons.mpr ⟨hj,hg⟩,
      by simpa only [List.map_cons,List.sum_cons,add_assoc] using hd,cons_bar _ _ _⟩
  simp only [pick,LinearMap.comp_apply,recover hp _ _ _ h,cut_front,ite_true]

include hp in
lemma pick_small_bar (l : List ℕ) (c : C p) (hl : l.length = s)
    (i : ℕ) (hi : i ∈ l) (hij : i < j) :
    pick p j s d (bar l c) = 0 := by
  by_cases e : column (exponent p l c) = (s:ℤ)-d ∧ cost p (exponent p l c) ≤ s
  · let a : Idx p s d := ⟨_,e⟩
    simp only [pick,LinearMap.comp_apply,read_bar l c a rfl,map_smul]
    suffices h : cut (t p j) (reconstruct p s d (b p a)) = 0 by rw [h,smul_zero]
    change cut _ (ext _ (b p a)) = _
    rw [ext_b]
    split
    · next h =>
      generalize hx : h.choose = x
      have hn := h.choose_spec
      rw [hx] at hn
      obtain ⟨k,b',hk,hg,he,rfl⟩ := hn
      obtain ⟨perm,_⟩ := unique_word hp k l b' c (hk.trans hl.symm) he
      have mem := perm.mem_iff.mpr hi
      cases k with
      | nil => simp at mem
      | cons m k =>
        have le : m ≤ i := by
          rcases List.mem_cons.mp mem with rfl|g
          · exact le_rfl
          exact (List.pairwise_cons.mp hg).1 _ g
        have ne : t p m ≠ t p j := fun eq => (ne_of_lt (le.trans_lt hij)) (t_inj p eq)
        rw [map_smul,← cons_bar,cut_front,ite_eq_right ne,smul_zero]
    · exact map_zero _
  have z : readMap p s d (bar l c) = 0 := by
    change ext _ (b p _) = _
    rw [ext_b,readWord,dite_eq_left (show ∃ k, List.map (t p) k = l.map (t p) from ⟨l,rfl⟩)]
    have v : ∃ k, List.map (t p) k = l.map (t p) := ⟨l,rfl⟩
    have w : v.choose = l := List.map_injective_iff.mpr (t_inj p) v.choose_spec
    dsimp only
    rw [w,dite_eq_right e]
  simp [pick,z]

include hp in
lemma pick_small {a : B p} (ha : deg a < deg (t p j)) {x : V p} (hx : x ∈ Ch p s r) :
    pick p j (s+1) d (front a x) = 0 := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h g => rw [map_add,map_add,h,g,add_zero]
  | smul _ _ _ h => rw [map_smul,map_smul,h,smul_zero]
  | mem x hx =>
    obtain ⟨l,v,k,hl,_,_,_,_,rfl⟩ := hx
    refine vector_induction v (by simp [tb]) ?_ ?_ ?_
    · intro y z hy hz; simp only [tb,ext_add,map_add] at *; rw [hy,hz,add_zero]
    · intro t' y hy; simp only [tb,ext_smul,map_smul] at *; rw [hy,smul_zero]
    intro c _
    rw [ten_basis,front_b]
    by_cases h : ∃ m, List.map (t p) m = a::l
    · obtain ⟨m,hm⟩ := h
      rw [← hm]
      obtain ⟨i,hi,he⟩ := List.mem_map.mp (show a ∈ m.map (t p) by simp [hm])
      have hlen := congrArg List.length hm
      apply pick_small_bar hp m c (by simpa [hl] using hlen) i hi
      exact (dt_strict hp).lt_iff_lt.mp (by simpa [he] using ha)
    have z : readMap p (s+1) d (b p (a::l,c)) = 0 := by
      change ext _ (b p _) = _
      rw [ext_b,readWord,dite_eq_right h]
    simp [pick,z]

include hp in
lemma pick_other {a : B p} (ha : deg a ≤ deg (t p j)) (hne : a ≠ t p j)
    {x : V p} (hx : x ∈ Ch p s r) : pick p j (s+1) d (front a x) = 0 := by
  rcases ha.eq_or_lt with he|hl
  · have g : ¬ Atomic p a := by
      rintro ⟨i,rfl⟩
      exact hne (congrArg (t p) ((dt_strict hp).injective he))
    clear hx
    refine vector_induction x (by simp) ?_ ?_ ?_
    · intro y z hy hz; rw [map_add,map_add,hy,hz,add_zero]
    · intro t' y hy; rw [map_smul,map_smul,hy,smul_zero]
    rintro ⟨l,c⟩ _
    rw [front_b]
    have z : readMap p (s+1) d (b p (a::l,c)) = 0 := by
      change ext _ (b p _) = _
      rw [ext_b,read_nonatomic _ _ _ _ a (by simp) g]
    simp [pick,z]
  exact pick_small hp hl hx

end SortedProjection

section Detection

/- For a composite first bar k with least generator j and remainder a, apply the sorted
projection to the a-component of the differential. The degree bound excludes every competing
split. -/
variable {n s d r j q : ℕ} {a k : B p}

lemma nonunit {a : B p} (h : 0 < deg a) : a ≠ u := by
  rintro rfl
  simp [ThomEdgeComparison.du] at h

include hp in
lemma pick_pieces (h : Step j a k) {b' : B p} (he : E b') (hl : deg b' ≤ deg k)
    (hn : b' ≠ k) {x : V p} (hx : x ∈ Ch p s r)
    {v : Vec p (Pair p)} (hv : v ∈ pieces b' 0) :
    pick p j (s+1) q (cut a (ext (splitAt x) v)) = 0 := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ g f => rw [ext_add,map_add,map_add,g,f,add_zero]
  | smul _ _ _ g => rw [ext_smul,map_smul,map_smul,g,smul_zero]
  | mem v hv =>
    obtain ⟨z,hz,_,rfl⟩ := hv
    rw [ext_b,splitAt,cut_front]
    split
    · next e =>
      apply pick_other hp _ _ hx
      · have := hz.deg_eq he
        rw [e] at this
        rw [h.deg_eq] at hl
        omega
      intro g
      apply hn
      exact Subtype.ext (Prod.ext (he.trans h.full.symm)
        (hz.eq.trans (by rw [e,g,add_comm,← h.eq])))
    exact map_zero _

include hp in
lemma pick_split (h : Step j a k) {b' : B p} (he : E b') (hl : deg b' ≤ deg k)
    {x : V p} (hx : x ∈ Ch p s r) :
    pick p j (s+1) q (cut a (ext (splitAt x) (delta M E b' - b p (b',u)))) =
      sign p (deg (t p j)) (deg a) •
        pick p j (s+1) q (front (t p j) (cut k (front b' x))) := by
  rw [cut_front]
  by_cases g : b' = k
  · subst b'
    rw [ite_eq_left rfl]
    have w := split_low (leading hp M h) h.full (by rw [h.deg_eq]; omega :
      deg k ≤ deg a + deg (t p j)) rfl hx
    have e := cut_zero a w (fun v => lt_irrefl _ v.2.1)
    rw [exsub,ext_smul,ext_b,splitAt,map_sub,map_smul,cut_front,ite_eq_left rfl,sub_eq_zero] at e
    rw [e,map_smul]
  rw [ite_eq_right g,map_zero,map_zero,smul_zero]
  exact pick_pieces hp h he hl g hx (parts hp M b' he)

include hp in
lemma pick_cut (h : Step j a k) (ha : 0 < deg a) {x : V p}
    (hx : x ∈ Low p (deg k + 1) s d) :
    pick p j (s+1) q (cut a ((exterior M).D x)) =
      -(sign p (deg (t p j)) (deg a) •
        pick p j (s+1) q (front (t p j) (cut k x))) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ g f =>
    simp only [map_add,g,f,smul_add,neg_add]
  | smul _ _ _ g =>
    simp only [map_smul,g,smul_neg]; rw [smul_comm]
  | mem x hx =>
    obtain ⟨b',y,r,he,hl,hd,hy,rfl⟩ := hx
    have z : pick p j (s+1) q (cut a (front b' ((exterior M).D y))) = 0 := by
      rw [cut_front]
      split
      · exact pick_D M _ hp
      exact map_zero _
    rw [differential,map_sub,map_sub,map_sub,map_sub,z,sub_zero,
      pick_split hp M h he (Nat.le_of_lt_succ hl) hy,cut_front a u,
      ite_eq_right (Ne.symm (nonunit ha)),map_zero,zero_sub]

include hp in
lemma pivot (h : Step j a k) (ha : 0 < deg a) {x : V p}
    (hx : x ∈ Low p (deg k + 1) s d) (hz : (exterior M).D x = 0) :
    pick p j (s+1) q (front (t p j) (cut k x)) = 0 := by
  have e := pick_cut (q:=q) hp M h ha hx
  rw [hz,map_zero,map_zero,eq_neg_iff_add_eq_zero,zero_add] at e
  rw [← sign_cancel (deg (t p j)) (deg a) (pick p j (s+1) q (front (t p j) (cut k x))),
    e,smul_zero]

end Detection

section Spanning

/- Reduce each top-degree tail by induction on length. Merge smaller initial labels using a
boundary. Detection eliminates the ordered part for composite first bars, leaving only
sorted primitive words. -/
variable {n s d r j : ℕ} {a k : B p}

def correction (a : B p) (j s r : ℕ) : Module.End (ZMod p) (V p) :=
  if a = u then 0 else (pick p j (s+1) (deg (t p j)+r)).comp (front (t p j))

include hp in
lemma sorted_reduction (h : Step j a k) (hd : deg k + r = d)
    {y : V p} (hy : y ∈ sortedSpan p s r) :
    front k y - front k (correction a j s r y) ∈ Reduce M (deg k) s d := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ g f =>
    simp only [map_add,add_sub_add_comm]
    exact Submodule.add_mem _ g f
  | smul _ _ _ g =>
    simp only [map_smul,← smul_sub]
    exact Submodule.smul_mem _ _ g
  | mem y hy =>
    obtain ⟨l,c,rfl,hg,rfl,rfl⟩ := hy
    by_cases good : ∀ i ∈ l, j ≤ i
    · by_cases e : a = u
      · have ek : k = t p j := Subtype.ext (Prod.ext h.full (by rw [h.eq,e]; simp [one]))
        rw [correction,ite_eq_left e,LinearMap.zero_apply,map_zero,sub_zero,ek,cons_bar]
        rw [ek] at hd
        apply Submodule.mem_sup_right
        apply Submodule.mem_sup_left
        exact Submodule.subset_span ⟨j::l,c,rfl,List.pairwise_cons.mpr ⟨good,hg⟩,
          by simpa only [List.map_cons,List.sum_cons,add_assoc] using hd,rfl⟩
      rw [correction,ite_eq_right e,LinearMap.comp_apply,pick_good hp l c rfl hg good rfl,sub_self]
      exact Submodule.zero_mem _
    cases l with
    | nil => simp at good
    | cons i l =>
      have hij : i < j := by
        by_contra! e
        apply good
        intro v hv
        rcases List.mem_cons.mp hv with rfl|g
        · exact e
        exact e.trans ((List.pairwise_cons.mp hg).1 _ g)
      have z : correction a j (i::l).length ((List.map (fun v => deg (t p v)) (i::l)).sum + cd c)
          (bar (i::l) c) = 0 := by
        rw [correction]
        split
        · rfl
        rw [LinearMap.comp_apply,cons_bar]
        exact pick_small_bar hp _ c rfl i (by simp) hij
      rw [z,map_zero,sub_zero]
      have pos : 0 < deg k := by rw [h.deg_eq]; exact Nat.add_pos_left (dt_pos hp _) _
      exact reduce_bad hp M h.full pos (h.low _ hij) l c hd

lemma correction_boundary {y : V p} (hy : y ∈ boundaries (exterior M) s r)
    (hp : p.Prime) : correction a j s r y = 0 := by
  cases s with
  | zero =>
    rw [show y = 0 from hy,map_zero]
  | succ s =>
    obtain ⟨x,hx,rfl⟩ := hy
    rw [correction]
    split
    · rfl
    rw [LinearMap.comp_apply,← neg_neg (front _ _),← D_front,map_neg,pick_D M _ hp,neg_zero]

include hp in
lemma reduce_top (ih : ∀ r, Spans M s r) {x : V p} (hx : x ∈ Low p (deg k + 1) s d)
    (hz : (exterior M).D x = 0) (he : E k) (hn : 0 < deg k) (hd : deg k ≤ d) :
    front k (cut k x) ∈ Reduce M (deg k) s d := by
  obtain ⟨j,a,h⟩ := step_exists k he (nonunit hn)
  have hc : correction a j s (d - deg k) (cut k x) = 0 := by
    rw [correction]
    split
    · rfl
    next e =>
      rw [LinearMap.comp_apply]
      exact pivot (q:=deg (t p j) + (d - deg k)) hp M h (ThomCobarChange.connected hp a e) hx hz
  have cyc := cut_cycle hp M hx hz (a:=k) rfl hn
  obtain ⟨y,hy,z,hz',eq⟩ := Submodule.mem_sup.mp (ih _ cyc)
  rw [← eq,map_add,correction_boundary M hz' hp,add_zero] at hc
  have g := sorted_reduction hp M h (Nat.add_sub_of_le hd) hy
  rw [hc,map_zero,sub_zero] at g
  rw [← eq,map_add]
  exact Submodule.add_mem _ g (reduce_boundary hp M he hn (Nat.add_sub_of_le hd) hz')

include hp in
lemma lower (ih : ∀ r, Spans M s r) {x : V p} (hx : x ∈ Low p (n+1) s d)
    (hz : (exterior M).D x = 0) (hn : 0 < n) :
    x ∈ Reduce M n s d := by
  apply low_induct hx
  intro k he hk hd
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with e|e
  · subst n; exact reduce_top hp M ih hx hz he hn hd
  exact Submodule.mem_sup_left (low_mem k _ he e (Nat.add_sub_of_le hd) (cut_mem k hx))

include hp in
lemma base_low {x : V p} (hx : x ∈ Low p 1 s d) (hz : x ∈ cycles (exterior M) (s+1) d) :
    x ∈ Done M (s+1) d := by
  have e : x = front u (strip M x) := by
    clear hz
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ g f => rw [map_add,map_add,← g,← f]
    | smul _ _ _ g => rw [map_smul,map_smul,← g]
    | mem x hx =>
      obtain ⟨a,y,r,_,hl,_,_,rfl⟩ := hx
      have g : a = u := by
        by_contra ne
        have := ThomCobarChange.connected hp a ne
        omega
      rw [g,strip_front,M.aug,ite_eq_left rfl,one_smul]
  rw [e]
  exact Submodule.mem_sup_right (unit_boundary M s d x hz)

include hp in
lemma spans_low (ih : ∀ r, Spans M s r) (n : ℕ) {x : V p}
    (hx : x ∈ Low p (n+1) s d) (hz : x ∈ cycles (exterior M) (s+1) d) :
    x ∈ Done M (s+1) d := by
  induction n generalizing x with
  | zero => exact base_low hp M hx hz
  | succ n ind =>
    obtain ⟨y,hy,z,hz',e⟩ := Submodule.mem_sup.mp (lower hp M ih hx
      (LinearMap.mem_ker.mp hz.2) (Nat.succ_pos n))
    have g : z ∈ cycles (exterior M) (s+1) d :=
      (sup_le (sorted_cycles M) (boundaries_cycles M)) hz'
    rw [← e] at hz ⊢
    exact Submodule.add_mem _ (ind hy ((Submodule.add_mem_iff_left _ g).mp hz)) hz'

include hp in
lemma spans_all (s d : ℕ) : Spans M s d := by
  induction s generalizing d with
  | zero => exact spans_zero M d
  | succ s ih =>
    intro x hx
    exact spans_low hp M ih d (chain_low hx.1) hx

theorem algebra : MUAdamsSpec.algebra := by
  intro p hp M _
  exact basis_of_spans hp M (fun n d => spans_all hp M (n+1) d)

end Spanning

end IndexGeometry.TOP05.MUExterior
