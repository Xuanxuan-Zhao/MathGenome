import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorCoextension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MilnorGradedModel
noncomputable section
namespace IndexGeometry.TOP05.MilnorCoextension
open MilnorGradedModelSpec MilnorCoextensionSpec MilnorGradedModel MilnorGradedModel.Linear
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {p : ℕ} {I J K : Type} (M : Model p)
attribute [local simp] ext_b ext_zero ext_add ext_smul ten_basis

lemma tb (i : I) (y : Vec p J) : ten (b p i) y = ext (fun j => b p (i,j)) y := by
  simp [ten]
lemma bt (x : Vec p I) (j : J) : ten x (b p j) = ext (fun i => b p (i,j)) x := by
  simp [ten]
lemma mask (q : I → Prop) [DecidablePred q] (x : Vec p I) :
    x.filter q = ext (fun i => if q i then b p i else 0) x := by
  refine vector_induction x (by simp [Finsupp.filter_zero]) (by intros; simp_all [Finsupp.filter_add])
    (by intros; simp_all [Finsupp.filter_smul]) ?_
  intro i _
  rw [ext_b]
  ext j
  by_cases h : i = j
  · subst j; by_cases e : q i <;> simp [e]
  by_cases e : q i <;> simp [b,e,h]
lemma assocMap (x : A p) (f : B p → B p → B p → Vec p I) :
    ext (fun z => ext (fun w => f w.1 w.2 z.2) (M.comul z.1)) (ext M.comul x) =
    ext (fun z => ext (fun w => f z.1 w.1 w.2) (M.comul z.2)) (ext M.comul x) := by
  rw [← ext_comp, ← ext_comp (f := M.comul)]
  congr 1
  funext i
  have h := congrArg (ext (fun z => f z.1 z.2.1 z.2.2)) (M.assoc i)
  simpa only [tb,← ext_comp,ext_b] using h

lemma ei (c : Prop) [Decidable c] (f : I → Vec p J) (x : Vec p I) :
    ext (fun i => if c then f i else 0) x = if c then ext f x else 0 := by
  by_cases h : c
  · simp [h]
  simp only [h,ite_false]; exact (show ext (fun _ : I => (0 : Vec p J)) x = 0 by unfold ext; rw [Finsupp.linearCombination_apply]; simp)

lemma mixed (q : B p → Prop) : Mixed M q := by
  intro x
  simp only [rho,ext_b,mask,tb,← ext_comp,apply_ite (ext _),ext_zero]
  simpa only [← ext_comp,ext_b,ei] using
    assocMap M x (fun a c d => if q d then b p (a,c,d) else 0)

lemma restricted (q : B p → Prop) (hq : quotientLaw M.mul M.comul q)
    (x : A p) (f : B p → B p → B p → Vec p I) :
    ext (fun z => ext (fun w => f w.1 w.2 z.2) (rho M q (b p z.1))) (rho M q x) =
    ext (fun z => ext (fun w => f z.1 w.1 w.2) (project₂ q (M.comul z.2))) (rho M q x) := by
  have aux (a d : B p) :
      (if q d then ext (fun w => f a w.1 w.2) (project₂ q (M.comul d)) else 0) =
      ext (fun w => f a w.1 w.2) (project₂ q (M.comul d)) := by
    split
    · rfl
    next h => rw [hq.2,project_basis,ite_eq_right h,ext_zero,project₂,Finsupp.filter_zero,ext_zero]
  unfold rho
  simp only [mask,← ext_comp,ext_b,apply_ite (ext _),ext_zero,aux]
  simp only [mask,project₂,← ext_comp,apply_ite (ext _),ext_b,ext_zero]
  have sw (a c d : B p) : (if q c ∧ q d then f a c d else 0) = if q d then (if q c then f a c d else 0) else 0 := by by_cases h : q d <;> simp [h]
  conv_rhs => simp only [sw]
  simpa only [← ext_comp,sw,ei] using
    assocMap M x (fun a c d => if q c ∧ q d then f a c d else 0)

lemma filterTen (q : J → Prop) (x : Vec p I) (y : Vec p J) :
    (ten x y).filter (fun z => q z.2) = ten x (y.filter q) := by
  simp only [mask,ten,← ext_comp,apply_ite (ext _),ext_zero,ext_b]

lemma eOne (x : B p) (h : P x) (e : E x) : x = one p :=
  Subtype.ext (Prod.ext e h)

lemma polyFixed (x : B p) (hx : P x) : fixed M E (b p x) := by
  rw [fixed,rho,ext_b,ten_basis,← M.poly_sub x hx]
  have h := congrArg (ext (fun i => b p (i,one p))) (M.right x)
  rw [ext_b,← M.poly_sub x hx] at h
  rw [← h]
  simp only [project₂,mask,← ext_comp,apply_ite (ext _),ext_b,ext_zero,ext_smul,M.aug]
  congr 1
  funext z
  by_cases a : z.2 = one p
  · rw [show z = (z.1,one p) from Prod.ext rfl a]; simp [show E (one p) from rfl]
  by_cases h : P z.1 ∧ P z.2
  · simp [h,a,show ¬ E z.2 from fun e => a (eOne _ h.2 e)]
  simp [h]

abbrev T (p : ℕ) := Tensor p (B p) (B p)
def cross (q : B p → Prop) (i j : B p × B p) :=
  sign p (deg i.2) (deg j.1) • ten (M.mul i.1 j.1) (project q (M.mul i.2 j.2))
lemma prodR (q : B p → Prop) (hq : quotientLaw M.mul M.comul q) (i j : B p) :
    rho M q (M.mul i j) = bil (cross M q) (rho M q (b p i)) (rho M q (b p j)) := by
  rw [rho, M.compat,rho,rho,ext_b,ext_b]
  generalize M.comul i = x
  generalize M.comul j = y
  change (bil (fun a c => sign p (deg a.2) (deg c.1) • ten (M.mul a.1 c.1) (M.mul a.2 c.2)) x y).filter _ = _
  refine vector_induction x (by simp [bil_zeroL,Finsupp.filter_zero])
    (by intros; simp_all only [bil_addL,Finsupp.filter_add])
    (by intros; simp_all only [bil_smulL,Finsupp.filter_smul]) ?_
  intro a _
  refine vector_induction y (by simp [bil_zeroR,Finsupp.filter_zero])
    (by intros; simp_all only [bil_addR,Finsupp.filter_add])
    (by intros; simp_all only [bil_smulR,Finsupp.filter_smul]) ?_
  intro c _
  rw [bil_b,Finsupp.filter_smul,filterTen]
  change sign _ _ _ • ten _ (project q _) = _
  rw [hq.1,project_basis,project_basis]
  simp only [mask,ext_b]
  by_cases ha : q a.2 <;> by_cases hc : q c.2 <;>
    simp only [ha,hc,ite_true,ite_false,bil_b,cross] <;>
    simp [times,project,Finsupp.filter_zero,ten_bil,bil_zeroR,bil_zeroL,b,ext,
      Finsupp.linearCombination_apply]

lemma polAct (a i : B p) (h : P a) :
    M.mul a i = b p (⟨(a.val.1+i.val.1,i.val.2),by simp [a.property.1,i.property.1],i.property.2⟩ : B p) := by
  let d : B p := ⟨(a.val.1+i.val.1,0),by simp [a.property.1,i.property.1],by simp⟩
  have e := M.mul_assoc a (pol i) (oddPart i)
  rw [M.polynomial a (pol i) h rfl d rfl,M.factor (pol i) (oddPart i) i rfl rfl rfl,ext_b,ext_b] at e
  exact e.symm.trans (M.factor d (oddPart i) _ rfl rfl rfl)

lemma polR (a i : B p) (h : P a) :
    rho M E (M.mul a i) =
    ext (fun z => ten (M.mul a z.1) (b p z.2)) (rho M E (b p i)) := by
  rw [prodR M E M.quotient,show rho M E (b p a) = _ from polyFixed M a h,ten_basis,bil,ext_b]
  generalize he : rho M E (b p i) = x
  refine vector_induction x (by simp) (by intros; simp_all only [ext_add])
    (by intros; simp_all only [ext_smul]) ?_
  intro z hz
  have ez : E z.2 := by
    rw [← he,rho,Finsupp.mem_support_iff,Finsupp.filter_apply] at hz
    exact of_not_not fun hn => hz (ite_eq_right hn)
  simp [cross,deg_one,sign,M.unit,project_basis,ez]

lemma degreeJoin (i j : B p) (h : P i) (k : E j) : deg (join i j) = deg i + deg j := by
  unfold P at h
  unfold E at k
  simp [deg,join,h,k,ThomComoduleSpec.degreeSum]
lemma degPol (hp : p.Prime) (i : B p) (h : P i) (hn : i ≠ one p) : 0 < deg i := by
  have e : i.val.1.toMultiset ≠ 0 := fun a => hn (eOne i h (by
    simpa [E] using congrArg Multiset.toFinsupp a))
  obtain ⟨k,hk0⟩ := Multiset.exists_mem_of_ne_zero e
  obtain ⟨m,hm⟩ := Multiset.exists_cons_of_mem hk0
  have hk := congrArg Multiset.toFinsupp hm
  rw [Finsupp.toMultiset_toFinsupp,← Multiset.singleton_add,Multiset.toFinsupp_add,
    Multiset.toFinsupp_singleton] at hk
  have h0 := i.property.1
  rw [hk,Finsupp.add_apply,Finsupp.single_apply] at h0
  have h1 : 1 < p^k := one_lt_pow₀ hp.one_lt (by split at h0 <;> omega)
  simp only [deg,ThomComoduleSpec.degreeSum,hm,Multiset.map_cons,Multiset.sum_cons]
  omega

lemma rightE (x : B p) {z : B p × B p} (h : z ∈ (rho M E (b p x)).support) :
    E z.2 ∧ deg z.1 + deg z.2 = deg x := by
  rw [rho,ext_b,Finsupp.mem_support_iff,Finsupp.filter_apply] at h
  split at h
  next he => exact ⟨he, by simpa only [M.degree] using M.graded x z (Finsupp.mem_support_iff.mpr h)⟩
  contradiction

lemma changeDeg (x : B p) : homogeneous deg (deg x) (change M (b p x)) := by
  apply SupportedOn.extend (q := fun i => deg i = deg x)
  intro z hz
  obtain ⟨he,hd⟩ := rightE M x hz
  split
  next h => exact SupportedOn.basis ((degreeJoin _ _ h he).trans hd)
  simp [SupportedOn]

lemma leftE (i : B p) (h : E i) :
    ext (fun z => M.eps z.1 • b p z.2) (rho M E (b p i)) = b p i := by
  have he := congrArg (project E) (M.left i)
  rw [project_basis,ite_eq_left_iff.mpr (by simp [h])] at he
  simpa only [rho,project,ext_b,mask,← ext_comp,apply_ite (ext _),ext_zero,ext_smul,
    smul_ite,smul_zero] using he

def wt (x : B p) := deg (oddPart x)
def shift (a i : B p) : B p :=
  ⟨(a.val.1+i.val.1,i.val.2),by simp [a.property.1,i.property.1],i.property.2⟩
lemma triangular (hp : p.Prime) (x : B p) :
    SupportedOn (fun j => wt j < wt x) (change M (b p x) - b p x) := by
  let a := pol x
  let i := oddPart x
  have h : rho M E (b p x) =
      ext (fun z => ten (M.mul a z.1) (b p z.2)) (rho M E (b p i)) := by
    simpa only [M.factor a i x rfl rfl rfl] using polR M a i rfl
  have l := congrArg (ext (fun j => b p (join a j))) (leftE M i rfl)
  rw [ext_b] at l
  change _ = b p x at l
  rw [change,h]
  have diff (f g : B p × B p → A p) (v : T p) :
      ext f v - ext g v = ext (fun z => f z - g z) v := by
    refine vector_induction v (by simp) (by intro u v hu hv; rw [ext_add, ext_add, ext_add, ← hu, ← hv]; abel)
      (by intro s u hu; rw [ext_smul,ext_smul,ext_smul,← hu,smul_sub]) ?_
    intro z _; simp
  conv => arg 2; rhs; rw [← l]
  rw [← ext_comp,← ext_comp (f := fun z : B p × B p => M.eps z.1 • b p z.2),diff]
  apply SupportedOn.extend
  intro z hz
  obtain ⟨he,hd⟩ := rightE M i hz
  rw [polAct M a _ rfl,ten_basis,ext_b,ext_smul,ext_b,M.aug]
  by_cases u : z.1 = one p
  · simp [u,P,one,join,SupportedOn]
  rw [ite_eq_right u,zero_smul,sub_zero]
  split
  next h =>
    have pos := degPol hp z.1 h u
    have ee : oddPart (join (shift a z.1) z.2) = z.2 := Subtype.ext (Prod.ext he.symm rfl)
    apply SupportedOn.basis
    change deg (oddPart (join (shift a z.1) z.2)) < deg i
    rw [ee]; omega
  simp [SupportedOn]

lemma exsub (f : I → Vec p J) (x y : Vec p I) : ext f (x-y) = ext f x - ext f y := map_sub _ _ _
lemma changesub (x y : A p) : change M (x-y) = change M x - change M y := by
  simp only [change,rho,exsub,Finsupp.filter_sub]

lemma bij (hp : p.Prime) : Function.Bijective (change M) := by
  have recAux (n : ℕ) (x : A p) (h : SupportedOn (fun i => wt i < n) x) :
      (change M x = 0 → x = 0) ∧ ∃ y, change M y = x := by
    induction n generalizing x with
    | zero =>
      have e : x = 0 := by
        ext i
        exact Finsupp.notMem_support_iff.mp fun hi => Nat.not_lt_zero _ (h i hi)
      subst x
      exact ⟨fun _ => rfl,0,by simp [change,rho,Finsupp.filter_zero]⟩
    | succ n ih =>
      have e : change M x - x = ext (fun i => change M (b p i) - b p i) x := by
        clear h
        refine vector_induction x (by simp [change,rho,Finsupp.filter_zero]) ?_ ?_ ?_
        · intro a c ha hc
          rw [ext_add,← ha,← hc]
          simp only [change,rho,ext_add,Finsupp.filter_add]; abel
        · intro s a ha
          rw [ext_smul,← ha,smul_sub]
          simp only [change,rho,ext_smul,Finsupp.filter_smul]
        intro i _; simp
      have small : SupportedOn (fun i => wt i < n) (change M x - x) := by
        rw [e]
        exact SupportedOn.extend fun i hi j hj =>
          lt_of_lt_of_le (triangular M hp i j hj) (Nat.le_of_lt_succ (h i hi))
      obtain ⟨inj,y,hy⟩ := ih _ small
      constructor
      · intro hx
        simpa [hx] using inj (by rw [changesub,hx]; simp [change,rho,Finsupp.filter_zero])
      exact ⟨x-y,by rw [changesub,hy]; abel⟩
  have allx (x : A p) := recAux (x.support.sup wt + 1) x fun i hi =>
    Nat.lt_succ_of_le (Finset.le_sup hi)
  exact ⟨fun x y h => sub_eq_zero.mp ((allx (x-y)).1 (by rw [changesub,h,sub_self])),
    fun x => (allx x).2⟩

lemma projFixed (x : A p) : fixed M E (project P x) ∧
    project₂ P (ext M.comul (project P x)) = ext M.comul (project P x) := by
  unfold fixed rho project₂ project
  rw [bt]
  refine vector_induction x (by simp [Finsupp.filter_zero]) ?_ ?_ ?_
  · intro a c ha hc; simp only [Finsupp.filter_add,ext_add,ha.1,ha.2,hc.1,hc.2,and_self]
  · intro s a ha; simp only [Finsupp.filter_smul,ext_smul,ha.1,ha.2,and_self]
  intro i _
  change rho M E (project P _) = _ ∧ project₂ P _ = _
  rw [← bt]
  change fixed M E (project P _) ∧ project₂ P (ext M.comul (project P _)) = ext M.comul (project P _)
  rw [project_basis]
  split
  next h => exact ⟨polyFixed M i h,by rw [ext_b,M.poly_sub _ h]⟩
  simp [fixed,rho,bt,project₂,Finsupp.filter_zero]

lemma fixedChange (x : A p) (h : fixed M E x) : change M x = project P x := by
  rw [change,h,bt,← ext_comp,project,mask]
  congr 1
  funext i
  rw [ext_b]
  split
  next e => rw [show join i (one p) = i from Subtype.ext (Prod.ext rfl e.symm)]
  rfl

lemma fixedIff (hp : p.Prime) (x : A p) : fixed M E x ↔ project P x = x := by
  constructor
  · intro h
    apply (bij M hp).1
    rw [fixedChange M _ (projFixed M x).1,fixedChange M _ h]
    ext i; by_cases e : P i <;> simp [project,Finsupp.filter_apply,e]
  intro h; exact h ▸ (projFixed M x).1

lemma unpackChange (x : A p) : unpack (change M x) =
    ext (fun z => if P z.1 then b p z else 0) (rho M E x) := by
  simp only [unpack,change,rho,mask,← ext_comp,apply_ite (ext _),ext_b,ext_zero]
  congr 1
  funext i
  congr 1
  funext z
  by_cases h : P z.1
  · by_cases e : E z.2
    · have a : pol (join z.1 z.2) = z.1 := Subtype.ext (Prod.ext rfl h.symm)
      have c : oddPart (join z.1 z.2) = z.2 := Subtype.ext (Prod.ext e.symm rfl)
      simp [h,e,a,c]
    simp [e]
  simp [h]

lemma colinear (x : A p) :
    ext (fun z => ten (unpack (change M (b p z.1))) (b p z.2)) (rho M E x) =
    ext (fun z => ext (fun w => b p ((z.1,w.1),w.2)) (project₂ E (M.comul z.2)))
      (unpack (change M x)) := by
  simp only [unpackChange,bt,← ext_comp,apply_ite (ext _),ext_b,ext_zero]
  simpa only [ei] using restricted M E M.quotient x
    (fun a c d => if P a then b p ((a,c),d) else 0)

lemma powP (k n : ℕ) : ∃ i : B p, P i ∧ pow M.mul (polyGen p k) n = b p i := by
  induction n with
  | zero => exact ⟨one p,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨i,h,e⟩ := ih
    refine ⟨shift i (polyGen p k),poly_generator ..,?_⟩
    rw [pow,e,times,ext_b,ext_b,polAct M i _ h]; rfl

lemma matrix (g : GeneratorLaws M) (j : ℕ) : unpack (change M (b p (t p j))) =
    ∑ i : Fin (j+1), ten (pow M.mul (polyGen p (j-i.val)) (p^i.val)) (b p (t p i.val)) := by
  have hn : ¬ P (t p j) := by simp [P,t]
  rw [unpackChange,rho,ext_b,g.2.2.2 j,Finsupp.filter_add,Finsupp.filter_sum,ext_add,ext_sum]
  rw [mask,ext_b,ite_eq_left (show E (one p) from rfl),ext_b,ite_eq_right hn,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨a,h,e⟩ := powP M (j-i.val) (p^i.val)
  rw [e,ten_basis,mask,ext_b,ite_eq_left (show E (t p i.val) from rfl),ext_b,ite_eq_left h]

theorem full (hp : p.Prime) (g : GeneratorLaws M) : Full M := by
  refine ⟨mixed M E,fun i => M.factor _ _ i rfl rfl rfl,bij M hp,changeDeg M,matrix M g,
    colinear M,fixedIff M hp,?_⟩
  intro x h
  simpa only [(fixedIff M hp x).mp h] using (projFixed M x).2

local notation "u" => one p
local notation "v" => t p 0

lemma un : E0 (one p) := ⟨rfl,fun _ _ => rfl⟩
lemma vn : E0 (t p 0) := by
  refine ⟨rfl,fun i hi => ?_⟩
  simp [t,Finsupp.single_apply,Ne.symm hi]
lemma ne : t p 0 ≠ one p := by
  intro h
  have e := congrArg (fun i : B p => i.val.2 (slot p 0)) h
  simp [t,one] at e
lemma dv : deg (t p 0) = 1 := by
  by_cases h : p = 2
  · subst p; norm_num [deg,t,slot,ThomComoduleSpec.degreeSum,MilnorSpec.xiDeg]
  simp [deg,t,slot,ThomComoduleSpec.degreeSum,h,MilnorSpec.tauDeg]

lemma either (i : B p) (h : E0 i) : i = u ∨ i = v := by
  by_cases e : i.val.2 (slot p 0) = 0
  · left
    apply eOne _ _ h.1
    unfold P
    ext k
    by_cases a : k = slot p 0
    · subst k; exact e
    exact h.2 k a
  right
  apply Subtype.ext
  refine Prod.ext h.1 ?_
  ext k
  by_cases a : k = slot p 0
  · subst k
    have := i.property.2.1 (slot p 0)
    simp [t]; omega
  simpa [t,Finsupp.single_apply,Ne.symm a] using h.2 k a

def slice (z : B p × B p) : A p := if z.2 = v then b p z.1 else 0
def D (x : A p) := ext slice (rho M E0 x)

lemma splitR (x : A p) :
    rho M E0 x = ten x (b p u) + ten (D M x) (b p v) := by
  have h : ext (fun z => M.eps z.2 • b p z.1) (ext M.comul x) = x := by
    rw [← ext_comp]; simp only [M.right,ext_identity]
  rw [D,bt,bt]
  conv_rhs => lhs; arg 2; rw [← h]
  unfold rho
  generalize ext M.comul x = y
  refine vector_induction y (by simp [Finsupp.filter_zero]) ?_ ?_ ?_
  · intro a c ha hc
    simp only [Finsupp.filter_add,ext_add]
    conv_lhs => rw [ha,hc]
    abel
  · intro s a ha
    simp only [Finsupp.filter_smul,ext_smul]
    conv_lhs => rw [ha,smul_add]
  rintro ⟨a,c⟩ _
  rw [mask,ext_b,ext_b,M.aug]
  by_cases e : E0 c
  · rcases either c e with rfl|rfl <;> simp [un,vn,slice,ne,Ne.symm ne]
  have hn : c ≠ u := fun h => e (h.symm ▸ un)
  simp [e,hn]

lemma primitive (g : GeneratorLaws M) :
    M.comul v = b p (v,u) + b p (u,v) := by
  rw [g.2.2.2]
  simp [polyGen,pow,times,M.unit]

lemma dFixed (g : GeneratorLaws M) (x : A p) : fixed M E0 (D M x) := by
  have h := restricted M E0 M.further x
    (fun a c d => if d = v then b p (a,c) else 0)
  have r (y : A p) (i : B p) (f : B p × B p → T p) :
      ext f (ten y (b p i)) = ext (fun j => f (j,i)) y := by
    rw [bt,← ext_comp]; simp
  rw [splitR M x] at h
  simp only [ext_add,r,ei,Ne.symm ne,ite_true,ite_false,
    primitive M g,M.unital,project₂,mask,ext_b,un,vn,and_self,
    zero_add] at h
  unfold fixed
  rw [bt]
  simpa only [rho,mask,← ext_comp,ext_b,apply_ite (ext _),ext_zero] using add_left_cancel h

lemma rightUnit (i : B p) : M.mul i u = b p i := by
  rw [M.comm,M.unit,M.degree u,deg_one]; simp [sign]

lemma dOfFixed (x : A p) (hx : fixed M E0 x) : D M x = 0 := by
  rw [D,hx,bt,← ext_comp]
  simp only [ext_b,slice,Ne.symm ne,ite_false]
  unfold ext; rw [Finsupp.linearCombination_apply]; simp

lemma liftR (g : GeneratorLaws M) (x : A p) (hx : fixed M E0 x) :
    rho M E0 (liftOdd M x) = ten (liftOdd M x) (b p u) + ten x (b p v) := by
  have h (y : A p) : rho M E0 (liftOdd M y) =
      bil (cross M E0) (rho M E0 y) (rho M E0 (b p v)) := by
    refine vector_induction y ?_ ?_ ?_ ?_
    · simp [liftOdd,rho,Finsupp.filter_zero,bil_zeroL]
    · intro a c ha hc
      simp only [rho,liftOdd,ext_add,Finsupp.filter_add,bil_addL] at *
      rw [ha,hc]
    · intro s a ha
      simp only [rho,liftOdd,ext_smul,Finsupp.filter_smul,bil_smulL] at *
      rw [ha]
    intro i _
    rw [liftOdd,ext_b,prodR M E0 M.further]
  have hv : rho M E0 (b p v) = b p (v,u) + b p (u,v) := by
    rw [rho,ext_b,primitive M g,mask]
    simp [un,vn]
  rw [h,hx,hv]
  clear hx
  refine vector_induction x ?_ ?_ ?_ ?_
  · simp [liftOdd,bt,bil_zeroL]
  · intro a c ha hc
    simp only [bt,ext_add,liftOdd,bil_addL] at *
    rw [ha,hc]; abel
  · intro s a ha
    simp only [bt,ext_smul,liftOdd,bil_smulL] at *
    rw [ha,smul_add]
  intro i _
  simp only [ten_basis,bil_addR,bil_b,cross,deg_one,M.unit,rightUnit,project_basis,
    un,vn,ite_true,liftOdd,ext_b]
  simp [sign]

lemma dLift (g : GeneratorLaws M) (x : A p) (hx : fixed M E0 x) :
    D M (liftOdd M x) = x := by
  rw [D,liftR M g x hx,ext_add,bt,bt,← ext_comp,← ext_comp (f := fun i => b p (i,v))]
  simp only [ext_b,slice,Ne.symm ne,ite_false,ite_true,ext_identity]
  unfold ext; rw [Finsupp.linearCombination_apply]; simp

lemma dAdd (x y : A p) : D M (x+y) = D M x + D M y := by
  simp only [D,rho,ext_add,Finsupp.filter_add]

lemma first (g : GeneratorLaws M) : First M := by
  refine ⟨mixed M E0,?_,dv,?_,liftR M g,?_⟩
  · simp [fixed,rho,M.unital,mask,un]
  · intro n x hx
    apply SupportedOn.extend (q := fun i => deg i = n+1)
    intro i hi k hk
    simpa only [M.degree,hx i hi,dv] using M.mul_deg i v k hk
  intro x
  have hd := dFixed M g x
  refine ⟨(x-liftOdd M (D M x),D M x),⟨?_,hd,(sub_add_cancel _ _).symm⟩,?_⟩
  · change rho M E0 (x-liftOdd M (D M x)) = _
    have sub (a c : A p) : rho M E0 (a-c) = rho M E0 a - rho M E0 c := by
      simp only [rho,exsub,Finsupp.filter_sub]
    rw [sub,splitR M x,liftR M g _ hd,bt,bt,bt,bt,exsub]; abel
  rintro ⟨a,c⟩ ⟨ha,hc,e⟩
  change x = a + liftOdd M c at e
  subst x
  simp only [dAdd,dOfFixed M a ha,dLift M g c hc,zero_add,add_sub_cancel_right]

theorem cofree : MilnorCoextensionSpec.cofree :=
  fun _ hp M g => ⟨full M hp g, first M g⟩
end IndexGeometry.TOP05.MilnorCoextension
