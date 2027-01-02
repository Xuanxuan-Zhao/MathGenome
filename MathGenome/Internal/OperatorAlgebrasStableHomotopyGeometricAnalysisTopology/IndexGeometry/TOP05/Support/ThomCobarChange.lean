import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomCobarChange
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MilnorCoextension

noncomputable section
namespace IndexGeometry.TOP05.ThomCobarChange
open MilnorGradedModelSpec MilnorCoextensionSpec ThomCobarChangeSpec
open MilnorGradedModel MilnorGradedModel.Linear MilnorCoextension
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {p : ℕ} {I J K L : Type} (M : Model p) (q : B p → Prop)
attribute [local simp] ext_b ext_zero ext_add ext_smul ten_basis

lemma natCompare (f : I → Vec p J) (g : K → Vec p L)
    (a : I → Vec p K) (c : J → Vec p L) (h : ∀ i, ext g (a i) = ext c (f i))
    (x : Vec p (Word p I)) :
    compareBars q g (compareBars (allBars p) a x) =
      compareBars q c (compareBars q f x) := by
  refine vector_induction x (by simp) (by intros; simp_all only [map_add])
    (by intros; simp_all only [map_smul]) ?_
  rintro ⟨l,i⟩ _
  unfold compareBars
  change ext _ (ext _ (b p (l,i))) = ext _ (ext _ (b p (l,i)))
  by_cases e : ∀ j ∈ l, q j
  · simp only [ext_b,allBars,implies_true,ite_true,ite_eq_left e,tb,← ext_comp]
    simpa only [← ext_comp] using congrArg (ext (fun j => b p (l,j))) (h i)
  · simp only [ext_b,allBars,implies_true,ite_true,tb,← ext_comp,ite_eq_right e,ext_zero]
    simp [ext,Finsupp.linearCombination_apply]

lemma trivValid (hq : q (one p)) (d : I → ℕ) : Valid M q d (ThomCobarChangeSpec.trivial p) := by
  have hu : deg (one p) = 0 := by
    simp [deg,one,ThomComoduleSpec.degreeSum]
  refine ⟨?_,?_,?_,?_⟩
  · intro i; simp [ThomCobarChangeSpec.trivial,mask,hq]
  · intro i z hz
    have e : z = (one p,i) := by
      by_contra h
      simp [ThomCobarChangeSpec.trivial,b,h] at hz
    simp [e,hu]
  · intro i; simp [ThomCobarChangeSpec.trivial,M.aug]
  · intro i; simp [ThomCobarChangeSpec.trivial,delta,M.unital,project₂,mask,hq]

def column (j : J) (x : Tensor p I J) :=
  ext (fun z => if z.2 = j then b p z.1 else 0) x

lemma col_apply (j : J) (x : Tensor p I J) (i : I) : column j x i = x (i,j) := by
  refine vector_induction x (by simp [column]) ?_ ?_ ?_
  · intro x y hx hy; simp_all [column]
  · intro s x hx; simp_all [column]
  rintro ⟨a,c⟩ _
  by_cases e : c = j
  · simp [column,e,b,Finsupp.single_apply,ext]
  · simp [column,e,b,ext]

lemma columns (x y : Tensor p I J) : x = y ↔ ∀ j, column j x = column j y := by
  constructor
  · rintro rfl j; rfl
  intro h
  ext ⟨i,j⟩
  rw [← col_apply,← col_apply j y,h]

def defect (z : B p × J) :=
  ext (fun w => b p (w.1,w.2,z.2)) (rho M q (b p z.1)) - ten (b p z.1) (ThomCobarChangeSpec.trivial p z.2)
def takeLast (j : J) (x : Vec p (I × K × J)) :=
  ext (fun z => if z.2.2 = j then b p (z.1,z.2.1) else 0) x

lemma defect_column (j : J) (x : Tensor p (B p) J) :
    takeLast j (ext (defect M q) x) =
      rho M q (column j x) - ten (column j x) (b p (one p)) := by
  refine vector_induction x (by simp [column,rho,takeLast,bt,Finsupp.filter_zero]) ?_ ?_ ?_
  · intro a c ha hc
    simp only [takeLast,column,rho,bt,ext_add,Finsupp.filter_add] at *
    rw [ha,hc]; abel
  · intro s a ha
    simp only [takeLast,column,rho,bt,ext_smul,Finsupp.filter_smul] at *
    rw [ha,smul_sub]
  rintro ⟨a,c⟩ _
  simp only [takeLast,ext_b,defect,exsub,ThomCobarChangeSpec.trivial,ten_basis,column,← ext_comp,ei]
  by_cases h : c = j
  · simp [h,ext_identity]
  · simp [h,rho,Finsupp.filter_zero,bt]

lemma trivial_iff (x : Tensor p (B p) J) :
    x ∈ induced M q (ThomCobarChangeSpec.trivial p) ↔ ∀ j, fixed M q (column j x) := by
  change ext (defect M q) x = 0 ↔ _
  constructor
  · intro h j
    apply sub_eq_zero.mp
    rw [← defect_column,h]; simp [takeLast]
  intro h
  ext ⟨i,k,j⟩
  have e : takeLast j (ext (defect M q) x) = 0 := by
    rw [defect_column,sub_eq_zero]; exact h j
  let y := ext (defect M q) x
  suffices ∀ v : Vec p (B p × B p × J), takeLast j v (i,k) = v (i,k,j) by
    rw [← this,e]; simp
  intro v
  refine vector_induction v (by simp [takeLast]) ?_ ?_ ?_
  · intro a c ha hc; simp_all only [takeLast,ext_add,Finsupp.add_apply]
  · intro s a ha; simp_all only [takeLast,ext_smul,Finsupp.smul_apply]
  rintro ⟨a,c,d⟩ _
  by_cases hd : d = j <;> simp [takeLast,ext,b,Finsupp.single_apply,hd]

lemma polynomial (hp : p.Prime) (hg : GeneratorLaws M) (x : Tensor p (B p) J) :
    x ∈ induced M E (ThomCobarChangeSpec.trivial p) ↔ x.filter (fun z => P z.1) = x := by
  have hf := (MilnorCoextension.cofree p hp M hg).1.2.2.2.2.2.2.1
  rw [trivial_iff,columns]
  apply forall_congr'
  intro j
  rw [hf]
  have e : project P (column j x) = column j (x.filter (fun z => P z.1)) := by
    ext i
    simp [project,col_apply,Finsupp.filter_apply]
  rw [e]

lemma extNil (x : Vec p I) : ext (fun _ => (0 : Vec p J)) x = 0 := by
  simp [ext,Finsupp.linearCombination_apply]
lemma extDiff (f g : I → Vec p J) (x : Vec p I) :
    ext (fun i => f i - g i) x = ext f x - ext g x := by
  simp [ext,Finsupp.linearCombination_apply,Finsupp.sum,smul_sub,Finset.sum_sub_distrib]

def Colinear (r : Act p I) (s : Act p J) (f : I → Vec p J) (x : Vec p I) :=
  ext (fun z => if q z.1 then ten (b p z.1) (f z.2) else 0) (ext r x) =
    ext s (ext f x)

lemma proj_colinear (s : Act p J) (x : Tensor p (B p) J) (hx : x ∈ induced M q s) :
    Colinear q (regular M) s (proj M) x := by
  let F := fun z : B p × B p × J => M.eps z.1 • b p z.2
  have h := congrArg (ext F) (LinearMap.mem_ker.mp hx)
  change ext F (ext (fun z : B p × J =>
    ext (fun w => b p (w.1,w.2,z.2)) (rho M q (b p z.1)) - ten (b p z.1) (s z.2)) x) = _ at h
  have left (i : B p) (j : J) :
      ext (fun w => M.eps w.1 • b p (w.2,j)) (rho M q (b p i)) =
        if q i then b p (i,j) else 0 := by
    have a := congrArg (ext (fun k => if q k then b p (k,j) else 0)) (M.left i)
    simpa only [rho,ext_b,mask,← ext_comp,apply_ite (ext _),ext_zero,ext_smul,
      smul_ite,smul_zero] using a
  have right (i : B p) (j : J) :
      ext (fun w => if q w.1 then M.eps w.2 • b p (w.1,j) else 0) (M.comul i) =
        if q i then b p (i,j) else 0 := by
    have a := congrArg (ext (fun k => if q k then b p (k,j) else 0)) (M.right i)
    simpa only [← ext_comp,ext_b,ext_smul,smul_ite,smul_zero] using a
  have ee (a : ZMod p) (v : Vec p (B p × J)) : ext (fun i => a • b p i) v = a • v := by
    refine vector_induction v (by simp) ?_ ?_ (by intros; simp)
    · intros; simp_all only [ext_add,smul_add]
    · intro c y hy; rw [ext_smul,hy,smul_comm]
  simp only [F,← ext_comp,exsub,ext_b,tb,left,ee,ext_zero,extDiff,sub_eq_zero] at h
  unfold Colinear
  simp only [regular,proj,tb,← ext_comp,ext_b,ext_smul,right]
  exact h

def word (l : List (B p)) (x : Vec p I) := ten (b p l) x
def rest (r : Act p I) (l : List (B p)) (x : Vec p I) :=
  ext (fun i => tailD M q r i l) x
def splitFirst (a : B p) (l : List (B p)) (x : Vec p I) :=
  ext (fun w => word (w.1::w.2::l) x) (delta M q a)

lemma comparison_word (f : I → Vec p J) (l : List (B p)) (x : Vec p I) :
    compareBars q f (word l x) =
      if ∀ a ∈ l, q a then word l (ext f x) else 0 := by
  change ext _ (word l x) = _
  simp only [word,tb,← ext_comp,ext_b,ei]

lemma comparison_prepend (f : I → Vec p J) (a : B p) (x : Vec p (Word p I)) :
    compareBars q f (prepend a x) =
      if q a then prepend a (compareBars q f x) else 0 := by
  change ext _ _ = if q a then prepend a (ext _ x) else 0
  by_cases h : q a
  · simp only [prepend,← ext_comp,apply_ite (ext _),ext_zero,ext_b,tb,
      List.forall_mem_cons,h,true_and,ite_true]
  · simp only [prepend,← ext_comp,ext_b,List.forall_mem_cons,h,false_and,ite_false,extNil]

lemma rest_cons (r : Act p I) (a : B p) (l : List (B p)) (x : Vec p I) :
    rest M q r (a::l) x = splitFirst M q a l x - prepend a (rest M q r l x) := by
  simp only [rest,tailD,extDiff,prepend,← ext_comp,splitFirst,word,tb]
  rw [bil_swap (fun i (w : B p × B p) => b p (w.1::w.2::l,i)) x (delta M q a)
    |>.symm]; rfl

lemma cobar_word (r : Act p I) (l : List (B p)) (x : Vec p I) :
    cobar M q r (word l x) = word (one p::l) x - rest M q r l x := by
  change ext _ _ = _
  simp only [word,tb,← ext_comp,ext_b,extDiff,rest]

lemma split_compare (hq : quotientLaw M.mul M.comul q) (a : B p) (l : List (B p))
    (f : I → Vec p J) (x : Vec p I) :
    compareBars q f (splitFirst M (allBars p) a l x) =
      if ∀ u ∈ a::l, q u then splitFirst M q a l (ext f x) else 0 := by
  have eq (w : B p × B p) : (∀ u ∈ w.1::w.2::l, q u) ↔
      (∀ u ∈ l, q u) ∧ (q w.1 ∧ q w.2) := by
    simp only [List.forall_mem_cons]; tauto
  have e : delta M (allBars p) a = M.comul a := by
    simp [delta,project₂,mask,allBars,ext_identity]
  unfold splitFirst
  rw [e]
  have hh {K : Type} (g : K → Vec p (Word p I)) (v : Vec p K) :
      compareBars q f (ext g v) = ext (fun k => compareBars q f (g k)) v :=
    (ext_comp _ _ _).symm
  rw [hh]
  simp only [comparison_word,eq]
  simp only [List.forall_mem_cons]
  by_cases h : ∀ u ∈ l, q u
  · simp only [eq_true h,true_and,and_true]
    have r : ext (fun w => if q w.1 ∧ q w.2 then word (w.1::w.2::l) (ext f x) else 0)
        (M.comul a) = ext (fun w => word (w.1::w.2::l) (ext f x)) (delta M q a) := by
      simp only [delta,project₂,mask,← ext_comp,apply_ite (ext _),ext_b,ext_zero]
    rw [r]
    split
    · rfl
    next ha =>
      rw [delta,hq.2,project_basis,ite_eq_right ha,ext_zero,project₂,Finsupp.filter_zero,ext_zero]
  · simp only [eq_false h,false_and,and_false,ite_false,extNil]

lemma rest_compare (hq : quotientLaw M.mul M.comul q) (r : Act p I) (s : Act p J)
    (f : I → Vec p J) (x : Vec p I) (hx : Colinear q r s f x) (l : List (B p)) :
    compareBars q f (rest M (allBars p) r l x) =
      if ∀ u ∈ l, q u then rest M q s l (ext f x) else 0 := by
  induction l with
  | nil =>
    have h := congrArg (ext (fun z => b p ([z.1],z.2))) hx
    change ext _ _ = _
    simpa only [Colinear,rest,tailD,← ext_comp,apply_ite (ext _),ext_b,ext_zero,tb,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,ite_true] using h
  | cons a l ih =>
    rw [rest_cons,map_sub,split_compare M q hq,comparison_prepend,ih,rest_cons]
    simp only [List.forall_mem_cons]
    split_ifs <;> simp [prepend] <;> tauto

lemma compare_commutes (hq : quotientLaw M.mul M.comul q) (hu : q (one p))
    (r : Act p I) (s : Act p J) (f : I → Vec p J) (d : I → ℕ) (S : Space p I)
    (hf : ∀ x ∈ S, Colinear q r s f x) (n t : ℕ) (x : Vec p (Word p I))
    (hx : x ∈ chains (allBars p) d S n t) :
    compareBars q f (cobar M (allBars p) r x) = cobar M q s (compareBars q f x) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a c _ _ ha hc => simp only [map_add,ha,hc]
  | smul a c _ hc => simp only [map_smul,hc]
  | mem y hy =>
    obtain ⟨l,v,k,_,_,_,hv,_,rfl⟩ := hy
    change compareBars q f (cobar M (allBars p) r (word l v)) = cobar M q s (compareBars q f (word l v))
    rw [cobar_word,map_sub,comparison_word,rest_compare M q hq r s f v (hf v hv),comparison_word]
    simp only [List.forall_mem_cons,hu,true_and]
    split <;> simp [cobar_word]

lemma comparison_graded (f : I → Vec p J) (d : I → ℕ) (e : J → ℕ)
    (S : Space p I) (hf : ∀ i, homogeneous e (d i) (f i)) (n t : ℕ)
    (x : Vec p (Word p I)) (hx : x ∈ chains (allBars p) d S n t) :
    compareBars q f x ∈ chains q e ⊤ n t := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a c _ _ ha hc => rw [map_add]; exact Submodule.add_mem _ ha hc
  | smul a c _ hc => rw [map_smul]; exact Submodule.smul_mem _ a hc
  | mem y hy =>
    obtain ⟨l,v,k,hl,_,ht,_,hv,rfl⟩ := hy
    change compareBars q f (word l v) ∈ _
    rw [comparison_word]
    split
    next h =>
      apply Submodule.subset_span
      refine ⟨l,ext f v,k,hl,h,ht,Submodule.mem_top,?_,rfl⟩
      apply SupportedOn.extend (q := fun j => e j = k)
      intro i hi
      rw [← hv i hi]
      exact hf i
    exact Submodule.zero_mem _

lemma coextensionComparison (hq : quotientLaw M.mul M.comul q) (hu : q (one p))
    (d : J → ℕ) (s : Act p J) (n t : ℕ) (x : Vec p (Word p (B p × J)))
    (hx : x ∈ chains (allBars p) (ThomCobarChangeSpec.plus deg d) (induced M q s) n t) :
    compareBars q (proj M) x ∈ chains q d ⊤ n t ∧
    compareBars q (proj M) (cobar M (allBars p) (regular M) x) =
      cobar M q s (compareBars q (proj M) x) := by
  refine ⟨comparison_graded q _ _ _ _ ?_ n t x hx,
    compare_commutes M q hq hu _ _ _ _ _ (proj_colinear M q s) n t x hx⟩
  rintro ⟨i,j⟩
  by_cases h : i = one p
  · apply SupportedOn.scale
    apply SupportedOn.basis
    simp [ThomCobarChangeSpec.plus,h,deg,one,ThomComoduleSpec.degreeSum]
  · simp [proj,M.aug,h,homogeneous]

section
variable (X : ComplexData p I) (Y : ComplexData p J)
  (F : Vec p (Word p I) →ₗ[ZMod p] Vec p (Word p J))

def ChainMap : Prop :=
  ∀ n t x, x ∈ X.C n t → F x ∈ Y.C n t ∧ F (X.D x) = Y.D (F x)

variable (hf : ChainMap X Y F) (n t : ℕ)
include hf in
lemma cycles_map (x : Vec p (Word p I)) (hx : x ∈ cycles X n t) :
    F x ∈ cycles Y n t := by
  obtain ⟨h,e⟩ := hf n t x hx.1
  exact ⟨h,LinearMap.mem_ker.mpr (by rw [← e,LinearMap.mem_ker.mp hx.2,map_zero])⟩

include hf in
lemma boundaries_map : boundaries X n t ≤ (boundaries Y n t).comap F := by
  cases n with
  | zero => exact bot_le
  | succ m =>
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨F x,(hf m t x hx).1,(hf m t x hx).2.symm⟩

def onClasses : H X n t →ₗ[ZMod p] H Y n t :=
  (((boundaries X n t).mapQ (boundaries Y n t) F (boundaries_map X Y F hf n t)).comp
    (classes X n t).subtype).codRestrict (classes Y n t) (by
      rintro ⟨_,x,hx,rfl⟩
      exact ⟨F x,cycles_map X Y F hf n t x hx,rfl⟩)

lemma onClasses_apply (x : cycles X n t) :
    onClasses X Y F hf n t (cls X n t x) =
      cls Y n t ⟨F x.val,cycles_map X Y F hf n t _ x.property⟩ := rfl

include hf in
lemma quasi_of_lifting (hx : IsComplex X) (hy : IsComplex Y)
    (detect : ∀ n t x, x ∈ cycles X n t → F x ∈ boundaries Y n t → x ∈ boundaries X n t)
    (lift : ∀ n t y, y ∈ cycles Y n t → ∃ x ∈ cycles X n t, F x - y ∈ boundaries Y n t) :
    Quasi X Y F := by
  refine ⟨hx,hy,hf,?_⟩
  intro m k
  have hb : Function.Bijective (onClasses X Y F hf m k) := by
    constructor
    · rintro ⟨_,x,hx',rfl⟩ ⟨_,y,hy',rfl⟩ e
      have he : (boundaries Y m k).mkQ (F x) = (boundaries Y m k).mkQ (F y) :=
        congrArg Subtype.val e
      apply Subtype.ext
      apply (Submodule.Quotient.eq _).mpr
      apply detect m k _ ((cycles X m k).sub_mem hx' hy')
      rw [map_sub]
      exact (Submodule.Quotient.eq _).mp he
    · rintro ⟨_,y,h,rfl⟩
      obtain ⟨x,hx',e⟩ := lift m k y h
      refine ⟨cls X m k ⟨x,hx'⟩,Subtype.ext ?_⟩
      exact (Submodule.Quotient.eq _).mpr e
  exact ⟨LinearEquiv.ofBijective _ hb, fun x =>
    ⟨cycles_map X Y F hf m k _ x.property,rfl⟩⟩
end

lemma changeMap (hq : quotientLaw M.mul M.comul q) (hu : q (one p))
    (d : J → ℕ) (s : Act p J) :
    ChainMap (complex M (allBars p) (ThomCobarChangeSpec.plus deg d) (induced M q s) (regular M))
      (complex M q d ⊤ s) (compareBars q (proj M)) :=
  coextensionComparison M q hq hu d s

def Coassoc (r : Act p I) : Prop :=
  ∀ i, ext (fun z => ext (fun w => b p (w.1,w.2,z.2)) (delta M q z.1)) (r i) =
    ext (fun z => ten (b p z.1) (r z.2)) (r i)

lemma delta_assoc (hq : quotientLaw M.mul M.comul q) : Coassoc M q (delta M q) := by
  have van (a : B p) (h : ¬ q a) : delta M q a = 0 := by
    rw [delta,hq.2,project_basis,ite_eq_right h,ext_zero,project₂,Finsupp.filter_zero]
  intro i
  have left (z : B p × B p) :
      (if q z.1 ∧ q z.2 then ext (fun w => b p (w.1,w.2,z.2)) (delta M q z.1) else 0) =
      ext (fun w => if q w.1 ∧ q w.2 ∧ q z.2 then b p (w.1,w.2,z.2) else 0) (M.comul z.1) := by
    by_cases h : q z.2
    · simp only [h,and_true]
      have e : ext (fun w => if q w.1 ∧ q w.2 then b p (w.1,w.2,z.2) else 0) (M.comul z.1) =
          ext (fun w => b p (w.1,w.2,z.2)) (delta M q z.1) := by
        simp only [delta,project₂,mask,← ext_comp,apply_ite (ext _),ext_zero,ext_b]
      rw [e]; split
      · rfl
      next hn => rw [van _ hn,ext_zero]
    simp only [h,and_false,ite_false,extNil]
  have right (z : B p × B p) :
      (if q z.1 ∧ q z.2 then ten (b p z.1) (delta M q z.2) else 0) =
      ext (fun w => if q z.1 ∧ q w.1 ∧ q w.2 then b p (z.1,w.1,w.2) else 0) (M.comul z.2) := by
    by_cases h : q z.1
    · simp only [h,true_and,tb]
      have e : ext (fun w => if q w.1 ∧ q w.2 then b p (z.1,w.1,w.2) else 0) (M.comul z.2) =
          ext (fun w => b p (z.1,w)) (delta M q z.2) := by
        simp only [delta,project₂,mask,← ext_comp,apply_ite (ext _),ext_zero,ext_b]
      rw [e]; split
      · rfl
      next hn => rw [van _ hn,ext_zero]
    simp only [h,false_and,ite_false,extNil]
  have eq : delta M q i = ext (fun z => if q z.1 ∧ q z.2 then b p z else 0) (M.comul i) :=
    mask _ _
  rw [eq]
  simp only [← ext_comp,apply_ite (ext _),ext_b,ext_zero,left,right]
  simpa only [ext_b] using assocMap M (b p i)
    (fun a c d => if q a ∧ q c ∧ q d then b p (a,c,d) else 0)

def Tdiff (r : Act p I) (x : Vec p (Word p I)) :=
  ext (fun z => tailD M q r z.2 z.1) x

lemma T_prepend (r : Act p I) (a : B p) (x : Vec p (Word p I)) :
    Tdiff M q r (prepend a x) =
      ext (fun z => prepend z.1 (prepend z.2 x)) (delta M q a) - prepend a (Tdiff M q r x) := by
  simp only [Tdiff,prepend,← ext_comp,ext_b,tailD,extDiff]
  rw [← bil_swap (fun (i : Word p I) (w : B p × B p) => b p (w.1::w.2::i.1,i.2)) x (delta M q a)]
  rfl

lemma T_tail (hq : quotientLaw M.mul M.comul q) (r : Act p I) (hr : Coassoc M q r)
    (i : I) (l : List (B p)) : Tdiff M q r (tailD M q r i l) = 0 := by
  induction l with
  | nil =>
    have h := congrArg (ext (fun z => b p ([z.1,z.2.1],z.2.2))) (hr i)
    simp only [Tdiff,tailD,← ext_comp,ext_b,extDiff,sub_eq_zero,prepend]
    simpa only [tb,← ext_comp,ext_b] using h
  | cons a l ih =>
    have h := congrArg (ext (fun z => b p (z.1::z.2.1::z.2.2::l,i))) (delta_assoc M q hq a)
    simp only [tb,← ext_comp,ext_b] at h
    have sub (x y : Vec p (Word p I)) :
        Tdiff M q r (x-y) = Tdiff M q r x - Tdiff M q r y := exsub _ _ _
    rw [tailD,sub,T_prepend,ih]
    simp only [Tdiff,tailD,prepend,← ext_comp,ext_b,ext_zero,exsub,extDiff,h]
    abel

lemma cobar_square (hq : quotientLaw M.mul M.comul q) (hu : q (one p))
    (r : Act p I) (hr : Coassoc M q r) (x : Vec p (Word p I)) :
    cobar M q r (cobar M q r x) = 0 := by
  have e (y : Vec p (Word p I)) : cobar M q r y = prepend (one p) y - Tdiff M q r y :=
    extDiff _ _ _
  have sq : Tdiff M q r (Tdiff M q r x) = 0 := by
    change ext _ (ext _ x) = _
    rw [← ext_comp]
    exact (show ext (fun z : Word p I => Tdiff M q r (tailD M q r z.2 z.1)) x = 0 by
      simp only [T_tail M q hq r hr,extNil])
  have u : delta M q (one p) = b p (one p,one p) := by
    simp [delta,M.unital,project₂,mask,hu]
  have sub (y z : Vec p (Word p I)) :
      Tdiff M q r (y-z) = Tdiff M q r y - Tdiff M q r z := exsub _ _ _
  rw [e,e,sub,T_prepend,u,ext_b,sq,sub_zero]
  simp only [prepend,exsub,sub_self]

lemma slice_apply (i : I) (x : Tensor p I J) (j : J) : ThomCobarChangeSpec.slice i x j = x (i,j) := by
  refine vector_induction x (by simp [ThomCobarChangeSpec.slice]) ?_ ?_ ?_
  · intro a c ha hc; simp_all [ThomCobarChangeSpec.slice]
  · intro s a ha; simp_all [ThomCobarChangeSpec.slice]
  rintro ⟨a,c⟩ _
  by_cases h : a = i <;> simp [ThomCobarChangeSpec.slice,ext,b,h,Finsupp.single_apply]

lemma slice_sum [DecidableEq I] (x : Tensor p I J) :
    x = ∑ i ∈ x.support.image Prod.fst, ten (b p i) (ThomCobarChangeSpec.slice i x) := by
  ext ⟨i,j⟩
  have ev (a : I) (v : Vec p J) : ten (b p a) v (i,j) = if a = i then v j else 0 := by
    rw [tb]
    refine vector_induction v (by simp) ?_ ?_ ?_
    · intro u w hu hw; rw [ext_add,Finsupp.add_apply,hu,hw]; split <;> simp
    · intro s u hu; rw [ext_smul,Finsupp.smul_apply,hu]; split <;> simp
    intro k _; by_cases h : a = i <;> simp [h,b,Finsupp.single_apply,ext]
  rw [Finsupp.finsetSum_apply]
  simp only [ev,slice_apply,Finset.sum_ite_eq']
  split
  · rfl
  next h => exact Finsupp.notMem_support_iff.mp fun e => h (Finset.mem_image_of_mem Prod.fst e)

lemma ext_mem (S : Space p J) (f : I → Vec p J) (x : Vec p I)
    (h : ∀ i ∈ x.support, f i ∈ S) : ext f x ∈ S := by
  refine vector_induction x (by simp) ?_ ?_ ?_
  · intro a c ha hc; rw [ext_add]; exact S.add_mem ha hc
  · intro s a ha; rw [ext_smul]; exact S.smul_mem _ ha
  · intro i hi; rw [ext_b]; exact h i hi

lemma word_mem (S : Space p I) (d : I → ℕ) (l : List (B p)) (hl : ∀ a ∈ l, q a)
    (x : Vec p I) (hx : x ∈ S) (k : ℕ) (hk : homogeneous d k x) :
    word l x ∈ chains q d S l.length ((l.map deg).sum + k) :=
  Submodule.subset_span ⟨l,x,k,rfl,hl,rfl,hx,hk,rfl⟩

lemma prepend_mem (S : Space p I) (d : I → ℕ) (a : B p) (ha : q a)
    (n t : ℕ) (x : Vec p (Word p I)) (hx : x ∈ chains q d S n t) :
    prepend a x ∈ chains q d S (n+1) (deg a + t) := by
  unfold prepend
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [ext_add]; exact Submodule.add_mem _ h k
  | smul s _ _ h => rw [ext_smul]; exact Submodule.smul_mem _ s h
  | mem y hy =>
    obtain ⟨l,v,k,rfl,hl,rfl,hv,hk,rfl⟩ := hy
    simpa only [word,tb,← ext_comp,ext_b,List.length_cons,List.map_cons,List.sum_cons,Nat.add_assoc]
      using word_mem q S d (a::l) (List.forall_mem_cons.mpr ⟨ha,hl⟩) v hv k hk

def Stable (S : Space p I) (r : Act p I) : Prop :=
  ∀ x ∈ S, ∀ a, ThomCobarChangeSpec.slice a (ext r x) ∈ S

lemma rest_nil_mem (d : I → ℕ) (S : Space p I) (r : Act p I)
    (hv : Valid M q d r) (hs : Stable S r) (x : Vec p I) (hx : x ∈ S)
    (k : ℕ) (hk : homogeneous d k x) :
    rest M q r [] x ∈ chains q d S 1 k := by
  have supp : SupportedOn (fun z => q z.1 ∧ deg z.1 + d z.2 = k) (ext r x) := by
    apply SupportedOn.extend
    intro i hi z hz
    refine ⟨?_,(hv.2.1 i z hz).trans (hk i hi)⟩
    rw [← hv.1 i,Finsupp.mem_support_iff,Finsupp.filter_apply] at hz
    split at hz
    · assumption
    contradiction
  have e : rest M q r [] x = ext (fun z => b p ([z.1],z.2)) (ext r x) := by
    simp only [rest,tailD,← ext_comp]
  rw [e,slice_sum (ext r x)]
  unfold ext
  rw [map_sum]
  apply Submodule.sum_mem
  intro a ha
  obtain ⟨⟨u,i⟩,hi,rfl⟩ := Finset.mem_image.mp ha
  have he := supp (u,i) hi
  have hd : homogeneous d (d i) (ThomCobarChangeSpec.slice u (ext r x)) := by
    intro j hj
    rw [Finsupp.mem_support_iff,slice_apply,← Finsupp.mem_support_iff] at hj
    exact Nat.add_left_cancel ((supp (u,j) hj).2.trans he.2.symm)
  change ext _ _ ∈ _
  rw [← he.2]
  simpa only [tb,← ext_comp,ext_b,word,List.length_singleton,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero] using!
    word_mem q S d [u] (by simpa only [List.forall_mem_singleton] using he.1)
      _ (hs x hx u) _ hd

lemma rest_mem (d : I → ℕ) (S : Space p I) (r : Act p I)
    (hv : Valid M q d r) (hs : Stable S r) (x : Vec p I) (hx : x ∈ S)
    (k : ℕ) (hk : homogeneous d k x) (l : List (B p)) (hl : ∀ a ∈ l, q a) :
    rest M q r l x ∈ chains q d S (l.length+1) ((l.map deg).sum + k) := by
  induction l with
  | nil => simpa using rest_nil_mem M q d S r hv hs x hx k hk
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp hl
    rw [rest_cons]
    apply Submodule.sub_mem
    · apply ext_mem
      intro z hz
      simp only [delta,project₂,Finsupp.mem_support_iff,Finsupp.filter_apply] at hz
      split at hz
      next h =>
        have he := M.graded a z (Finsupp.mem_support_iff.mpr hz)
        simp only [M.degree] at he
        have hq : ∀ b ∈ z.1::z.2::l, q b :=
          List.forall_mem_cons.mpr ⟨h.1,List.forall_mem_cons.mpr ⟨h.2,hl⟩⟩
        simpa only [List.length_cons,List.map_cons,List.sum_cons,← Nat.add_assoc,he] using
          word_mem q S d _ hq x hx k hk
      contradiction
    · simpa only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_assoc] using
        prepend_mem q S d a ha _ _ _ (ih hl)

lemma isComplex_of_valid (hq : quotientLaw M.mul M.comul q) (hu : q (one p))
    (d : I → ℕ) (S : Space p I) (r : Act p I)
    (hv : Valid M q d r) (hs : Stable S r) :
    IsComplex (complex M q d S r) := by
  intro n t x hx
  refine ⟨?_,cobar_square M q hq hu r hv.2.2.2 x⟩
  change cobar M q r x ∈ chains q d S (n+1) t
  change x ∈ chains q d S n t at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul s _ _ h => rw [map_smul]; exact Submodule.smul_mem _ s h
  | mem y hy =>
    obtain ⟨l,v,k,rfl,hl,rfl,hv',hk,rfl⟩ := hy
    change cobar M q r (word l v) ∈ _
    rw [cobar_word]
    apply Submodule.sub_mem
    · have h : deg (one p) = 0 := by simp [deg,one,ThomComoduleSpec.degreeSum]
      simpa only [List.length_cons,List.map_cons,List.sum_cons,h,zero_add] using
        word_mem q S d (one p::l) (List.forall_mem_cons.mpr ⟨hu,hl⟩) v hv' k hk
    exact rest_mem M q d S r hv hs v hv' k hk l hl


lemma all_quotient : quotientLaw M.mul M.comul (allBars p) := by
  have h (x : A p) : project (allBars p) x = x := by
    simp [project,mask,allBars,ext_identity]
  constructor
  · intro i j; simp only [h,times,ext_b]
  · intro i; rw [h,ext_b]

lemma regular_valid (d : I → ℕ) :
    Valid M (allBars p) (ThomCobarChangeSpec.plus deg d) (regular M) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i; simp [mask,allBars,ext_identity]
  · rintro ⟨i,j⟩
    apply SupportedOn.extend (q := fun z : B p × B p × I => deg z.1 + (deg z.2.1 + d z.2.2) = deg i + d j)
    intro w hw
    apply SupportedOn.basis
    have e := M.graded i w hw
    simp only [M.degree] at e
    rw [← Nat.add_assoc,e]
  · rintro ⟨i,j⟩
    have h := congrArg (ext (fun k => b p (k,j))) (M.left i)
    simpa only [regular,← ext_comp,ext_b,ext_smul] using h
  · rintro ⟨i,j⟩
    have h := congrArg (ext (fun z => b p (z.1,z.2.1,z.2.2,j))) (M.assoc i)
    have hd (a : B p) : delta M (allBars p) a = M.comul a := by
      simp [delta,project₂,allBars,mask,ext_identity]
    simpa only [regular,hd,tb,← ext_comp,ext_b] using h

lemma induced_stable (s : Act p I) : Stable (induced M q s) (regular M) := by
  intro x hx a
  let F := fun z : B p × B p × I =>
    ext (fun w => if w.1 = a then b p (w.2,z.2) else 0) (M.comul z.1)
  let G := fun z : B p × I =>
    ext (fun w => b p (w.1,w.2,z.2)) (rho M q (b p z.1)) - ten (b p z.1) (s z.2)
  change ext G x = 0 at hx
  change ext G (ThomCobarChangeSpec.slice a (ext (regular M) x)) = 0
  rw [← ext_zero F,← hx]
  have step (i : B p) (j : I) :
      ext G (ThomCobarChangeSpec.slice a (regular M (i,j))) = ext F (G (i,j)) := by
    have h := congrArg (ext (fun z => if z.1 = a then b p (z.2.1,z.2.2,j) else 0))
      (mixed M q (b p i))
    simp only [tb,← ext_comp,ext_b,ei] at h
    have sw := bil_swap (fun (z : B p × I) (w : B p × B p) =>
      if w.1 = a then b p (w.2,z) else 0) (s j) (M.comul i)
    simp only [bil,ei] at sw
    simp only [G,F,ThomCobarChangeSpec.slice,regular,← ext_comp,ext_b,apply_ite (ext _),
      ext_zero,exsub,tb,h,sw]
    have diff (c : Prop) [Decidable c] (u v : Vec p (B p × B p × I)) :
        (if c then u-v else 0) = (if c then u else 0) - (if c then v else 0) := by split <;> simp
    simp only [diff,extDiff]
  simp only [ThomCobarChangeSpec.slice,← ext_comp]
  congr 1
  funext z
  simpa only [ThomCobarChangeSpec.slice,← ext_comp] using step z.1 z.2

lemma induced_complex (d : I → ℕ) (s : Act p I) :
    IsComplex (complex M (allBars p) (ThomCobarChangeSpec.plus deg d)
      (induced M q s) (regular M)) :=
  isComplex_of_valid M _ (all_quotient M) True.intro _ _ _ (regular_valid M d)
    (induced_stable M q s)

lemma target_complex (hq : quotientLaw M.mul M.comul q) (hu : q (one p))
    (d : I → ℕ) (s : Act p I) (hv : Valid M q d s) :
    IsComplex (complex M q d ⊤ s) :=
  isComplex_of_valid M q hq hu d ⊤ s hv (by intro x hx a; exact Submodule.mem_top)

def invariant (r : Act p I) (x : Vec p I) := ext r x = ten (b p (one p)) x

lemma proj_section (v : Vec p I) : ext (proj M) (ten (b p (one p)) v) = v := by
  simp [tb,← ext_comp,proj,M.aug,ext_identity]

lemma regular_invariant (x : Tensor p (B p) I) :
    invariant (regular M) x ↔ x = ten (b p (one p)) (ext (proj M) x) := by
  constructor
  · intro h
    let F := fun z : B p × B p × I => M.eps z.2.1 • b p (z.1,z.2.2)
    have e (i : B p) (j : I) :
        ext (fun w => M.eps w.2 • b p (w.1,j)) (M.comul i) = b p (i,j) := by
      simpa only [← ext_comp,ext_b,ext_smul] using congrArg (ext (fun a => b p (a,j))) (M.right i)
    have he := congrArg (ext F) h
    have eq : ext F (ext (regular M) x) = x := by
      simp only [regular,F,← ext_comp,ext_b,e]
      exact ext_identity _
    rw [eq] at he
    simpa only [F,proj,tb,← ext_comp,ext_b,ext_smul] using he
  · intro h
    nth_rw 1 [h]
    simp only [invariant,regular,tb,← ext_comp,ext_b,M.unital]

lemma unit_induced (hu : q (one p)) (s : Act p I) (x : Vec p I) :
    ten (b p (one p)) x ∈ induced M q s ↔ invariant s x := by
  rw [induced,LinearMap.mem_ker]
  change ext _ _ = 0 ↔ _
  have e : rho M q (b p (one p)) = b p (one p,one p) := by
    simp [rho,M.unital,mask,hu]
  simp only [tb,← ext_comp,ext_b,e,extDiff,sub_eq_zero]
  constructor
  · intro h
    have he := congrArg (ext (fun z => b p z.2)) h
    simpa only [invariant,tb,← ext_comp,ext_b,ext_identity] using he.symm
  · intro h
    simpa only [invariant,tb,← ext_comp,ext_b] using
      congrArg (ext (fun z => b p (one p,z))) h.symm

lemma proj_inv (hu : q (one p)) (s : Act p I) (x : Tensor p (B p) I)
    (hx : invariant (regular M) x) :
    x ∈ induced M q s ↔ invariant s (ext (proj M) x) := by
  rw [← unit_induced M q hu,← (regular_invariant M x).mp hx]

lemma empty_cycle (r : Act p I) (x : Vec p I) :
    cobar M q r (word [] x) = 0 ↔ invariant r x := by
  rw [cobar_word,sub_eq_zero]
  constructor
  · intro h
    have he := congrArg (ext (fun z : Word p I => b p (z.1.headD (one p),z.2))) h
    simpa only [word,tb,rest,tailD,← ext_comp,ext_b,List.headD_cons,invariant,Prod.mk.eta,ext_identity]
      using he.symm
  · intro h
    simpa only [word,tb,rest,tailD,← ext_comp,ext_b,invariant] using
      congrArg (ext (fun z => b p ([z.1],z.2))) h.symm

lemma empty_lift (hu : q (one p)) (s : Act p I) (d : I → ℕ) (k : ℕ)
    (x : Vec p I) (hk : homogeneous d k x) (hx : cobar M q s (word [] x) = 0) :
    ∃! y : Tensor p (B p) I, y ∈ induced M q s ∧
      homogeneous (ThomCobarChangeSpec.plus deg d) k y ∧
      cobar M (allBars p) (regular M) (word [] y) = 0 ∧
      compareBars q (proj M) (word [] y) = word [] x := by
  rw [empty_cycle] at hx
  refine ⟨ten (b p (one p)) x,⟨(unit_induced M q hu s x).mpr hx,?_,?_,?_⟩,?_⟩
  · rw [tb]
    apply SupportedOn.extend (q := fun z => ThomCobarChangeSpec.plus deg d z = k)
    intro i hi
    apply SupportedOn.basis
    simp [ThomCobarChangeSpec.plus,deg,one,ThomComoduleSpec.degreeSum,hk i hi]
  · rw [empty_cycle,regular_invariant,proj_section]
  · simp only [comparison_word,proj_section,List.not_mem_nil,false_implies,implies_true,ite_true]
  rintro y ⟨_,_,hy,e⟩
  rw [empty_cycle,regular_invariant] at hy
  simp only [comparison_word,List.not_mem_nil,false_implies,implies_true,ite_true] at e
  rw [hy]
  have he := congrArg (ext (fun z => b p z.2)) e
  have h : ext (proj M) y = x := by
    unfold word at he
    rw [tb,tb,← ext_comp,← ext_comp (f := fun j => b p ([],j)) (x := x)] at he
    simpa only [ext_b,ext_identity] using he
  rw [h]

theorem comparison (hp : p.Prime) (g : GeneratorLaws M) (h : q = E ∨ q = E0)
    (d : I → ℕ) (s : Act p I) (hv : Valid M q d s) :
    let X := complex M (allBars p) (ThomCobarChangeSpec.plus deg d) (induced M q s) (regular M)
    let Y := complex M q d ⊤ s
    let F := compareBars q (proj M)
    IsComplex X ∧ IsComplex Y ∧ ChainMap X Y F ∧
    (∀ n t, ∃ f : H X n t →ₗ[ZMod p] H Y n t, ∀ x : cycles X n t,
      ∃ h : F x.val ∈ cycles Y n t, f (cls X n t x) = cls Y n t ⟨F x.val,h⟩) ∧
    (∀ x : Tensor p (B p) I, x ∈ induced M E (ThomCobarChangeSpec.trivial p) ↔
      x.filter (fun z => P z.1) = x) := by
  have hq : quotientLaw M.mul M.comul q := by
    rcases h with rfl|rfl
    · exact M.quotient
    · exact M.further
  have hu : q (one p) := by
    rcases h with rfl|rfl
    · rfl
    · exact ⟨rfl,fun _ _ => rfl⟩
  have hf := changeMap M q hq hu d s
  exact ⟨induced_complex M q d s,target_complex M q hq hu d s hv,hf,
    fun n t => ⟨onClasses _ _ _ hf n t,fun x =>
      ⟨cycles_map _ _ _ hf n t _ x.property,rfl⟩⟩,polynomial M hp g⟩

lemma connected (hp : p.Prime) (i : B p) (hn : i ≠ one p) : 0 < deg i := by
  by_cases h : P i
  · exact degPol hp i h hn
  have h0 : i.val.2.toMultiset ≠ 0 := fun a => h (by
    simpa [P] using congrArg Multiset.toFinsupp a)
  obtain ⟨k,hk0⟩ := Multiset.exists_mem_of_ne_zero h0
  obtain ⟨m,hm⟩ := Multiset.exists_cons_of_mem hk0
  have e : 0 < (if p = 2 then MilnorSpec.xiDeg 2 else MilnorSpec.tauDeg p) k := by
    split
    next he =>
      have hk := congrArg Multiset.toFinsupp hm
      rw [Finsupp.toMultiset_toFinsupp,← Multiset.singleton_add,Multiset.toFinsupp_add,
        Multiset.toFinsupp_singleton] at hk
      have e0 := i.property.2.2 he
      rw [hk,Finsupp.add_apply,Finsupp.single_apply] at e0
      have e1 : 1 < 2^k := one_lt_pow₀ (by decide) (by split at e0 <;> omega)
      simpa only [MilnorSpec.xiDeg,ite_true] using Nat.sub_pos_of_lt e1
    unfold MilnorSpec.tauDeg
    have h1 := pow_pos hp.pos k
    omega
  simp only [deg,ThomComoduleSpec.degreeSum,hm,Multiset.map_cons,Multiset.sum_cons]
  omega

lemma triangular_equiv (f : I → Vec p I) (d : I → ℕ)
    (h : ∀ i, SupportedOn (fun j => d j < d i) (f i - b p i)) :
    Function.Bijective (ext f) := by
  let L := fun n => {v : Vec p I | SupportedOn (fun i => d i < n) v}
  have base (v : Vec p I) (hv : v ∈ L 0) : v = 0 := by
    ext i
    exact Finsupp.notMem_support_iff.mp fun hi => Nat.not_lt_zero _ (hv i hi)
  have descend (n : ℕ) (v : Vec p I) (hv : v ∈ L (n+1)) : ext f v - v ∈ L n := by
    have eq : ext f v - v = ext (fun i => f i - b p i) v := by rw [extDiff,ext_identity]
    rw [eq]
    exact SupportedOn.extend fun i hi j hj => lt_of_lt_of_le (h i j hj) (Nat.le_of_lt_succ (hv i hi))
  have bound (v : Vec p I) : v ∈ L (v.support.sup d + 1) :=
    fun _ hi => Nat.lt_succ_of_le (Finset.le_sup hi)
  constructor
  · suffices ker : ∀ n v, v ∈ L n → ext f v = 0 → v = 0 by
      intro x y he
      exact sub_eq_zero.mp (ker _ _ (bound (x-y)) (by rw [exsub,he,sub_self]))
    intro n
    induction n with
    | zero => exact fun v hv _ => base v hv
    | succ n ih =>
      intro v hv e
      have hh := ih _ (descend n v hv) (by rw [exsub,e,ext_zero,sub_self])
      simpa [e] using hh
  · suffices sur : ∀ n v, v ∈ L n → ∃ u, ext f u = v from fun v => sur _ v (bound v)
    intro n
    induction n with
    | zero => exact fun v hv => ⟨0,by rw [base v hv,ext_zero]⟩
    | succ n ih =>
      intro v hv
      obtain ⟨u,hu⟩ := ih _ (descend n v hv)
      exact ⟨v-u,by rw [exsub,hu,sub_sub_cancel]⟩

variable (X : Comodule M.toCoalgebra I)

def swapBack (z : B p × I × J) :=
  sign p (X.deg z.2.1) (deg z.1) • b p (z.2.1,z.1,z.2.2)
def swapOut (z : I × B p × J) :=
  sign p (X.deg z.1) (deg z.2.1) • b p (z.2.1,z.1,z.2.2)

lemma sign_sq (i j : ℕ) : sign p i j * sign p i j = 1 := by
  rw [sign,← mul_pow,neg_mul_neg,one_mul,one_pow]

lemma swap_bij : Function.Bijective (ext (swapBack M X (J := J))) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨ext (swapOut M X),?_,?_⟩
  · intro x
    simp only [swapBack,swapOut,← ext_comp,ext_smul,ext_b,smul_smul,sign_sq,one_smul,Prod.mk.eta,
      ext_identity]
  · intro x
    simp only [swapBack,swapOut,← ext_comp,ext_smul,ext_b,smul_smul,sign_sq,one_smul,Prod.mk.eta,
      ext_identity]

def twistQ (z : I × B p × J) :=
  ext (fun w => sign p (X.deg w.2) (deg z.2.1) •
    ten (project q (M.mul w.1 z.2.1)) (b p (w.2,z.2.2))) (X.coact z.1)

def twistExt (z : I × B p × J) :=
  if q z.2.1 then twistQ M q X z else swapOut M X z

lemma twistExt_bij (hp : p.Prime) : Function.Bijective (ext (twistExt M q X (J := J))) := by
  let f := fun z : I × B p × J => ext (swapBack M X) (twistExt M q X z)
  have h : Function.Bijective (ext f) := by
    apply triangular_equiv f (fun z => X.deg z.1)
    rintro ⟨i,a,j⟩
    have c : ext (fun z => M.eps z.1 • b p (z.2,a,j)) (X.coact i) = b p (i,a,j) := by
      simpa only [← ext_comp,ext_smul,ext_b] using
        congrArg (ext (fun k => b p (k,a,j))) (X.counit i)
    by_cases ha : q a
    case neg => simp [f,twistExt,ha,swapOut,swapBack,smul_smul,sign_sq,SupportedOn]
    rw [← c]
    simp only [f,twistExt,ha,ite_true,twistQ]
    rw [← ext_comp,← extDiff]
    apply SupportedOn.extend
    intro z hz
    by_cases e : z.1 = one p
    · simp [e,M.unit,project_basis,ha,swapBack,smul_smul,sign_sq,M.aug,SupportedOn]
    have hpos := connected hp z.1 e
    have hd := X.graded i z hz
    simp only [M.degree] at hd
    rw [M.aug,ite_eq_right e,zero_smul,sub_zero,ext_smul,bt,← ext_comp]
    apply SupportedOn.scale
    apply SupportedOn.extend
    intro k _
    rw [ext_b]
    unfold swapBack
    apply SupportedOn.scale
    apply SupportedOn.basis
    change X.deg z.2 < X.deg i
    omega
  have hh : Function.Bijective ((ext (swapBack M X)) ∘ ext (twistExt M q X (J := J))) := by
    have eq : (ext (swapBack M X)) ∘ ext (twistExt M q X (J := J)) = ext f :=
      funext fun _ => (ext_comp _ _ _).symm
    rw [eq]; exact h
  exact ⟨hh.1.of_comp,fun y => by
    obtain ⟨v,hv⟩ := hh.2 (ext (swapBack M X) y)
    exact ⟨v,(swap_bij M X).1 hv⟩⟩

lemma twist_bij (hp : p.Prime) : Function.Bijective (ext (twist M X (J := J))) := by
  have h : twistExt M (allBars p) X (J := J) = twist M X := by
    funext z
    rw [twistExt,ite_eq_left (show allBars p z.2.1 from True.intro)]
    simp only [twistQ,twist,project,mask,allBars,ite_true,ext_identity]
  rw [← h]
  exact twistExt_bij M _ X hp

lemma twist_proj (z : I × B p × J) :
    ext (proj M) (twist M X z) = forgetA M z := by
  obtain ⟨i,a,j⟩ := z
  have aux (u v : B p) (k : I × J) :
      ext (fun w => M.eps w • b p k) (M.mul u v) = (M.eps u * M.eps v) • b p k := by
    rw [← M.aug_mul]
    suffices ∀ y : A p, ext (fun w => M.eps w • b p k) y = y (one p) • b p k from this _
    intro y
    refine vector_induction y (by simp) ?_ ?_ ?_
    · intro c d hc hd; rw [ext_add,hc,hd,Finsupp.add_apply,add_smul]
    · intro s c hc; rw [ext_smul,hc,Finsupp.smul_apply,smul_smul]; rfl
    intro u _
    rw [ext_b,M.aug]
    simp [b,Finsupp.single_apply]
  have e (w : B p × I) :
      sign p (X.deg w.2) (deg a) • ((M.eps w.1 * M.eps a) • b p (w.2,j)) =
        M.eps w.1 • (M.eps a • b p (w.2,j)) := by
    by_cases ha : a = one p
    · have hu : deg a = 0 := by simp [ha,deg,one,ThomComoduleSpec.degreeSum]
      simp [hu,sign,smul_smul]
    simp [M.aug,ha]
  have h := congrArg (ext (fun k => M.eps a • b p (k,j))) (X.counit i)
  simpa only [twist,forgetA,proj,bt,← ext_comp,ext_smul,ext_b,aux,e] using h


lemma homogeneous_filter (d : I → ℕ) (n : ℕ) (x : Vec p I) :
    homogeneous d n x ↔ x.filter (fun i => d i = n) = x := by
  constructor
  · intro h
    ext i
    rw [Finsupp.filter_apply]
    split
    · rfl
    next he => exact (Finsupp.notMem_support_iff.mp fun hi => he (h i hi)).symm
  intro h i hi
  rw [← h,Finsupp.mem_support_iff,Finsupp.filter_apply] at hi
  split at hi
  · assumption
  contradiction

lemma preserve_iff (d : I → ℕ) (e : J → ℕ) (f : I → Vec p J)
    (hf : ∀ i, homogeneous e (d i) (f i)) (hinj : Function.Injective (ext f))
    (n : ℕ) (x : Vec p I) : homogeneous d n x ↔ homogeneous e n (ext f x) := by
  rw [homogeneous_filter,homogeneous_filter,← hinj.eq_iff]
  have h (i : I) : (f i).filter (fun j => e j = n) = if d i = n then f i else 0 := by
    ext j
    rw [Finsupp.filter_apply]
    by_cases hj : j ∈ (f i).support
    · rw [hf i j hj]; split <;> simp
    · split <;> split <;> simp [Finsupp.notMem_support_iff.mp hj]
  have comm : (ext f x).filter (fun j => e j = n) =
      ext f (x.filter (fun i => d i = n)) := by
    refine vector_induction x (by simp [Finsupp.filter_zero]) ?_ ?_ ?_
    · intro a c ha hc; simp only [ext_add,Finsupp.filter_add,ha,hc]
    · intro s a ha; simp only [ext_smul,Finsupp.filter_smul,ha]
    intro i _
    rw [ext_b,h,mask _ (b p i),ext_b]
    split <;> simp
  rw [comm]

lemma twist_degrees (hp : p.Prime) (d : J → ℕ) (n : ℕ) (x : Vec p (I × B p × J)) :
    homogeneous (ThomCobarChangeSpec.plus X.deg (ThomCobarChangeSpec.plus deg d)) n x ↔
    homogeneous (ThomCobarChangeSpec.plus deg (ThomCobarChangeSpec.plus X.deg d)) n
      (ext (twist M X) x) := by
  apply preserve_iff _ _ _ _ (twist_bij M X hp).1
  rintro ⟨i,a,j⟩
  apply SupportedOn.extend (q := fun z : B p × I × J =>
    deg z.1 + (X.deg z.2.1 + d z.2.2) = X.deg i + (deg a + d j))
  intro w hw
  apply SupportedOn.scale
  rw [bt]
  apply SupportedOn.extend
  intro k hk
  apply SupportedOn.basis
  have h := X.graded i w hw
  have g := M.mul_deg w.1 a k hk
  simp only [M.degree] at g h
  change deg k + (X.deg w.2 + d j) = X.deg i + (deg a + d j)
  omega


def tensorEquiv (hp : p.Prime) :
    Vec p (I × B p × J) ≃ₗ[ZMod p] Vec p (B p × I × J) :=
  LinearEquiv.ofBijective (lin (twist M X)) (twist_bij M X hp)

lemma tensorEquiv_proj (hp : p.Prime) (x : Vec p (I × B p × J)) :
    ext (proj M) (tensorEquiv M X hp x) = ext (forgetA M) x := by
  change ext _ (ext (twist M X) x) = _
  rw [← ext_comp]
  simp only [twist_proj]


section Multiplication

lemma extend_congr (x : Vec p I) {f g : I → Vec p J}
    (h : ∀ i ∈ x.support, f i = g i) : ext f x = ext g x := by
  refine vector_induction x (by simp) ?_ ?_ ?_
  · intro a c ha hc; rw [ext_add,ext_add,ha,hc]
  · intro s a ha; rw [ext_smul,ext_smul,ha]
  intro i hi; rw [ext_b,ext_b,h i hi]

lemma extend_swap (f : I → J → Vec p K) (x : Vec p I) (y : Vec p J) :
    ext (fun i => ext (f i) y) x = ext (fun j => ext (fun i => f i j) x) y :=
  bil_swap f x y

lemma extend_scale (x : Vec p I) (f : I → Vec p J) (s : ZMod p) :
    ext (fun i => s • f i) x = s • ext f x := by
  refine vector_induction x (by simp) ?_ ?_ (by intros; simp)
  · intro a c ha hc; rw [ext_add,ext_add,ha,hc,smul_add]
  · intro t a ha; rw [ext_smul,ext_smul,ha,smul_comm]

lemma extend_map (F : Vec p J →ₗ[ZMod p] Vec p K) (g : I → Vec p J) (x : Vec p I) :
    F (ext g x) = ext (fun i => F (g i)) x := by
  refine vector_induction x (by simp) ?_ ?_ (by intros; simp)
  · intro a c ha hc; rw [ext_add,ext_add,map_add,ha,hc]
  · intro t a ha; rw [ext_smul,ext_smul,map_smul,ha]

lemma coact_test (d : I → ℕ) (r : Act p I) (S : Space p I)
    (hv : Valid M (allBars p) d r) (hs : Stable S r)
    (x : Vec p I) (hx : x ∈ S) (n : ℕ) (hn : homogeneous d n x)
    (F G : B p × I → Vec p K)
    (h : ∀ a v, v ∈ S → ∀ k, homogeneous d k v →
      ext (fun i => F (a,i)) v = ext (fun i => G (a,i)) v) :
    ext F (ext r x) = ext G (ext r x) := by
  have supp : homogeneous (fun z => deg z.1 + d z.2) n (ext r x) := by
    apply SupportedOn.extend (q := fun z : B p × I => deg z.1 + d z.2 = n)
    intro i hi z hz; exact (hv.2.1 i z hz).trans (hn i hi)
  rw [slice_sum (ext r x),ext_sum,ext_sum]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨⟨u,i⟩,hi,rfl⟩ := Finset.mem_image.mp ha
  simp only [tb,← ext_comp,ext_b]
  apply h u _ (hs x hx u) (d i)
  intro j hj
  rw [Finsupp.mem_support_iff,slice_apply,← Finsupp.mem_support_iff] at hj
  exact Nat.add_left_cancel ((supp (u,j) hj).trans (supp (u,i) hi).symm)

def attach (v : A p) (x : Vec p (Word p I)) :=
  ext (fun c => prepend c x) v

lemma attach_ext (v : A p) (f : I → Vec p (Word p J)) (x : Vec p I) :
    ext (fun i => attach v (f i)) x = attach v (ext f x) := by
  unfold attach
  rw [extend_swap (fun i c => prepend c (f i))]
  simp only [prepend,← ext_comp]

lemma compare_attach (f : I → Vec p J) (v : A p) (x : Vec p (Word p I)) :
    compareBars q f (attach v x) = attach (project q v) (compareBars q f x) := by
  unfold attach
  rw [extend_map]
  simp only [comparison_prepend,project,mask,← ext_comp,apply_ite (ext _),ext_b,ext_zero]

def drive (d : I → ℕ) (r : Act p I) (h : I → Vec p I) :
    List (B p) → I → Vec p (Word p I)
  | [], i => word [] (h i)
  | a::l, i => ext (fun z => sign p (d z.2) (deg a) •
      attach (project q (M.mul z.1 a)) (drive d r h l z.2)) (r i)

lemma drive_step (d : I → ℕ) (g : I → Vec p (Word p I)) (v : A p)
    (a : B p) (x : Vec p I) (n : ℕ) (hn : homogeneous d n x) :
    ext (fun i => sign p (d i) (deg a) • attach v (g i)) x =
      sign p n (deg a) • attach v (ext g x) := by
  rw [← attach_ext,← extend_scale]
  apply extend_congr
  intro i hi; rw [hn i hi]

lemma project_mul_zero (hq : quotientLaw M.mul M.comul q) (a c : B p)
    (h : ¬(q a ∧ q c)) : project q (M.mul a c) = 0 := by
  rw [hq.1,project_basis,project_basis]
  by_cases ha : q a
  · have hc : ¬ q c := fun he => h ⟨ha,he⟩
    simp [ha,hc,times,project,Finsupp.filter_zero]
  simp [ha,times,project,Finsupp.filter_zero]

lemma proj_all (x : A p) : project (allBars p) x = x := by
  simp [project,mask,allBars,ext_identity]


lemma drive_comparison (hq : quotientLaw M.mul M.comul q)
    (d : I → ℕ) (r : Act p I) (S : Space p I) (e : J → ℕ) (s : Act p J)
    (f : I → Vec p J) (hv : Valid M (allBars p) d r) (hs : Stable S r)
    (hf : ∀ i, homogeneous e (d i) (f i)) (hc : ∀ x ∈ S, Colinear q r s f x)
    (h : I → Vec p I) (g : J → Vec p J)
    (hg : ∀ x ∈ S, ext f (ext h x) = ext g (ext f x))
    (l : List (B p)) (x : Vec p I) (hx : x ∈ S) (n : ℕ) (hn : homogeneous d n x) :
    compareBars q f (ext (drive M (allBars p) d r h l) x) =
      if ∀ c ∈ l, q c then ext (drive M q e s g l) (ext f x) else 0 := by
  induction l generalizing x n with
  | nil =>
    have eq {U : Type} (a : U → Vec p U) (y : Vec p U) (D : U → ℕ) (R : Act p U)
        (Q : B p → Prop) :
        ext (drive M Q D R a []) y = word [] (ext a y) := by
      simp only [drive,word,tb,← ext_comp]
    rw [eq,comparison_word,eq,hg x hx]
  | cons a l ih =>
    let L := drive M (allBars p) d r h l
    let R := drive M q e s g l
    let F := fun z : B p × I => sign p (d z.2) (deg a) • attach (M.mul z.1 a) (L z.2)
    let G := fun z : B p × J => sign p (e z.2) (deg a) • attach (project q (M.mul z.1 a)) (R z.2)
    have left : ext (drive M (allBars p) d r h (a::l)) x = ext F (ext r x) := by
      simp only [drive,proj_all,← ext_comp,F,L]
    have right : ext (drive M q e s g (a::l)) (ext f x) = ext G (ext s (ext f x)) :=
      ext_comp _ _ _
    let T := fun z : B p × I => if q z.1 then ten (b p z.1) (f z.2) else 0
    have col : ext s (ext f x) = ext T (ext r x) := (hc x hx).symm
    rw [left,right,col,extend_map,← ext_comp G,← ei]
    apply coact_test M d r S hv hs x hx n hn
    intro u v hv' k hk
    have hd : homogeneous e k (ext f v) := by
      apply SupportedOn.extend (q := fun j => e j = k)
      intro i hi j hj; exact (hf i j hj).trans (hk i hi)
    rw [← extend_map]
    have lt : ext (fun i => F (u,i)) v =
        sign p k (deg a) • attach (M.mul u a) (ext L v) :=
      drive_step d L (M.mul u a) a v k hk
    have rt : ext (fun i => ext G (T (u,i))) v =
        if q u then sign p k (deg a) • attach (project q (M.mul u a)) (ext R (ext f v)) else 0 := by
      by_cases hu : q u
      · simp only [T,hu,ite_true,tb,← ext_comp,ext_b]
        simpa only [G,← ext_comp] using drive_step e R (project q (M.mul u a)) a _ k hd
      simp only [T,hu,ite_false,ext_zero,extNil]
    have ih' : compareBars q f (ext L v) = if ∀ b ∈ l, q b then ext R (ext f v) else 0 :=
      ih v hv' k hk
    rw [lt,map_smul,compare_attach,ih',ei,rt]
    simp only [List.forall_mem_cons]
    by_cases hu : q u ∧ q a
    · simp only [hu.1,hu.2,true_and,ite_true]
      split
      · rfl
      simp [attach,prepend,extNil]
    rw [project_mul_zero M q hq u a hu]
    simp only [attach,ext_zero,smul_zero,ite_self]

def front (l : List (B p)) (x : Vec p (Word p I)) :=
  ext (fun z => b p (l ++ z.1,z.2)) x

lemma front_compare (l : List (B p)) (x : Vec p (Word p I)) (f : I → Vec p J) :
    compareBars q f (front l x) =
      if ∀ a ∈ l, q a then front l (compareBars q f x) else 0 := by
  have empty {U : Type} (v : Vec p (Word p U)) : front [] v = v := by
    simp only [front,List.nil_append,Prod.mk.eta,ext_identity]
  have cons {U : Type} (v : Vec p (Word p U)) (a : B p) (k : List (B p)) :
      front (a::k) v = prepend a (front k v) := by
    simp only [front,prepend,← ext_comp,ext_b,List.cons_append]
  induction l with
  | nil => simp [empty]
  | cons a l ih =>
    rw [cons,comparison_prepend,ih,cons]
    simp only [List.forall_mem_cons]
    split_ifs <;> simp [prepend] <;> tauto

lemma drive_eq (d : I → ℕ) (r : Act p I) (h : I → Vec p I) (l : List (B p)) (i : I) :
    drive M q d r h l i =
      ext (fun z => word z.1 (h z.2)) (push M q d r l i) := by
  induction l generalizing i with
  | nil => simp [drive,push]
  | cons a l ih =>
    simp only [drive,push,ih,attach,prepend,word,tb,← ext_comp,ext_b,ext_smul]

lemma cup_word (d : I → ℕ) (r : Act p I) (m : I → I → Vec p I)
    (l k : List (B p)) (x y : Vec p I) :
    cup M q d r m (word l x) (word k y) =
      front l (ext (drive M q d r (fun i => ext (m i) y) k) x) := by
  simp only [cup,word,tb,← ext_comp,ext_b,front,drive_eq]
  apply extend_congr
  intro i _
  rw [extend_swap (fun j z => ext (fun b' => b p (l ++ z.1,b')) (m z.2 j))
    y (push M q d r k i)]


def cupKernel (d : I → ℕ) (r : Act p I) (m : I → I → Vec p I)
    (a c : Word p I) :=
  ext (fun z => ten (b p (a.1 ++ z.1)) (m z.2 c.2)) (push M q d r c.1 a.2)

lemma cup_bil (d : I → ℕ) (r : Act p I) (m : I → I → Vec p I)
    (x y : Vec p (Word p I)) : cup M q d r m x y = bil (cupKernel M q d r m) x y := rfl

lemma respects_products (hq : quotientLaw M.mul M.comul q)
    (d : I → ℕ) (r : Act p I) (S : Space p I) (e : J → ℕ) (s : Act p J)
    (f : I → Vec p J) (hv : Valid M (allBars p) d r) (hs : Stable S r)
    (hf : ∀ i, homogeneous e (d i) (f i)) (hc : ∀ x ∈ S, Colinear q r s f x) :
    Products M q d r S e s f := by
  intro m u hm n t k l x y hx hy
  induction hx using Submodule.span_induction with
  | zero => simp only [cup_bil,map_zero,bil_zeroL]
  | add _ _ _ _ h g => simp only [cup_bil,map_add,bil_addL] at h g ⊢; rw [h,g]
  | smul a _ _ h => simp only [cup_bil,map_smul,bil_smulL] at h ⊢; rw [h]
  | mem _ h =>
    obtain ⟨w,v,j,_,_,_,hS,hv',rfl⟩ := h
    induction hy using Submodule.span_induction with
    | zero => simp only [cup_bil,map_zero,bil_zeroR]
    | add _ _ _ _ h g => simp only [cup_bil,map_add,bil_addR] at h g ⊢; rw [h,g]
    | smul a _ _ h => simp only [cup_bil,map_smul,bil_smulR] at h ⊢; rw [h]
    | mem _ h =>
      obtain ⟨w',v',j',_,_,_,hS',_,rfl⟩ := h
      change compareBars q f (cup M _ d r m (word w v) (word w' v')) =
        cup M q e s u (compareBars q f (word w v)) (compareBars q f (word w' v'))
      rw [cup_word,front_compare,comparison_word,comparison_word,
        drive_comparison M q hq d r S e s f hv hs hf hc _ (fun i => ext (u i) (ext f v'))
          (fun z hz => hm z hz v' hS') w' v hS j hv']
      split_ifs <;> first | exact (cup_word _ _ _ _ _ _ _ _ _).symm |
        simp only [cup_bil,bil_zeroL,bil_zeroR,front,ext_zero]


lemma proj_graded (d : I → ℕ) (z : B p × I) :
    homogeneous d (ThomCobarChangeSpec.plus deg d z) (proj M z) := by
  obtain ⟨i,j⟩ := z
  by_cases h : i = one p
  · apply SupportedOn.scale
    apply SupportedOn.basis
    simp [ThomCobarChangeSpec.plus,h,deg,one,ThomComoduleSpec.degreeSum]
  simp [proj,M.aug,h,homogeneous]

lemma induced_products (hq : quotientLaw M.mul M.comul q)
    (d : I → ℕ) (s : Act p I) :
    Products M q (ThomCobarChangeSpec.plus deg d) (regular M) (induced M q s) d s (proj M) :=
  respects_products M q hq _ _ _ _ _ _ (regular_valid M d) (induced_stable M q s)
    (proj_graded M d) (proj_colinear M q s)
end Multiplication

section Twist
lemma sign_move (a b c d : ℕ) :
    sign p a (c+d) * sign p b c = sign p (b+a) c * sign p a d := by
  simp only [sign,Nat.mul_add,Nat.add_mul,pow_add]
  ac_rfl

lemma twist_left (a u : B p) (i : I) (j : J) :
    ext (regular M) (ten (M.mul u a) (b p (i,j))) =
    ext (fun v => ext (fun w => sign p (deg v.2) (deg w.1) •
      ext (fun b' => ext (fun c => b p (b',c,i,j)) (M.mul v.2 w.2)) (M.mul v.1 w.1))
      (M.comul a)) (M.comul u) := by
  have h := congrArg (ext (fun z => b p (z.1,z.2,i,j))) (M.compat u a)
  simpa only [regular,ten,ttimes,← ext_comp,ext_b,ext_smul] using h

def twistPair (a : B p) (j : J) (z : B p × B p × I) :=
  ext (fun w => (sign p (X.deg z.2.2) (deg a) * sign p (deg z.2.1) (deg w.1)) •
    ext (fun b' => ext (fun c => b p (b',c,z.2.2,j)) (M.mul z.2.1 w.2))
      (M.mul z.1 w.1)) (M.comul a)

lemma twist_first (i : I) (a : B p) (j : J) :
    ext (regular M) (twist M X (i,a,j)) =
    ext (fun z => ext (fun w => twistPair M X a j (z.1,w.1,w.2)) (X.coact z.2))
      (X.coact i) := by
  have h := congrArg (ext (twistPair M X a j)) (X.assoc i)
  simp only [tb,← ext_comp,ext_b] at h
  rw [← h]
  unfold twist
  rw [← ext_comp]
  apply extend_congr
  intro z _
  rw [ext_smul,twist_left]
  simp only [twistPair,← smul_smul,extend_scale]

lemma twist_second (u a : B p) (i : I) (j : J) :
    ext (fun w => twistPair M X a j (u,w.1,w.2)) (X.coact i) =
    ext (fun w => sign p (X.deg i) (deg w.1) •
      ext (fun c => ten (b p c) (twist M X (i,w.2,j))) (M.mul u w.1)) (M.comul a) := by
  unfold twistPair
  rw [extend_swap (fun z w => (sign p (X.deg z.2) (deg a) * sign p (deg z.1) (deg w.1)) •
    ext (fun b' => ext (fun c => b p (b',c,z.2,j)) (M.mul z.1 w.2))
      (M.mul u w.1)) (X.coact i) (M.comul a)]
  apply extend_congr
  intro w hw
  have hd := M.graded a w hw
  simp only [M.degree] at hd
  have eq (z : B p × I) (hz : z ∈ (X.coact i).support) :
      sign p (X.deg z.2) (deg a) * sign p (deg z.1) (deg w.1) =
        sign p (X.deg i) (deg w.1) * sign p (X.deg z.2) (deg w.2) := by
    have he := X.graded i z hz
    simp only [M.degree] at he
    rw [← hd,sign_move,he]
  simp only [twist,tb,bt,← ext_comp,ext_smul,ext_b]
  rw [extend_swap (fun c z =>
    sign p (X.deg z.2) (deg w.2) •
      ext (fun t => b p (c,t,z.2,j)) (M.mul z.1 w.2)) (M.mul u w.1) (X.coact i)
    ,← extend_scale]
  apply extend_congr
  intro z hz
  rw [eq z hz,← smul_smul,extend_scale]

lemma twist_colinear_basis (z : I × B p × J) :
    ext (regular M) (twist M X z) =
      ext (fun w => ten (b p w.1) (twist M X w.2))
        (diag M (allBars p) X.deg X.coact (regular M) z) := by
  obtain ⟨i,a,j⟩ := z
  rw [twist_first]
  simp only [twist_second,diag,regular,proj_all,bt,← ext_comp,ext_b,ext_smul]

lemma twist_colinear (x : Vec p (I × B p × J)) :
    ext (regular M) (ext (twist M X) x) =
      ext (fun z => ten (b p z.1) (twist M X z.2))
        (ext (diag M (allBars p) X.deg X.coact (regular M)) x) := by
  rw [← ext_comp,← ext_comp (f := diag M _ _ _ _)]
  exact extend_congr x (fun z _ => twist_colinear_basis M X z)


def liftRight (f : I → Vec p J) (z : K × I) := ten (b p z.1) (f z.2)

lemma over_comp (g : J → Vec p K) (f : I → Vec p J) (z : L × I) :
    ext (liftRight g) (liftRight f z) = liftRight (fun i => ext g (f i)) z := by
  simp only [liftRight,tb,← ext_comp,ext_b]

lemma over_twist (f : J → Vec p K) (z : I × B p × J) :
    ext (liftRight (liftRight f)) (twist M X z) =
      ext (twist M X) (liftRight (liftRight f) z) := by
  obtain ⟨i,a,j⟩ := z
  simp only [liftRight,tb,twist,bt,← ext_comp,ext_b,ext_smul]
  have sw (u : B p × I) :
      ext (fun c => ext (fun k => b p (c,u.2,k)) (f j)) (M.mul u.1 a) =
      ext (fun k => ext (fun c => b p (c,u.2,k)) (M.mul u.1 a)) (f j) :=
    extend_swap (fun c k => b p (c,u.2,k)) (M.mul u.1 a) (f j)
  simp only [sw,← extend_scale]
  rw [extend_swap (fun (u : B p × I) (k : K) =>
    ext (fun c => sign p (X.deg u.2) (deg a) • b p (c,u.2,k)) (M.mul u.1 a)) (X.coact i) (f j)]

lemma over_slice (f : I → Vec p J) (x : Tensor p K I) (k : K) :
    ThomCobarChangeSpec.slice k (ext (liftRight f) x) =
      ext f (ThomCobarChangeSpec.slice k x) := by
  simp only [ThomCobarChangeSpec.slice,liftRight,tb,← ext_comp,ext_b,apply_ite (ext _),
    ext_zero,ei,ext_identity]

lemma over_zero (f : I → Vec p J) (x : Tensor p K I) :
    ext (liftRight f) x = 0 ↔ ∀ k, ext f (ThomCobarChangeSpec.slice k x) = 0 := by
  constructor
  · intro h k; rw [← over_slice,h]; simp [ThomCobarChangeSpec.slice]
  intro h
  ext ⟨k,j⟩
  rw [← slice_apply,over_slice,h]; rfl

lemma over_inj (f : I → Vec p J) (hf : Function.Injective (ext f)) :
    Function.Injective (ext (liftRight f (K := K))) := by
  intro x y h
  ext ⟨k,i⟩
  have e := congrArg (ThomCobarChangeSpec.slice k) h
  rw [over_slice,over_slice] at e
  rw [← slice_apply,hf e,slice_apply]

lemma diag_factor (s : Act p J) (z : I × J) :
    diag M q X.deg X.coact s z = ext (twistQ M q X) (liftRight s z) := by
  simp only [diag,twistQ,liftRight,tb,← ext_comp,ext_b]
  rw [extend_swap (fun (a : B p × I) (c : B p × J) => sign p (X.deg a.2) (deg c.1) •
    ten (project q (M.mul a.1 c.1)) (b p (a.2,c.2))) (X.coact z.1) (s z.2)]

lemma diag_extension (s : Act p J) (hs : ∀ j, (s j).filter (fun z => q z.1) = s j)
    (z : I × J) :
    diag M q X.deg X.coact s z = ext (twistExt M q X) (liftRight s z) := by
  rw [diag_factor]
  simp only [liftRight,tb,← ext_comp,ext_b]
  apply extend_congr
  intro a ha
  rw [← hs z.2,Finsupp.mem_support_iff,Finsupp.filter_apply] at ha
  split at ha
  next h => simp [twistExt,h]
  contradiction

lemma twistQ_eq (z : I × B p × J) :
    twistQ M q X z = (twist M X z).filter (fun w => q w.1) := by
  simp only [twistQ,twist,bt,mask,project,← ext_comp,ext_b,ext_smul,apply_ite (ext _),ext_zero]

lemma twistQ_mask (hq : quotientLaw M.mul M.comul q) (z : I × B p × J) :
    (if q z.2.1 then twistExt M q X z else 0) = twistQ M q X z := by
  by_cases h : q z.2.1
  · simp [h,twistExt]
  have e (a : B p) : project q (M.mul a z.2.1) = 0 :=
    project_mul_zero M q hq a _ (fun h' => h h'.2)
  simp [h,twistQ,e,bt,extNil]


def cut (z : B p × I) := if q z.1 then b p z else 0
def restrictedReg (z : B p × I) :=
  ext (fun w => b p (w.1,w.2,z.2)) (rho M q (b p z.1))
def difference (s : Act p I) (z : B p × I) := restrictedReg M q z - liftRight s z

lemma restrictedReg_eq (z : B p × I) :
    restrictedReg M q z = ext (liftRight (cut q)) (regular M z) := by
  simp only [restrictedReg,regular,rho,mask,← ext_comp,apply_ite (ext _),ext_zero,ext_b,
    liftRight,tb,cut]

lemma twist_factor (hq : quotientLaw M.mul M.comul q) (z : I × B p × J) :
    ext (cut q) (twist M X z) = ext (twistExt M q X) (liftRight (cut q) z) := by
  rw [← show twistQ M q X z = ext (cut q) (twist M X z) by rw [twistQ_eq,mask]; rfl]
  simp only [liftRight,tb,cut,apply_ite (ext _),ext_zero,ext_b,twistQ_mask M q X hq]

lemma slide (f : J → Vec p K) (x : Vec p (I × B p × J)) :
    ext (liftRight (liftRight f)) (ext (twist M X) x) =
      ext (twist M X) (ext (liftRight (liftRight f)) x) := by
  rw [← ext_comp,← ext_comp (f := liftRight (liftRight f))]
  exact extend_congr x (fun z _ => over_twist M X f z)

lemma regular_slide (z : I × B p × J) :
    ext (regular M) (twist M X z) =
      ext (liftRight (twist M X)) (ext (twist M X) (liftRight (regular M) z)) := by
  rw [twist_colinear_basis,diag_factor]
  have e : twistQ M (allBars p) X (J := B p × J) = twist M X := by
    funext y; simp only [twistQ,proj_all,twist]
  rw [e]; rfl

lemma lifted_composition (g : J → Vec p L) (f : I → Vec p J) (x : Vec p (K × I)) :
    ext (liftRight g) (ext (liftRight f) x) =
    ext (liftRight (fun i => ext g (f i))) x := by
  rw [← ext_comp]; simp only [over_comp]

lemma restrict_slide (hq : quotientLaw M.mul M.comul q) (z : I × B p × J) :
    ext (restrictedReg M q) (twist M X z) =
    ext (liftRight (twistExt M q X)) (ext (twist M X) (liftRight (restrictedReg M q) z)) := by
  have eq : restrictedReg M q (I := I × J) = fun w =>
      ext (liftRight (cut q)) (regular M w) := funext (restrictedReg_eq M q)
  rw [eq,ext_comp,regular_slide,lifted_composition]
  simp only [twist_factor M q X hq]
  rw [← lifted_composition,slide]
  have h : restrictedReg M q (I := J) = fun w =>
      ext (liftRight (cut q)) (regular M w) := funext (restrictedReg_eq M q)
  rw [h,over_comp]

lemma defect_twist (hq : quotientLaw M.mul M.comul q) (s : Act p J)
    (hs : ∀ j, (s j).filter (fun z => q z.1) = s j)
    (z : I × B p × J) :
    ext (difference M q (diag M q X.deg X.coact s)) (twist M X z) =
    ext (liftRight (twistExt M q X)) (ext (twist M X) (liftRight (difference M q s) z)) := by
  have sub : liftRight (difference M q s) z =
      liftRight (restrictedReg M q) z - liftRight (liftRight s) z := by
    simp only [liftRight,tb,difference,exsub]
  rw [sub,exsub,exsub,restrict_slide M q X hq z |>.symm]
  unfold difference
  rw [extDiff,← over_twist,lifted_composition]
  have eq := funext (diag_extension M q X s hs)
  rw [eq]


lemma twist_mem (hp : p.Prime) (hq : quotientLaw M.mul M.comul q)
    (s : Act p J) (hs : ∀ j, (s j).filter (fun z => q z.1) = s j)
    (x : Vec p (I × B p × J)) :
    ext (twist M X) x ∈ induced M q (diag M q X.deg X.coact s) ↔
      x ∈ tensorSpace I (induced M q s) := by
  have eq : ext (difference M q (diag M q X.deg X.coact s)) (ext (twist M X) x) =
      ext (liftRight (twistExt M q X))
        (ext (twist M X) (ext (liftRight (difference M q s)) x)) := by
    rw [← ext_comp,← ext_comp (g := twist M X),← ext_comp (g := liftRight _)]
    exact extend_congr x fun z _ => defect_twist M q X hq s hs z
  change ext (difference M q (diag M q X.deg X.coact s)) (ext (twist M X) x) = 0 ↔ _
  rw [eq,← ext_zero (liftRight (twistExt M q X)),
    (over_inj _ (twistExt_bij M q X hp).1).eq_iff,← ext_zero (twist M X),
    (twist_bij M X hp).1.eq_iff,over_zero,tensorSpace,Submodule.mem_iInf]
  rfl

def coefficientIso (hp : p.Prime) (hq : quotientLaw M.mul M.comul q)
    (s : Act p J) (hs : ∀ j, (s j).filter (fun z => q z.1) = s j) :
    tensorSpace I (induced M q s) ≃ₗ[ZMod p] induced M q (diag M q X.deg X.coact s) :=
  let E := tensorEquiv M X (J := J) hp
  { toFun := fun x => ⟨E x.val,(twist_mem M q X hp hq s hs _).mpr x.property⟩
    invFun := fun y => ⟨E.symm y.val,by
      apply (twist_mem M q X hp hq s hs _).mp
      change E (E.symm y.val) ∈ _
      rw [E.apply_symm_apply]
      exact y.property⟩
    left_inv := fun x => Subtype.ext (E.symm_apply_apply x.val)
    right_inv := fun y => Subtype.ext (E.apply_symm_apply y.val)
    map_add' := fun x y => Subtype.ext (map_add E x.val y.val)
    map_smul' := fun a x => Subtype.ext (map_smul E a x.val) }


lemma cut_natural (f : I → Vec p J) (v : Tensor p (B p) I) :
    ext (cut q) (ext (liftRight f) v) = ext (liftRight f) (ext (cut q) v) := by
  simp only [cut,liftRight,tb,← ext_comp,ext_b,apply_ite (ext _),ext_zero]
  apply extend_congr
  intro z _
  by_cases h : q z.1 <;> simp only [h,ite_true,ite_false,extNil]

lemma cut_twist (hq : quotientLaw M.mul M.comul q) (x : Vec p (I × B p × J)) :
    ext (cut q) (ext (twist M X) x) =
    ext (twistExt M q X) (ext (liftRight (cut q)) x) := by
  rw [← ext_comp,← ext_comp (g := twistExt M q X)]
  exact extend_congr x (fun z _ => twist_factor M q X hq z)

lemma cut_twice (hq : quotientLaw M.mul M.comul q) (s : Act p J)
    (hs : ∀ j, (s j).filter (fun z => q z.1) = s j)
    (x : Vec p (I × B p × J)) :
    ext (cut q) (ext (difference M q (diag M q X.deg X.coact s)) (ext (twist M X) x)) =
      ext (liftRight (twistExt M q X)) (ext (twistExt M q X)
        (ext (liftRight (cut q)) (ext (liftRight (difference M q s)) x))) := by
  have eq : ext (difference M q (diag M q X.deg X.coact s)) (ext (twist M X) x) =
      ext (liftRight (twistExt M q X))
        (ext (twist M X) (ext (liftRight (difference M q s)) x)) := by
    rw [← ext_comp,← ext_comp (g := twist M X),← ext_comp (g := liftRight _)]
    exact extend_congr x fun z _ => defect_twist M q X hq s hs z
  rw [eq,cut_natural,cut_twist M q X hq]

def quotientReg (z : B p × I) :=
  ext (fun w => b p (w.1,w.2,z.2)) (delta M q z.1)

lemma cut_reg (hq : quotientLaw M.mul M.comul q) (x : Tensor p (B p) I) :
    ext (cut q) (ext (restrictedReg M q) x) = ext (quotientReg M q) (ext (cut q) x) := by
  rw [← ext_comp,← ext_comp (g := quotientReg M q)]
  apply extend_congr
  intro z _
  change ext _ _ = ext _ (if q z.1 then b p z else 0)
  have e : ext (cut q) (restrictedReg M q z) = quotientReg M q z := by
    simp only [cut,restrictedReg,quotientReg,rho,delta,project₂,mask,← ext_comp,ext_b,
      apply_ite (ext _),ext_zero]
    apply extend_congr
    intro w _
    split_ifs <;> tauto
  rw [e]
  split
  · rw [ext_b]
  next h =>
    rw [quotientReg,delta,hq.2,project_basis,ite_eq_right h,ext_zero,project₂,Finsupp.filter_zero,
      ext_zero,ext_zero]

lemma cut_defect (hq : quotientLaw M.mul M.comul q) (s : Act p J)
    (x : Tensor p (B p) J) :
    ext (cut q) (ext (difference M q s) x) = 0 ↔
    ext (quotientReg M q) (ext (cut q) x) = ext (liftRight s) (ext (cut q) x) := by
  rw [difference_form,exsub,cut_reg M q hq,cut_natural,sub_eq_zero]
  where
    difference_form : ext (difference M q s) x =
        ext (restrictedReg M q) x - ext (liftRight s) x := extDiff _ _ _

lemma diag_cut (s : Act p J) (z : I × J) :
    diag M q X.deg X.coact s z =
      ext (cut q) (ext (twist M X) (liftRight s z)) := by
  rw [diag_factor,← ext_comp]
  apply extend_congr
  intro w _
  rw [twistQ_eq,mask]; rfl

lemma diag_assoc (hq : quotientLaw M.mul M.comul q)
    (d : J → ℕ) (s : Act p J) (hs : Valid M q d s) :
    Coassoc M q (diag M q X.deg X.coact s) := by
  intro z
  have h : ext (cut q) (ext (difference M q s) (s z.2)) = 0 := by
    rw [cut_defect M q hq]
    have he : ext (cut q) (s z.2) = s z.2 := by
      have ht := hs.1 z.2
      rw [mask] at ht; exact ht
    rw [he]; exact hs.2.2.2 z.2
  change ext (quotientReg M q) (diag M q X.deg X.coact s z) =
    ext (liftRight (diag M q X.deg X.coact s)) (diag M q X.deg X.coact s z)
  rw [diag_cut M q X s z,← cut_defect M q hq,cut_twice M q X hq s hs.1,over_comp,over_comp]
  simp only [liftRight,h,tb,ext_zero]

lemma diag_valid (hp : p.Prime) (hq : quotientLaw M.mul M.comul q) (hu : q (one p))
    (d : J → ℕ) (s : Act p J) (hs : Valid M q d s) :
    Valid M q (ThomCobarChangeSpec.plus X.deg d) (diag M q X.deg X.coact s) := by
  refine ⟨?_,?_,?_,diag_assoc M q X hq d s hs⟩
  · intro z
    rw [diag_cut]
    have he (x : Tensor p (B p) (I × J)) :
        ext (cut q) x = x.filter (fun z => q z.1) := (mask _ _).symm
    rw [he]
    ext w
    simp only [Finsupp.filter_apply]
    split <;> rfl
  · intro z
    rw [diag_cut]
    have h1 : homogeneous (ThomCobarChangeSpec.plus X.deg (ThomCobarChangeSpec.plus deg d))
        (X.deg z.1 + d z.2) (liftRight s z) := by
      rw [liftRight,tb]
      apply SupportedOn.extend (q := fun w : I × B p × J =>
        X.deg w.1 + (deg w.2.1 + d w.2.2) = X.deg z.1 + d z.2)
      intro w hw
      exact SupportedOn.basis (congrArg (X.deg z.1 + ·) (hs.2.1 z.2 w hw))
    have h2 := (twist_degrees M X hp d _ _).mp h1
    apply SupportedOn.extend (q := fun w : B p × I × J =>
      deg w.1 + (X.deg w.2.1 + d w.2.2) = X.deg z.1 + d z.2)
    intro w hw
    unfold cut
    split
    · exact SupportedOn.basis (h2 w hw)
    simp [SupportedOn]
  · intro z
    change ext (proj M) (diag M q X.deg X.coact s z) = _
    have he (y : Tensor p (B p) (I × J)) : ext (proj M) (ext (cut q) y) = ext (proj M) y := by
      rw [← ext_comp]
      apply extend_congr
      intro w _
      unfold cut
      split
      · rw [ext_b]
      next h =>
        have hn : w.1 ≠ one p := fun e => h (e.symm ▸ hu)
        simp [proj,M.aug,hn]
    rw [diag_cut,he,← ext_comp]
    simp only [twist_proj,liftRight,tb,← ext_comp,ext_b]
    simpa only [forgetA,← ext_comp,ext_smul,ext_b] using
      congrArg (ext (fun i => b p (z.1,i))) (hs.2.2.1 z.2)


end Twist

section Transport
lemma quasi_comp (U : ComplexData p I) (V : ComplexData p J) (W : ComplexData p K)
    (F : Vec p (Word p I) →ₗ[ZMod p] Vec p (Word p J))
    (G : Vec p (Word p J) →ₗ[ZMod p] Vec p (Word p K))
    (hf : Quasi U V F) (hg : Quasi V W G) : Quasi U W (G.comp F) := by
  refine ⟨hf.1,hg.2.1,?_,?_⟩
  · intro n t x hx
    obtain ⟨ha,e⟩ := hf.2.2.1 n t x hx
    obtain ⟨hb,g⟩ := hg.2.2.1 n t _ ha
    exact ⟨hb,by rw [LinearMap.comp_apply,e,g]; rfl⟩
  intro n t
  obtain ⟨a,ha⟩ := hf.2.2.2 n t
  obtain ⟨c,hc⟩ := hg.2.2.2 n t
  refine ⟨a.trans c,fun x => ?_⟩
  obtain ⟨h,e⟩ := ha x
  obtain ⟨h',e'⟩ := hc ⟨_,h⟩
  refine ⟨h',?_⟩
  rw [LinearEquiv.trans_apply,e]
  exact e'

lemma quasi_of_chain_bij (U : ComplexData p I) (V : ComplexData p J)
    (F : Vec p (Word p I) →ₗ[ZMod p] Vec p (Word p J))
    (hu : IsComplex U) (hv : IsComplex V) (hf : ChainMap U V F) (hi : Function.Injective F)
    (hs : ∀ n t y, y ∈ V.C n t → ∃ x ∈ U.C n t, F x = y) : Quasi U V F := by
  apply quasi_of_lifting U V F hf hu hv
  · intro n t x hx h
    cases n with
    | zero =>
      change F x = 0 at h
      exact show x = 0 from hi (h.trans (map_zero F).symm)
    | succ n =>
      obtain ⟨y,hy,e⟩ := h
      obtain ⟨u,hu',rfl⟩ := hs n t y hy
      exact ⟨u,hu',hi ((hf n t u hu').2.trans e)⟩
  intro n t y hy
  obtain ⟨x,hx,e⟩ := hs n t y hy.1
  refine ⟨x,⟨hx,LinearMap.mem_ker.mpr (hi ?_)⟩,?_⟩
  · rw [(hf n t x hx).2,e,LinearMap.mem_ker.mp hy.2,map_zero]
  rw [e,sub_self]; exact Submodule.zero_mem _

lemma compare_all (f : I → Vec p J) (x : Vec p (Word p I)) :
    compareBars (allBars p) f x = ext (liftRight f) x := by
  change ext _ _ = _
  simp only [allBars,implies_true,ite_true]; rfl

lemma transfer_chains (d : I → ℕ) (e : J → ℕ) (S : Space p I) (T : Space p J)
    (f : I → Vec p J) (hm : ∀ x, ext f x ∈ T ↔ x ∈ S)
    (hd : ∀ n x, homogeneous d n x ↔ homogeneous e n (ext f x))
    (hs : Function.Surjective (ext f)) (n t : ℕ) :
    (chains (allBars p) d S n t).map (compareBars (allBars p) f) =
      chains (allBars p) e T n t := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
    | smul s _ _ h => rw [map_smul]; exact Submodule.smul_mem _ s h
    | mem _ h =>
      obtain ⟨l,v,k,rfl,hl,rfl,hv,hk,rfl⟩ := h
      change compareBars (allBars p) f (word l v) ∈ _
      rw [comparison_word,ite_eq_left hl]
      exact word_mem _ _ _ _ hl _ ((hm v).mpr hv) _ ((hd _ _).mp hk)
  apply Submodule.span_le.mpr
  rintro _ ⟨l,v,k,rfl,hl,rfl,hv,hk,rfl⟩
  obtain ⟨u,rfl⟩ := hs v
  exact ⟨word l u,word_mem _ _ _ _ hl _ ((hm u).mp hv) _ ((hd _ _).mpr hk),
    (comparison_word _ f l u).trans (ite_eq_left hl)⟩


lemma compare_composite (f : I → Vec p J) (g : J → Vec p K) (h : I → Vec p K)
    (he : ∀ i, ext g (f i) = h i) :
    (compareBars q g).comp (compareBars (allBars p) f) = compareBars q h := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,compare_all]
  change ext _ (ext (liftRight f) x) = ext _ x
  rw [← ext_comp]
  apply extend_congr
  intro z _
  change compareBars q g (word z.1 (f z.2)) = _
  rw [comparison_word,he]
  rfl

lemma transfer_result (hq : quotientLaw M.mul M.comul q)
    (d : I → ℕ) (r : Act p I) (S : Space p I)
    (e : J → ℕ) (s : Act p J) (T : Space p J)
    (k : K → ℕ) (w : Act p K)
    (f : I → Vec p J) (g : J → Vec p K) (h : I → Vec p K)
    (hf : Function.Bijective (ext f)) (hm : ∀ x, ext f x ∈ T ↔ x ∈ S)
    (hd : ∀ n x, homogeneous d n x ↔ homogeneous e n (ext f x))
    (hc : ∀ x, ext s (ext f x) = ext (liftRight f) (ext r x))
    (hv : Valid M (allBars p) d r) (ht : Stable T s)
    (hg : ∀ x ∈ T, Colinear q s w g x) (hg' : ∀ j, homogeneous k (e j) (g j))
    (he : ∀ i, ext g (f i) = h i)
    (ha : Quasi (complex M (allBars p) e T s) (complex M q k ⊤ w) (compareBars q g)) :
    Result M q d r S k w h := by
  have hs : Stable S r := by
    intro x hx a
    rw [← hm,← over_slice,← hc]
    exact ht _ ((hm x).mpr hx) a
  constructor
  · rw [← compare_composite q f g h he]
    refine quasi_comp _ _ _ _ _ ?_ ha
    apply quasi_of_chain_bij _ _ _
      (isComplex_of_valid M _ (all_quotient M) True.intro d S r hv hs) ha.1
    · intro n t x hx
      refine ⟨?_,compare_commutes M _ (all_quotient M) True.intro r s f d S ?_ n t x hx⟩
      · change compareBars _ f x ∈ chains _ _ _ _ _
        rw [← transfer_chains d e S T f hm hd hf.2 n t]
        exact ⟨x,hx,rfl⟩
      · intro v _
        unfold Colinear
        rw [hc]
        simp only [allBars,ite_true]; rfl
    · intro x y hxy
      rw [compare_all,compare_all] at hxy
      exact over_inj f hf.1 hxy
    · intro n t y hy
      change y ∈ chains _ _ _ _ _ at hy
      rw [← transfer_chains d e S T f hm hd hf.2 n t] at hy
      exact hy
  apply respects_products M q hq d r S k w h hv hs
  · intro i
    rw [← he]
    have hh := (hd (d i) (b p i)).mp (SupportedOn.basis rfl)
    rw [ext_b] at hh
    apply SupportedOn.extend (q := fun j => k j = d i)
    intro j hj z hz; exact (hg' j z hz).trans (hh j hj)
  · intro x hx
    have a := hg _ ((hm x).mpr hx)
    unfold Colinear at a ⊢
    rw [hc,← ext_comp (g := g)] at a
    have eq : (fun i => ext g (f i)) = h := funext he
    rw [eq] at a
    rw [← a,← ext_comp (f := liftRight f)]
    apply extend_congr
    intro z _
    by_cases hz : q z.1
    · simp only [hz,ite_true,liftRight,tb,← ext_comp,ext_b]
      simpa only [← ext_comp] using congrArg (ext (fun c => b p (z.1,c))) (he z.2).symm
    simp only [hz,ite_false,liftRight,tb,← ext_comp,ext_b,extNil]

lemma tensor_law (hp : p.Prime) (hq : quotientLaw M.mul M.comul q) (hu : q (one p))
    (d : J → ℕ) (s : Act p J) (hs : Valid M q d s)
    (base : ∀ (L : Type) (e : L → ℕ) (r : Act p L), Valid M q e r →
      Quasi (complex M (allBars p) (ThomCobarChangeSpec.plus deg e) (induced M q r) (regular M))
        (complex M q e ⊤ r) (compareBars q (proj M))) : TensorLaw M q X d s := by
  have hv := diag_valid M q X hp hq hu d s hs
  refine ⟨hv,⟨coefficientIso M q X hp hq s hs.1,fun _ => rfl,
    fun n x => twist_degrees M X hp d n x.val,fun x => twist_colinear M X x.val,
    fun x => tensorEquiv_proj M X hp x.val⟩,?_⟩
  exact transfer_result M q hq _ _ _ _ _ _ _ _ (twist M X) (proj M) (forgetA M)
    (twist_bij M X hp) (twist_mem M q X hp hq s hs.1) (twist_degrees M X hp d)
    (twist_colinear M X) (diag_valid M _ X hp (all_quotient M) True.intro _ _ (regular_valid M d))
    (induced_stable M q _) (proj_colinear M q _) (proj_graded M _) (twist_proj M X)
    (base _ _ _ hv)
end Transport


def BaseChange (M : Model p) (q : B p → Prop) : Prop :=
  ∀ (L : Type) (e : L → ℕ) (r : Act p L), Valid M q e r →
    Quasi (complex M (allBars p) (ThomCobarChangeSpec.plus deg e) (induced M q r) (regular M))
      (complex M q e ⊤ r) (compareBars q (proj M))

theorem assemble (base : ∀ (p : ℕ), p.Prime → ∀ M : Model p, GeneratorLaws M →
    ∀ q, q = E ∨ q = E0 → BaseChange M q) : ThomCobarChangeSpec.change := by
  intro p hp M g
  refine ⟨?_,fun _ => polynomial M hp g⟩
  intro q h
  have hq : quotientLaw M.mul M.comul q := by
    rcases h with rfl|rfl
    · exact M.quotient
    · exact M.further
  have hu : q (one p) := by
    rcases h with rfl|rfl
    · rfl
    · exact un
  have bq := base p hp M g q h
  refine ⟨?_,?_,fun _ _ _ _ => natCompare q⟩
  · intro J d s hs
    exact ⟨⟨bq J d s hs,induced_products M q hq d s⟩,fun _ X =>
      tensor_law M q X hp hq hu d s hs bq⟩
  · intro J d
    exact ⟨trivValid M q hu d,trivial_iff M q⟩


structure Retraction (M : Model p) (q : B p → Prop) where
  R : B p × B p → A p
  graded : ∀ a c, q c → homogeneous deg (deg a + deg c) (R (a,c))
  split : ∀ a, ext R (rho M q (b p a)) = b p a
  natural : ∀ a c, q c → rho M q (R (a,c)) =
    ext (fun w => ten (R (a,w.1)) (b p w.2)) (delta M q c)

lemma right_supp (i : B p) (z : B p × B p)
    (hz : z ∈ (rho M q (b p i)).support) : q z.2 ∧ deg z.1 + deg z.2 = deg i := by
  rw [rho,ext_b,Finsupp.mem_support_iff,Finsupp.filter_apply] at hz
  split at hz
  next h => exact ⟨h,by simpa only [M.degree] using M.graded i z (Finsupp.mem_support_iff.mpr hz)⟩
  contradiction

lemma quotient_supp (i : B p) (z : B p × B p)
    (hz : z ∈ (delta M q i).support) : (q z.1 ∧ q z.2) ∧ deg z.1 + deg z.2 = deg i := by
  rw [delta,project₂,Finsupp.mem_support_iff,Finsupp.filter_apply] at hz
  split at hz
  next h => exact ⟨h,by simpa only [M.degree] using M.graded i z (Finsupp.mem_support_iff.mpr hz)⟩
  contradiction

lemma counit_rho (x : A p) :
    ext (fun z => M.eps z.1 • b p z.2) (rho M q x) = project q x := by
  have e : ext (fun z => M.eps z.1 • b p z.2) (ext M.comul x) = x := by
    rw [← ext_comp]; simp only [M.left,ext_identity]
  conv_rhs => rw [← e]
  simp only [project,rho,mask,← ext_comp,apply_ite (ext _),ext_b,ext_smul,ext_zero,smul_ite,smul_zero]

lemma counit_delta (hq : q (one p)) (i : B p) (hi : q i) :
    ext (fun z => M.eps z.1 • b p z.2) (delta M q i) = b p i := by
  rw [← show project q (b p i) = b p i by rw [project_basis,ite_eq_left hi]]
  rw [← counit_rho M q]
  simp only [rho,delta,project₂,mask,← ext_comp,ext_b,apply_ite (ext _),ext_zero]
  apply extend_congr
  intro z _
  by_cases h : z.1 = one p
  · simp [h,hq]
  simp [M.aug,h]

lemma Retraction.projected (hp : p.Prime) (hu : q (one p)) (T : Retraction M q)
    (a c : B p) (hc : q c) : project q (T.R (a,c)) = M.eps a • b p c := by
  have unit : T.R (one p,one p) = b p (one p) := by
    simpa [rho,M.unital,mask,hu] using T.split (one p)
  have aux (u : B p) (hu' : q u) (d : B p) :
      ext (fun z => M.eps z.1 • b p z.2) (ten (T.R (a,u)) (b p d)) =
      M.eps a • (M.eps u • b p d) := by
    by_cases h : a = one p ∧ u = one p
    · simp [h.1,h.2,unit,M.aug]
    have hne : deg a + deg u ≠ 0 := by
      intro e
      exact h ⟨by by_contra ha; have := connected hp a ha; omega,
        by by_contra ha; have := connected hp u ha; omega⟩
    have e : M.eps a * M.eps u = 0 := by
      by_cases ha : a = one p
      · simp [M.aug,show u ≠ one p from fun k => h ⟨ha,k⟩]
      simp [M.aug,ha]
    rw [smul_smul,e,zero_smul,bt,← ext_comp,← extNil (I := B p) (T.R (a,u))]
    apply extend_congr
    intro i hi
    have hn : i ≠ one p := by
      intro he
      apply hne
      rw [← T.graded a u hu' i hi,he]
      simp [deg,one,ThomComoduleSpec.degreeSum]
    simp [M.aug,hn]
  rw [← counit_rho M q,T.natural a c hc,← ext_comp]
  conv_rhs => rw [← counit_delta M q hu c hc,← extend_scale]
  apply extend_congr
  intro z hz
  exact aux z.1 (quotient_supp M q c z hz).1.1 z.2


namespace ExteriorRetraction
open MilnorCoextensionSpec (change)
lemma expand (x : A p) : ext (fun i => change M (b p i)) x = change M x := by
  simp only [MilnorCoextensionSpec.change,rho,mask,← ext_comp,ext_b,apply_ite (ext _),ext_zero]

def coord (z : B p × B p) := if P z.1 then b p (join z.1 z.2) else 0
def back (_hp : p.Prime) (z : B p × B p) := Function.invFun (change M) (coord z)

lemma inv (hp : p.Prime) (z : B p × B p) : change M (back M hp z) = coord z :=
  Function.rightInverse_invFun (bij M hp).2 _

lemma coord_unpack (a c : B p) (hc : E c) :
    unpack (coord (a,c)) = if P a then b p (a,c) else 0 := by
  by_cases ha : P a
  · have h : pol (join a c) = a := Subtype.ext (Prod.ext rfl ha.symm)
    have k : oddPart (join a c) = c := Subtype.ext (Prod.ext hc.symm rfl)
    simp [unpack,coord,ha,h,k]
  simp [unpack,coord,ha]

lemma graded (hp : p.Prime) (a c : B p) (hc : E c) :
    homogeneous deg (deg a + deg c) (back M hp (a,c)) := by
  have hi : Function.Injective (ext (fun i => change M (b p i))) := by
    rw [funext (expand M)]
    exact (bij M hp).1
  rw [preserve_iff deg deg _ (changeDeg M) hi,expand,inv,coord]
  split
  next ha => exact SupportedOn.basis (degreeJoin a c ha hc)
  simp [homogeneous]

lemma split (hp : p.Prime) (a : B p) :
    ext (back M hp) (rho M E (b p a)) = b p a := by
  apply (bij M hp).1
  rw [← expand M (ext _ _),← ext_comp]
  simp only [expand,inv]
  rfl

lemma unpack_inj : Function.Injective (unpack (p := p)) := by
  have h (x : A p) : ext (fun z => b p (join z.1 z.2)) (unpack x) = x := by
    simp only [unpack,← ext_comp,ext_b,show ∀ i : B p, join (pol i) (oddPart i) = i from
      fun i => Subtype.ext rfl,ext_identity]
  intro x y he
  rw [← h x,he,h]

def F (i : B p) := unpack (change M (b p i))
def G (z : B p × B p) := ten (F M z.1) (b p z.2)
lemma hF (x : A p) : ext (F M) x = unpack (change M x) := by
  rw [← expand M x]
  unfold F unpack
  rw [← ext_comp]

lemma gcolumn (k : B p) (v : Tensor p (B p) (B p)) :
    column k (ext (G M) v) = ext (F M) (column k v) := by
  simp only [column,G,bt,← ext_comp,ext_b,apply_ite (ext _),ext_zero]
  apply extend_congr
  intro z _
  by_cases hz : z.2 = k <;> simp only [hz,ite_true,ite_false,ext_identity,extNil]

lemma g_inj (hp : p.Prime) : Function.Injective (ext (G M)) := by
  intro x y h
  apply (columns x y).mpr
  intro k
  apply (bij M hp).1
  apply unpack_inj
  rw [← hF,← hF,← gcolumn,h,gcolumn]

lemma natural (hp : p.Prime) (a c : B p) (hc : E c) :
    rho M E (back M hp (a,c)) =
    ext (fun w => ten (back M hp (a,w.1)) (b p w.2)) (delta M E c) := by
  apply g_inj M hp
  conv_lhs => unfold G F
  rw [colinear,inv,coord_unpack a c hc,← ext_comp (G M)]
  have e (w : B p × B p) (hw : w ∈ (delta M E c).support) :
      ext (G M) (ten (back M hp (a,w.1)) (b p w.2)) =
        if P a then b p ((a,w.1),w.2) else 0 := by
    have hh : ext (G M) (ten (back M hp (a,w.1)) (b p w.2)) =
        ten (ext (F M) (back M hp (a,w.1))) (b p w.2) := by
      simp only [G,bt,← ext_comp,ext_b]
    rw [hh,hF,inv,coord_unpack _ _ (quotient_supp M E c w hw).1.1]
    split <;> simp [bt]
  rw [extend_congr _ e]
  by_cases ha : P a <;> simp only [ha,ite_true,ite_false,ext_b,ext_zero,extNil,delta]

def retract (hp : p.Prime) : Retraction M E :=
  ⟨back M hp,graded M hp,split M hp,natural M hp⟩
end ExteriorRetraction


namespace FirstRetraction
local notation "u₀" => one p
local notation "v₀" => t p 0
def evenPart (x : A p) := x - liftOdd M (D M x)
def back (z : B p × B p) :=
  if z.2 = u₀ then evenPart M (b p z.1) else liftOdd M (evenPart M (b p z.1))

lemma fixed_even (hf : First M) (g : GeneratorLaws M) (x : A p) :
    fixed M E0 (evenPart M x) := by
  obtain ⟨⟨a,c⟩,⟨ha,hc,e⟩,_⟩ := hf.2.2.2.2.2 x
  change x = a + liftOdd M c at e
  rw [evenPart,e,dAdd,dOfFixed M a ha,dLift M g c hc,zero_add,add_sub_cancel_right]
  exact ha

lemma even_grade (a : B p) : homogeneous deg (deg a) (evenPart M (b p a)) := by
  have he : homogeneous deg (deg a) (liftOdd M (D M (b p a))) := by
    unfold liftOdd D
    rw [← ext_comp]
    apply SupportedOn.extend (q := fun i => deg i = deg a)
    intro z hz
    have h := (right_supp M E0 a z hz).2
    unfold MilnorCoextension.slice
    split
    next e =>
      rw [e] at h
      rw [ext_b]
      intro i hi
      simpa only [M.degree,h] using M.mul_deg z.1 v₀ i hi
    simp [SupportedOn]
  rw [homogeneous_filter,evenPart,Finsupp.filter_sub,(homogeneous_filter _ _ _).mp he]
  simp [mask]

lemma graded (hf : First M) (a c : B p) (hc : E0 c) :
    homogeneous deg (deg a + deg c) (back M (a,c)) := by
  rcases either c hc with rfl|rfl
  · have hu : deg u₀ = 0 := by simp [deg,one,ThomComoduleSpec.degreeSum]
    simpa only [back,ite_true,hu,add_zero] using even_grade M a
  simp only [back,ite_eq_right MilnorCoextension.ne,dv]
  exact hf.2.2.2.1 _ _ (even_grade M a)

lemma split (g : GeneratorLaws M) (a : B p) :
    ext (back M) (rho M E0 (b p a)) = b p a := by
  have e (x : A p) : ext (fun i => evenPart M (b p i)) x = evenPart M x := by
    simp only [evenPart,extDiff,ext_identity,liftOdd,D,rho,mask,← ext_comp,ext_b,
      apply_ite (ext _),ext_zero]
  have h (x : A p) : ext (fun i => liftOdd M (evenPart M (b p i))) x = liftOdd M (evenPart M x) := by
    rw [liftOdd,← e x]
    exact ext_comp _ _ _
  rw [splitR,ext_add,bt,bt,← ext_comp,← ext_comp (x := D M (b p a))]
  simp only [ext_b,back,ite_true,ite_eq_right MilnorCoextension.ne,h]
  have eq : evenPart M (D M (b p a)) = D M (b p a) := by
    rw [evenPart,dOfFixed M _ (dFixed M g _),liftOdd,ext_zero,sub_zero]
  rw [eq,evenPart,sub_add_cancel]

lemma natural (hf : First M) (g : GeneratorLaws M) (a c : B p) (hc : E0 c) :
    rho M E0 (back M (a,c)) =
    ext (fun w => ten (back M (a,w.1)) (b p w.2)) (delta M E0 c) := by
  have h := fixed_even M hf g (b p a)
  rcases either c hc with rfl|rfl
  · simpa only [back,ite_true,delta,M.unital,project₂,mask,ext_b,un,and_self] using
      (show rho M E0 _ = _ from h)
  simpa only [back,ite_true,ite_eq_right MilnorCoextension.ne,delta,primitive M g,
    project₂,mask,ext_add,ext_b,un,vn,and_self] using hf.2.2.2.2.1 _ h

def retract (hf : First M) (g : GeneratorLaws M) : Retraction M E0 :=
  ⟨back M,graded M hf,split M g,natural M hf g⟩
end FirstRetraction


namespace Retraction
variable (T : Retraction M q)
def sectionMap (z : B p × I) := ten (T.R (one p,z.1)) (b p z.2)

lemma section_graded (d : I → ℕ) (s : Act p I) (hs : Valid M q d s)
    (n : ℕ) (x : Vec p I) (hx : homogeneous d n x) :
    homogeneous (ThomCobarChangeSpec.plus deg d) n (ext (sectionMap M q T) (ext s x)) := by
  rw [← ext_comp]
  apply SupportedOn.extend (q := fun z => ThomCobarChangeSpec.plus deg d z = n)
  intro i hi
  apply SupportedOn.extend
  intro z hz
  have hz' : q z.1 := by
    rw [← hs.1 i,Finsupp.mem_support_iff,Finsupp.filter_apply] at hz
    split at hz
    · assumption
    contradiction
  rw [sectionMap,bt]
  apply SupportedOn.extend
  intro a ha
  apply SupportedOn.basis
  have hu : deg (one p) = 0 := by simp [deg,one,ThomComoduleSpec.degreeSum]
  have e := T.graded (one p) z.1 hz' a ha
  rw [hu,zero_add] at e
  exact show deg a + d z.2 = n by rw [e]; exact (hs.2.1 i z hz).trans (hx i hi)

lemma section_induced (s : Act p I) (d : I → ℕ) (hs : Valid M q d s) (i : I) :
    ext (sectionMap M q T) (s i) ∈ induced M q s := by
  change ext (difference M q s) _ = 0
  let F := fun z : B p × B p × I => ten (T.R (one p,z.1)) (b p z.2)
  have h := congrArg (ext F) (hs.2.2.2 i)
  simp only [tb,← ext_comp,ext_b] at h
  unfold difference
  rw [extDiff,sub_eq_zero,← ext_comp,← ext_comp (g := liftRight _)]
  refine Eq.trans ?_ (h.trans ?_)
  · apply extend_congr
    intro z hz
    have he : q z.1 := by
      rw [← hs.1 i,Finsupp.mem_support_iff,Finsupp.filter_apply] at hz
      split at hz
      · assumption
      contradiction
    have e := congrArg (ext (fun w => b p (w.1,w.2,z.2))) (T.natural (one p) z.1 he)
    have rr (v : A p) : rho M q v = ext (fun a => rho M q (b p a)) v := by
      simp only [rho,mask,← ext_comp,ext_b]
    rw [rr] at e
    simpa only [F,restrictedReg,sectionMap,bt,← ext_comp,ext_b] using e
  apply extend_congr
  intro z _
  simp only [F,sectionMap,liftRight,tb,bt,← ext_comp,ext_b]
  rw [extend_swap (fun a c => b p (c,a)) (s z.2) (T.R (one p,z.1))]

lemma section_proj (hp : p.Prime) (hu : q (one p))
    (s : Act p I) (d : I → ℕ) (hs : Valid M q d s) (i : I) :
    ext (proj M) (ext (sectionMap M q T) (s i)) = b p i := by
  rw [← ext_comp,← hs.2.2.1 i]
  apply extend_congr
  intro z hz
  have he : q z.1 := by
    rw [← hs.1 i,Finsupp.mem_support_iff,Finsupp.filter_apply] at hz
    split at hz
    · assumption
    contradiction
  have e := congrArg (ext (fun a => M.eps a • b p z.2)) (projected M q hp hu T (one p) z.1 he)
  have aux (c : B p) :
      (if q c then M.eps c • b p z.2 else 0) = M.eps c • b p z.2 := by
    split
    · rfl
    next h => simp [M.aug,show c ≠ one p from fun k => h (k.symm ▸ hu)]
  simp only [project,mask,← ext_comp,apply_ite (ext _),ext_zero,ext_b,aux,
    show M.eps (one p) = 1 by simp [M.aug],one_smul] at e
  simpa only [sectionMap,bt,← ext_comp,ext_b,proj] using e


include T in
lemma chain_surjective (hp : p.Prime) (hu : q (one p)) (s : Act p I) (d : I → ℕ)
    (hs : Valid M q d s) (n t : ℕ) (x : Vec p (Word p I)) (hx : x ∈ chains q d ⊤ n t) :
    ∃ y ∈ chains (allBars p) (ThomCobarChangeSpec.plus deg d) (induced M q s) n t,
      compareBars q (proj M) y = x := by
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0,Submodule.zero_mem _,map_zero _⟩
  | add a c _ _ ha hc =>
    obtain ⟨u,hu',rfl⟩ := ha
    obtain ⟨v,hv,rfl⟩ := hc
    exact ⟨u+v,Submodule.add_mem _ hu' hv,map_add _ _ _⟩
  | smul a _ _ h =>
    obtain ⟨v,hv,rfl⟩ := h
    exact ⟨a • v,Submodule.smul_mem _ a hv,map_smul _ _ _⟩
  | mem _ h =>
    obtain ⟨l,v,k,rfl,hl,rfl,_,hk,rfl⟩ := h
    have hmem : ext (sectionMap M q T) (ext s v) ∈ induced M q s := by
      rw [← ext_comp]
      exact ext_mem _ _ _ (fun i _ => section_induced M q T s d hs i)
    refine ⟨word l _,word_mem _ _ _ _ (fun _ _ => True.intro) _ hmem _ (section_graded M q T d s hs k v hk),?_⟩
    rw [comparison_word,ite_eq_left hl,← ext_comp (f := s),← ext_comp]
    simp only [section_proj M q T hp hu s d hs,ext_identity]
    rfl
end Retraction

def KernelExact (U : ComplexData p I) (F : Vec p (Word p I) →ₗ[ZMod p] Vec p (Word p J)) :=
  ∀ n t x, x ∈ cycles U n t → F x = 0 →
    match n with
    | 0 => x = 0
    | m+1 => ∃ y ∈ U.C m t, F y = 0 ∧ U.D y = x

lemma quasi_of_kernel (U : ComplexData p I) (V : ComplexData p J)
    (F : Vec p (Word p I) →ₗ[ZMod p] Vec p (Word p J))
    (hu : IsComplex U) (hv : IsComplex V) (hf : ChainMap U V F)
    (hs : ∀ n t y, y ∈ V.C n t → ∃ x ∈ U.C n t, F x = y)
    (hk : KernelExact U F) : Quasi U V F := by
  apply quasi_of_lifting U V F hf hu hv
  · intro n t x hx e
    cases n with
    | zero => exact hk 0 t x hx e
    | succ n =>
      obtain ⟨v,hv',he⟩ := e
      obtain ⟨u,hu',rfl⟩ := hs n t v hv'
      have hd := hu n t u hu'
      have hm : x - U.D u ∈ cycles U (n+1) t :=
        (cycles U (n+1) t).sub_mem hx ⟨hd.1,LinearMap.mem_ker.mpr hd.2⟩
      have he' : F (x - U.D u) = 0 := by rw [map_sub,(hf n t u hu').2,he,sub_self]
      obtain ⟨w,hw,_,ew⟩ := hk (n+1) t _ hm he'
      exact ⟨w+u,Submodule.add_mem _ hw hu',by rw [map_add,ew,sub_add_cancel]⟩
  intro n t y hy
  obtain ⟨x,hx,rfl⟩ := hs n t y hy.1
  have h := hu n t x hx
  have e : F (U.D x) = 0 := (hf n t x hx).2.trans (LinearMap.mem_ker.mp hy.2)
  obtain ⟨v,hv',e',ev⟩ := hk (n+1) t _ ⟨h.1,LinearMap.mem_ker.mpr h.2⟩ e
  refine ⟨x-v,⟨Submodule.sub_mem _ hx hv',LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · rw [map_sub,ev,sub_self]
  rw [map_sub,e',sub_zero,sub_self]
  exact Submodule.zero_mem _


theorem reduction (kernel : ∀ (p : ℕ), p.Prime → ∀ M : Model p, GeneratorLaws M →
    ∀ q, quotientLaw M.mul M.comul q → q (one p) → Retraction M q →
    ∀ (I : Type) (d : I → ℕ) (s : Act p I), Valid M q d s →
      KernelExact (complex M (allBars p) (ThomCobarChangeSpec.plus deg d)
        (induced M q s) (regular M)) (compareBars q (proj M))) :
    ThomCobarChangeSpec.change := by
  apply assemble
  intro p hp M g q h I d s hs
  have hq : quotientLaw M.mul M.comul q := by
    rcases h with rfl|rfl
    · exact M.quotient
    · exact M.further
  have hu : q (one p) := by
    rcases h with rfl|rfl
    · rfl
    · exact un
  obtain ⟨T⟩ : Nonempty (Retraction M q) := by
    rcases h with rfl|rfl
    · exact ⟨ExteriorRetraction.retract M hp⟩
    · exact ⟨FirstRetraction.retract M (MilnorCoextension.cofree p hp M g).2 g⟩
  exact quasi_of_kernel _ _ _ (induced_complex M q d s) (target_complex M q hq hu d s hs)
    (changeMap M q hq hu d s) (Retraction.chain_surjective M q T hp hu s d hs)
    (kernel p hp M g q hq hu T I d s hs)



namespace Resolution
abbrev W (p : ℕ) := Word p (B p)
abbrev V (p : ℕ) := Vec p (W p)
def bad (z : W p) := ¬((∀ a ∈ z.1, q a) ∧ q z.2)
def wtB (z : W p) := (z.1.map deg).sum + deg z.2
def td (i : B p) := tailD M (allBars p) M.comul i
def tdL (x : V p) := Tdiff M (allBars p) M.comul x
def δ (z : W p) := b p (one p :: z.1,z.2) - td M z.2 z.1

def lower (i : B p) : List (B p) → V p
  | [] => 0
  | [a] => -(M.eps i • b p ([],a))
  | a::c::l => -prepend a (lower i (c::l))

def H₀ (z : W p) := lower M z.2 z.1
lemma ext_negate (f : I → Vec p J) (x : Vec p I) : ext (fun i => -f i) x = -ext f x := by
  simpa using extDiff (fun _ => (0 : Vec p J)) f x |>.trans (by rw [extNil,zero_sub])
lemma ext_neg_arg (f : I → Vec p J) (x : Vec p I) : ext f (-x) = -ext f x :=
  map_neg (lin f) _
lemma td_cons (i a : B p) (l : List (B p)) :
    td M i (a::l) = ext (fun w => b p (w.1::w.2::l,i)) (M.comul a) - prepend a (td M i l) := by
  simp [td,tailD,delta,project₂,mask,allBars,ext_identity]

lemma lower_prepend (i a : B p) (l : List (B p)) :
    ext (H₀ M) (prepend a (td M i l)) = -prepend a (ext (H₀ M) (td M i l)) := by
  cases l with
  | nil => simp only [td,tailD,prepend,← ext_comp,ext_b,H₀,lower,ext_neg_arg,ext_negate]
  | cons c l =>
    rw [td_cons]
    simp only [prepend,exsub,← ext_comp,ext_b,H₀,lower,ext_neg_arg,ext_negate,neg_sub_neg,neg_sub]

lemma td_lower (i a : B p) (l : List (B p)) :
    tdL M (lower M i (a::l)) =
    ext (fun w => prepend w.1 (lower M i (w.2::l))) (M.comul a) +
      prepend a (tdL M (lower M i l)) := by
  cases l with
  | nil =>
    simp only [lower,tdL,Tdiff,ext_neg_arg,ext_smul,ext_b,tailD,ext_zero,prepend,
      add_zero,ext_negate,extend_scale]
  | cons c l =>
    simp only [lower,tdL]
    have e (x : V p) : Tdiff M (allBars p) M.comul (-x) = -Tdiff M (allBars p) M.comul x :=
      ext_neg_arg _ _
    have hd : delta M (allBars p) a = M.comul a := by
      simp [delta,project₂,mask,allBars,ext_identity]
    rw [e,T_prepend,hd]
    simp only [prepend,ext_neg_arg,ext_negate]
    abel

lemma lower_td (i : B p) (l : List (B p)) :
    ext (H₀ M) (td M i l) = -b p (l,i) - tdL M (lower M i l) := by
  induction l with
  | nil =>
    have h := congrArg (ext (fun a => b p (([] : List (B p)),a))) (M.right i)
    simp only [td,tailD,← ext_comp,ext_b,H₀,lower,ext_negate,tdL,Tdiff,ext_zero,sub_zero]
    rw [show ext (fun z => M.eps z.2 • b p (([] : List (B p)),z.1)) (M.comul i) = b p (([] : List (B p)),i) by
      simpa only [← ext_comp,ext_smul,ext_b] using h]
  | cons a l ih =>
    rw [td_cons,exsub,lower_prepend,ih,td_lower,← ext_comp]
    simp only [H₀,lower,ext_negate,prepend,exsub,ext_neg_arg,ext_b]
    abel

lemma contraction (hu : q (one p)) (z : W p) (hz : bad q z) :
    ext (H₀ M) (δ M z) = b p z - ext (δ M) (H₀ M z) := by
  have h (v : V p) : ext (δ M) v = prepend (one p) v - tdL M v := extDiff _ _ _
  obtain ⟨l,i⟩ := z
  rw [h,δ,exsub,ext_b,lower_td]
  cases l with
  | nil =>
    have he : i ≠ one p := by rintro rfl; exact hz ⟨by simp,hu⟩
    simp [H₀,lower,he,M.aug,prepend,tdL,Tdiff]
  | cons a l =>
    simp only [H₀,lower]
    abel

def Down (f : W p → V p) := ∀ z, bad q z →
    SupportedOn (fun w => bad q w ∧ w.1.length + 1 = z.1.length ∧ wtB w = wtB z) (f z)

lemma support_sub (r : I → Prop) (x y : Vec p I) (hx : SupportedOn r x) (hy : SupportedOn r y) :
    SupportedOn r (x-y) := by
  intro i hi
  by_cases h : i ∈ x.support
  · exact hx i h
  apply hy
  by_contra hn
  rw [Finsupp.mem_support_iff,Finsupp.sub_apply,Finsupp.notMem_support_iff.mp h,
    Finsupp.notMem_support_iff.mp hn,sub_self] at hi
  contradiction

lemma support_neg (r : I → Prop) (x : Vec p I) (hx : SupportedOn r x) :
    SupportedOn r (-x) := by
  simpa only [zero_sub] using support_sub r 0 x (by simp [SupportedOn]) hx

lemma lower_support (hu : q (one p)) (i : B p) (l : List (B p)) :
    SupportedOn (fun w => (bad q (l,i) → bad q w) ∧ w.1.length + 1 = l.length ∧
      wtB w = wtB (l,i)) (lower M i l) := by
  induction l with
  | nil => simp [lower,SupportedOn]
  | cons a l ih =>
    cases l with
    | nil =>
      by_cases he : i = one p
      · rw [lower]
        apply support_neg
        apply SupportedOn.scale
        apply SupportedOn.basis
        have hd : deg i = 0 := by simp [he,deg,one,ThomComoduleSpec.degreeSum]
        refine ⟨?_,rfl,by simp [wtB,hd]⟩
        intro h hn
        exact h ⟨List.forall_mem_singleton.mpr hn.2, by
          exact he.symm ▸ hu⟩
      simp [lower,M.aug,he,SupportedOn]
    | cons c l =>
      rw [lower]
      apply support_neg
      apply SupportedOn.extend
      intro w hw
      obtain ⟨hb,hn,hd⟩ := ih w hw
      apply SupportedOn.basis
      refine ⟨?_,by simp only [List.length_cons,hn],?_⟩
      · intro h e
        have h' : bad q (c::l,i) := fun g =>
          h ⟨List.forall_mem_cons.mpr ⟨(List.forall_mem_cons.mp e.1).1,g.1⟩,g.2⟩
        exact hb h' ⟨(List.forall_mem_cons.mp e.1).2,e.2⟩
      · simp only [wtB,List.map_cons,List.sum_cons,Nat.add_assoc] at hd ⊢
        rw [hd]

lemma lower_down (hu : q (one p)) : Down q (H₀ M) := by
  intro z hz w hw
  obtain ⟨h,h'⟩ := lower_support M q hu z.2 z.1 w hw
  exact ⟨h hz,h'⟩

lemma split_good (hq : quotientLaw M.mul M.comul q) (i : B p) (z : B p × B p)
    (hz : z ∈ (M.comul i).support) (h : q z.1) (k : q z.2) : q i := by
  by_contra hi
  have e : project₂ q (M.comul i) = 0 := by
    rw [hq.2,project_basis,ite_eq_right hi,ext_zero,project₂,Finsupp.filter_zero]
  have a := DFunLike.congr_fun e z
  simp [project₂,h,k,Finsupp.mem_support_iff.mp hz] at a

lemma td_support (hq : quotientLaw M.mul M.comul q) (i : B p) (l : List (B p)) :
    SupportedOn (fun w => (bad q (l,i) → bad q w) ∧ w.1.length = l.length+1 ∧
      wtB w = wtB (l,i)) (td M i l) := by
  induction l with
  | nil =>
    rw [td,tailD]
    apply SupportedOn.extend
    intro z hz
    apply SupportedOn.basis
    have e := M.graded i z hz
    simp only [M.degree] at e
    refine ⟨?_,rfl,by simp [wtB,e]⟩
    intro h k
    exact h ⟨by simp,split_good M q hq i z hz (List.forall_mem_singleton.mp k.1) k.2⟩
  | cons a l ih =>
    rw [td_cons]
    apply support_sub
    · apply SupportedOn.extend
      intro z hz
      apply SupportedOn.basis
      have e := M.graded a z hz
      simp only [M.degree] at e
      refine ⟨?_,rfl,by simp only [wtB,List.map_cons,List.sum_cons,← Nat.add_assoc,e]⟩
      intro h k
      obtain ⟨h₁,h₂⟩ := k
      simp only [List.forall_mem_cons] at h₁
      exact h ⟨List.forall_mem_cons.mpr ⟨split_good M q hq a z hz h₁.1 h₁.2.1,h₁.2.2⟩,h₂⟩
    · apply SupportedOn.extend
      intro z hz
      obtain ⟨hb,hn,hd⟩ := ih z hz
      apply SupportedOn.basis
      refine ⟨?_,by simp only [List.length_cons,hn],?_⟩
      · intro h e
        have h' : bad q (l,i) := fun g =>
          h ⟨List.forall_mem_cons.mpr ⟨(List.forall_mem_cons.mp e.1).1,g.1⟩,g.2⟩
        exact hb h' ⟨(List.forall_mem_cons.mp e.1).2,e.2⟩
      · simp only [wtB,List.map_cons,List.sum_cons,Nat.add_assoc] at hd ⊢
        rw [hd]

lemma up (hq : quotientLaw M.mul M.comul q) (z : W p) (hz : bad q z) :
    SupportedOn (fun w => bad q w ∧ w.1.length = z.1.length+1 ∧ wtB w = wtB z) (δ M z) := by
  apply support_sub
  · apply SupportedOn.basis
    have hu : deg (one p) = 0 := by simp [deg,one,ThomComoduleSpec.degreeSum]
    exact ⟨fun h => hz ⟨(List.forall_mem_cons.mp h.1).2,h.2⟩,rfl,by simp [wtB,hu]⟩
  intro w hw
  obtain ⟨h,h'⟩ := td_support M q hq z.2 z.1 w hw
  exact ⟨h hz,h'⟩


def right (z : W p) :=
  ext (fun v => b p ((z.1,v.1),v.2)) (rho M q (b p z.2))
def liftL (f : I → Vec p J) (z : I × K) := ten (f z.1) (b p z.2)
def Equivariant (f : W p → V p) : Prop :=
  ∀ z, ext (right M q) (f z) = ext (liftL f) (right M q z)

lemma lifted (f : I → Vec p J) (x : Vec p I) (k : K) :
    ext (liftL f) (ten x (b p k)) = ten (ext f x) (b p k) := by
  simp only [liftL,bt,← ext_comp,ext_b]

lemma prepend_right (a : B p) (x : V p) :
    ext (right M q) (prepend a x) =
      ext (fun z => b p ((a::z.1.1,z.1.2),z.2)) (ext (right M q) x) := by
  simp only [right,prepend,← ext_comp,ext_b]

lemma td_right (i : B p) (l : List (B p)) :
    ext (right M q) (td M i l) =
      ext (fun z => ten (td M z.1 l) (b p z.2)) (rho M q (b p i)) := by
  induction l with
  | nil =>
    have h := congrArg (ext (fun z => b p (([z.1],z.2.1),z.2.2))) (mixed M q (b p i))
    simpa only [right,td,tailD,tb,bt,← ext_comp,ext_b] using h.symm
  | cons a l ih =>
    rw [td_cons,exsub,prepend_right,ih]
    simp only [td_cons,right,bt,← ext_comp,ext_b,exsub,extDiff,prepend]
    rw [extend_swap (fun w z => b p ((w.1::w.2::l,z.1),z.2)) (M.comul a) (rho M q (b p i))]

lemma δ_equivariant : Equivariant M q (δ M) := by
  rintro ⟨l,i⟩
  rw [δ,exsub,ext_b,td_right]
  simp only [liftL,right,δ,bt,← ext_comp,ext_b,exsub,extDiff]

lemma δ_sq (x : V p) : ext (δ M) (ext (δ M) x) = 0 := by
  apply cobar_square M _ (all_quotient M) True.intro M.comul
  intro i
  simpa only [delta,project₂,mask,allBars,and_self,ite_true,ext_identity] using M.assoc i


lemma right_assoc (hq : quotientLaw M.mul M.comul q) (z : W p)
    (f : W p → B p → B p → Vec p I) :
    ext (fun w => ext (fun v => f v.1 v.2 w.2) (right M q w.1)) (right M q z) =
    ext (fun w => ext (fun v => f w.1 v.1 v.2) (delta M q w.2)) (right M q z) := by
  simpa only [right,delta,← ext_comp,ext_b] using
    restricted M q hq (b p z.2) (fun a c d => f (z.1,a) c d)

lemma right_structure (hq : quotientLaw M.mul M.comul q) (z : W p) :
    SupportedOn (fun w => q w.2 ∧ w.1.1.length = z.1.length ∧
      wtB w.1 + deg w.2 = wtB z ∧ (bad q z → bad q w.1)) (right M q z) := by
  -- The last property uses the quotient coproduct.
  apply SupportedOn.extend
  intro w hw
  obtain ⟨h,hd⟩ := right_supp M q z.2 w hw
  apply SupportedOn.basis
  refine ⟨h,rfl,by simp only [wtB,Nat.add_assoc,hd],?_⟩
  intro he hn
  have h' : w ∈ (M.comul z.2).support := by
    rw [rho,ext_b,Finsupp.mem_support_iff,Finsupp.filter_apply,ite_eq_left h] at hw
    exact Finsupp.mem_support_iff.mpr hw
  exact he ⟨hn.1,split_good M q hq z.2 w h' hn.2 h⟩

lemma liftL_comp (f : I → Vec p J) (g : J → Vec p K) (x : Tensor p I L) :
    ext (liftL g) (ext (liftL f) x) = ext (liftL (fun i => ext g (f i))) x := by
  rw [← ext_comp]
  apply extend_congr
  intro z _
  exact lifted _ _ _

lemma liftL_sub (f g : I → Vec p J) (x : Tensor p I K) :
    ext (liftL (fun i => f i - g i)) x = ext (liftL f) x - ext (liftL g) x := by
  unfold liftL
  simp only [bt,exsub,extDiff]

lemma equiv_vec (f : W p → V p) (h : Equivariant M q f) (x : V p) :
    ext (right M q) (ext f x) = ext (liftL f) (ext (right M q) x) := by
  rw [← ext_comp,← ext_comp (g := liftL f)]
  exact extend_congr x (fun z _ => h z)

variable (T : Retraction M q)
def retract (z : W p × B p) := word z.1.1 (T.R (z.1.2,z.2))
def avg (f : W p → V p) (z : W p) :=
  ext (retract M q T) (ext (liftL f) (right M q z))

lemma retract_right (z : W p) : ext (retract M q T) (right M q z) = b p z := by
  have h := congrArg (ext (fun i => b p (z.1,i))) (T.split z.2)
  simpa only [right,retract,word,tb,← ext_comp,ext_b,Prod.mk.eta] using! h

lemma right_retract (z : W p) (c : B p) (hc : q c) :
    ext (right M q) (retract M q T (z,c)) =
      ext (fun w => ten (retract M q T (z,w.1)) (b p w.2)) (delta M q c) := by
  have h := congrArg (ext (fun w => b p ((z.1,w.1),w.2))) (T.natural z.2 c hc)
  have rr (x : A p) : rho M q x = ext (fun i => rho M q (b p i)) x := by
    simp only [rho,mask,← ext_comp,ext_b]
  rw [rr] at h
  simpa only [right,retract,word,tb,bt,← ext_comp,ext_b] using h

lemma avg_eqv (hq : quotientLaw M.mul M.comul q) (f : W p → V p) :
    Equivariant M q (avg M q T f) := by
  let G := fun (x : V p) (c d : B p) =>
    ten (ext (retract M q T) (ten x (b p c))) (b p d)
  have act (c : B p) (hc : q c) (x : V p) :
      ext (right M q) (ext (retract M q T) (ten x (b p c))) =
        ext (fun v => G x v.1 v.2) (delta M q c) := by
    simp only [G,bt,← ext_comp,ext_b]
    rw [extend_swap (fun v z => ext (fun i => b p (i,v.2)) (retract M q T (z,v.1)))
      (delta M q c) x]
    apply extend_congr
    intro z _
    simpa only [bt] using right_retract M q T z c hc
  intro z
  rw [avg,← ext_comp (g := retract M q T),← ext_comp (g := right M q)]
  refine Eq.trans ?_ ((right_assoc M q hq z (fun v c d => G (f v) c d)).symm.trans ?_)
  · apply extend_congr
    intro w hw
    exact act _ (right_structure M q hq z w hw).1 _
  unfold liftL avg
  simp only [G,liftL,bt,← ext_comp,ext_b]


lemma avg_down (hp : p.Prime) (hq : quotientLaw M.mul M.comul q) (hu : q (one p))
    (f : W p → V p) (hf : Down q f) : Down q (avg M q T f) := by
  intro z hz
  rw [avg,← ext_comp]
  apply SupportedOn.extend
  intro w hw
  obtain ⟨hc,hl,hd,hb⟩ := right_structure M q hq z w hw
  rw [liftL,bt,← ext_comp]
  apply SupportedOn.extend
  intro y hy
  obtain ⟨hyb,hyl,hyd⟩ := hf w.1 (hb hz) y hy
  rw [ext_b,retract,word,tb]
  apply SupportedOn.extend
  intro i hi
  apply SupportedOn.basis
  refine ⟨?_,hyl.trans hl,?_⟩
  · intro e
    have he := T.projected M q hp hu y.2 w.2 hc
    have hne : y.2 ≠ one p := fun g => hyb ⟨e.1,g.symm ▸ hu⟩
    have eq := DFunLike.congr_fun he i
    simp only [project,Finsupp.filter_apply,ite_eq_left e.2,M.aug,ite_eq_right hne,
      zero_smul,Finsupp.zero_apply] at eq
    exact Finsupp.mem_support_iff.mp hi eq
  · change (y.1.map deg).sum + deg i = wtB z
    rw [T.graded _ _ hc _ hi,← Nat.add_assoc]
    exact (congrArg (· + deg w.2) hyd).trans hd

def resid (f : W p → V p) (z : W p) := b p z - ext (δ M) (f z)

lemma resid_apply (f : W p → V p) (x : V p) :
    ext (resid M f) x = x - ext (δ M) (ext f x) := by
  unfold resid
  rw [extDiff,ext_identity,ext_comp]

lemma resid_equivariant (f : W p → V p) (hf : Equivariant M q f) :
    Equivariant M q (resid M f) := by
  intro z
  unfold resid
  rw [liftL_sub,exsub,ext_b,equiv_vec M q _ (δ_equivariant M q),hf,liftL_comp]
  have he : liftL (b p (I := W p)) (K := B p) = b p := by
    funext w; simp [liftL]
  rw [he,ext_identity]

def step (f : W p → V p) (z : W p) := ext (resid M f) (H₀ M z)

lemma step_down (hq : quotientLaw M.mul M.comul q) (hu : q (one p))
    (f : W p → V p) (hf : Down q f) : Down q (step M f) := by
  intro z hz
  rw [step,resid_apply,← ext_comp]
  apply support_sub
  · exact lower_down M q hu z hz
  apply SupportedOn.extend
  intro y hy
  obtain ⟨hb,hl,hd⟩ := lower_down M q hu z hz y hy
  apply SupportedOn.extend
  intro w hw
  obtain ⟨hb',hl',hd'⟩ := hf y hb w hw
  intro a ha
  obtain ⟨b',l',d'⟩ := up M q hq w hb' a ha
  exact ⟨b',by omega,d'.trans (hd'.trans hd)⟩

lemma avg_comparison (hq : quotientLaw M.mul M.comul q) (n : ℕ)
    (f g : W p → V p) (hg : Equivariant M q g)
    (h : ∀ z, bad q z → z.1.length = n → ext f (δ M z) = g z)
    (z : W p) (hz : bad q z) (hl : z.1.length = n) :
    ext (avg M q T f) (δ M z) = g z := by
  have eq (x : V p) : ext (avg M q T f) x =
      ext (retract M q T) (ext (liftL f) (ext (right M q) x)) := by
    unfold avg; simp only [← ext_comp]
  rw [eq,δ_equivariant M q z,liftL_comp]
  have e : ext (liftL (fun i => ext f (δ M i))) (right M q z) = ext (liftL g) (right M q z) := by
    apply extend_congr
    intro w hw
    obtain ⟨_,ha,_,hb⟩ := right_structure M q hq z w hw
    rw [liftL,h w.1 (hb hz) (ha.trans hl)]; rfl
  rw [e,← hg z,← ext_comp]
  simp only [retract_right,ext_identity]


include T in
lemma homotopy (hp : p.Prime) (hq : quotientLaw M.mul M.comul q) (hu : q (one p)) (n : ℕ) :
    ∃ f g : W p → V p, Equivariant M q f ∧ Down q f ∧ Equivariant M q g ∧ Down q g ∧
      ∀ z, bad q z → z.1.length = n → ext g (δ M z) = resid M f z := by
  suffices h : ∃ f : W p → V p, Equivariant M q f ∧ Down q f ∧
      ∀ z, bad q z → z.1.length = n → ext (resid M f) (ext (δ M) (H₀ M z)) = 0 by
    obtain ⟨f,he,hd,hf⟩ := h
    refine ⟨f,avg M q T (step M f),he,hd,avg_eqv M q T hq _,
      avg_down M q T hp hq hu _ (step_down M q hq hu f hd),?_⟩
    apply avg_comparison M q T hq n _ _ (resid_equivariant M q f he)
    intro z hz hl
    unfold step
    rw [ext_comp,contraction M q hu z hz,exsub,hf z hz hl,sub_zero,ext_b]
  induction n with
  | zero =>
    refine ⟨fun _ => 0,?_,?_,?_⟩
    · intro z; unfold liftL; simp [bt,extNil]
    · intro z hz; simp [SupportedOn]
    · rintro ⟨l,i⟩ _ h
      have e : l = [] := List.length_eq_zero_iff.mp h
      simp [H₀,e,lower]
  | succ n ih =>
    obtain ⟨f,he,hd,hf⟩ := ih
    let g := avg M q T (step M f)
    have eq : ∀ z, bad q z → z.1.length = n → ext g (δ M z) = resid M f z := by
      apply avg_comparison M q T hq n _ _ (resid_equivariant M q f he)
      intro z hz hl
      unfold step
      rw [ext_comp,contraction M q hu z hz,exsub,hf z hz hl,sub_zero,ext_b]
    refine ⟨g,avg_eqv M q T hq _,avg_down M q T hp hq hu _ (step_down M q hq hu f hd),?_⟩
    intro z hz hl
    have e : ext g (ext (δ M) (H₀ M z)) = ext (resid M f) (H₀ M z) := by
      rw [← ext_comp]
      apply extend_congr
      intro w hw
      obtain ⟨h,l,_⟩ := lower_down M q hu z hz w hw
      exact eq w h (by omega)
    rw [resid_apply,e,resid_apply,exsub,δ_sq,sub_zero,sub_self]


abbrev Co (p : ℕ) (I : Type) := Word p (B p × I)
def base (z : Co p I) : W p := (z.1,z.2.1)
def put (j : I) (w : W p) := b p (w.1,w.2,j)
def action (f : W p → V p) (z : Co p I) := ext (put z.2.2) (f (base z))
def applyW (f : W p → V p) (x : Vec p (Co p I)) := ext (action f) x

lemma act_comp (f g : W p → V p) (x : Vec p (Co p I)) :
    applyW g (applyW f x) = applyW (fun z => ext g (f z)) x := by
  unfold applyW action put base
  simp only [← ext_comp,ext_b,Prod.mk.eta]

lemma act_resid (f : W p → V p) (x : Vec p (Co p I)) :
    applyW (resid M f) x = x - applyW (δ M) (applyW f x) := by
  rw [act_comp]
  unfold applyW action resid put base
  simp only [exsub,ext_b,extDiff,Prod.mk.eta,ext_identity]

lemma td_regular (i : B p) (j : I) (l : List (B p)) :
    ext (put j) (td M i l) = tailD M (allBars p) (regular M) (i,j) l := by
  induction l with
  | nil => simp only [td,tailD,regular,put,← ext_comp,ext_b]
  | cons a l ih =>
    have h (v : V p) : ext (put j) (prepend a v) = prepend a (ext (put j) v) := by
      simp only [put,prepend,← ext_comp,ext_b]
    rw [td,tailD,tailD,exsub,h]
    unfold td at ih
    rw [ih]
    simp only [put,← ext_comp,ext_b]

lemma act_delta (x : Vec p (Co p I)) :
    applyW (δ M) x = cobar M (allBars p) (regular M) x := by
  change ext _ x = ext _ x
  apply extend_congr
  rintro ⟨l,i,j⟩ _
  simp only [action,δ,base,exsub,ext_b,td_regular,put]

def balanced (s : Act p I) (x : Vec p (Co p I)) :=
  ext (liftRight (difference M q s)) x = 0

lemma balanced_eq (s : Act p I) (x : Vec p (Co p I)) :
    balanced M q s x ↔ ext (liftRight (restrictedReg M q)) x =
      ext (liftRight (liftRight s)) x := by
  unfold balanced difference liftRight
  simp only [tb,exsub,extDiff,sub_eq_zero]

lemma act_reg (f : W p → V p) (hf : Equivariant M q f) (x : Vec p (Co p I)) :
    ext (liftRight (restrictedReg M q)) (applyW f x) =
    applyW f (ext (liftRight (restrictedReg M q)) x) := by
  unfold applyW
  rw [← ext_comp,← ext_comp (g := action f)]
  apply extend_congr
  rintro ⟨l,i,j⟩ _
  have h := congrArg (ext (fun w => b p (w.1.1,w.1.2,w.2,j))) (hf (l,i))
  simpa only [right,action,put,base,liftRight,restrictedReg,tb,liftL,bt,← ext_comp,ext_b,
    Prod.mk.eta] using! h

lemma act_coeff (f : W p → V p) (s : I → Vec p J) (x : Vec p (Co p I)) :
    ext (liftRight (liftRight s)) (applyW f x) =
    applyW f (ext (liftRight (liftRight s)) x) := by
  unfold applyW action put base liftRight
  simp only [tb,← ext_comp,ext_b]
  apply extend_congr
  intro z _
  rw [extend_swap (fun (w : W p) (j : J) => b p (w.1,w.2,j)) (f (z.1,z.2.1)) (s z.2.2)]

lemma act_balanced (f : W p → V p) (hf : Equivariant M q f) (s : Act p I)
    (x : Vec p (Co p I)) (hx : balanced M q s x) :
    balanced M q s (applyW f x) := by
  rw [balanced_eq,act_reg M q f hf,act_coeff,(balanced_eq M q s x).mp hx]


def region (d : I → ℕ) (n t : ℕ) (z : Co p I) :=
  (base z).1.length = n ∧ wtB (base z) + d z.2.2 = t

def domain (s : Act p I) (d : I → ℕ) (n t : ℕ) :=
  chains (allBars p) (ThomCobarChangeSpec.plus deg d) (induced M q s) n t

lemma domain_iff (s : Act p I) (d : I → ℕ) (n t : ℕ) (x : Vec p (Co p I)) :
    x ∈ domain M q s d n t ↔ balanced M q s x ∧ SupportedOn (region d n t) x := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | zero => simp [balanced,SupportedOn]
    | add a c _ _ ha hc =>
      refine ⟨by rw [balanced,ext_add,ha.1,hc.1,zero_add],?_⟩
      intro z hz
      rcases Finset.mem_union.mp (Finsupp.support_add hz) with h|h
      · exact ha.2 z h
      · exact hc.2 z h
    | smul a _ _ h =>
      exact ⟨by rw [balanced,ext_smul,h.1,smul_zero],SupportedOn.scale _ h.2⟩
    | mem _ h =>
      obtain ⟨l,v,k,rfl,hl,rfl,hv,hk,rfl⟩ := h
      constructor
      · change ext (difference M q s) v = 0 at hv
        simp only [balanced,tb,liftRight,← ext_comp,ext_b]
        have he := congrArg (ext (fun z => b p (l,z))) hv
        simpa only [← ext_comp,ext_zero] using he
      rw [tb]
      apply SupportedOn.extend
      intro z hz
      apply SupportedOn.basis
      refine ⟨rfl,?_⟩
      change (l.map deg).sum + deg z.1 + d z.2 = _
      rw [Nat.add_assoc,← hk z hz]; rfl
  rintro ⟨hb,hx⟩
  rw [slice_sum x]
  apply Submodule.sum_mem
  intro l hl
  obtain ⟨⟨w,z⟩,hz,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨he,ht⟩ := hx (w,z) hz
  change w.length = n at he
  have h := (over_zero _ _).mp hb w
  have hv : ThomCobarChangeSpec.slice w x ∈ induced M q s := h
  have hk : homogeneous (ThomCobarChangeSpec.plus deg d) (deg z.1 + d z.2)
      (ThomCobarChangeSpec.slice w x) := by
    intro j hj
    rw [Finsupp.mem_support_iff,slice_apply,← Finsupp.mem_support_iff] at hj
    have e := (hx (w,j) hj).2.trans ht.symm
    simp only [wtB,base,Nat.add_assoc,Nat.add_left_cancel_iff] at e
    exact e
  simp only [wtB,base,Nat.add_assoc] at ht
  rw [← he,← ht]
  exact word_mem _ _ _ w (fun _ _ => True.intro) _ hv _ hk


lemma induced_cut (s : Act p I) (v : Tensor p (B p) I) (hv : v ∈ induced M q s) :
    ext (cut q) v = ext s (ext (proj M) v) := by
  have h := proj_colinear M q s v hv
  rw [← h]
  simp only [regular,proj,tb,← ext_comp,ext_b,ext_smul]
  apply extend_congr
  intro z _
  have he := congrArg (ext (fun a => if q a then b p (a,z.2) else 0)) (M.right z.1)
  simpa only [cut,← ext_comp,ext_b,ext_smul,smul_ite,smul_zero] using he.symm

lemma mask_compare (s : Act p I) (d : I → ℕ) (n t : ℕ) (x : Vec p (Co p I))
    (hx : x ∈ domain M q s d n t) :
    compareBars q (cut q) x = ext (liftRight s) (compareBars q (proj M) x) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a c _ _ ha hc => rw [map_add,map_add,ext_add,ha,hc]
  | smul a _ _ h => rw [map_smul,map_smul,ext_smul,h]
  | mem _ h =>
    obtain ⟨l,v,k,_,_,_,hv,_,rfl⟩ := h
    change compareBars q (cut q) (word l v) = ext _ (compareBars q (proj M) (word l v))
    rw [comparison_word,comparison_word,induced_cut M q s v hv]
    split
    · simp only [word,tb,liftRight,← ext_comp,ext_b]
    rw [ext_zero]

lemma bad_of_kernel (s : Act p I) (d : I → ℕ) (n t : ℕ) (x : Vec p (Co p I))
    (hx : x ∈ domain M q s d n t) (he : compareBars q (proj M) x = 0) :
    SupportedOn (fun z => bad q (base z)) x := by
  have h := mask_compare M q s d n t x hx
  rw [he,ext_zero] at h
  let good := fun z : Co p I => (∀ a ∈ z.1, q a) ∧ q z.2.1
  have eq : x.filter good = compareBars q (cut q) x := by
    rw [mask]
    change ext _ x = ext _ x
    apply extend_congr
    intro z _
    unfold good cut
    split_ifs <;> (try simp only [tb,ext_zero,Prod.mk.eta,ext_b]) <;> tauto
  intro z hz hgood
  have e := DFunLike.congr_fun (eq.trans h) z
  rw [Finsupp.filter_apply,ite_eq_left (show good z from hgood)] at e
  exact Finsupp.mem_support_iff.mp hz e

lemma kernel_of_bad (hu : q (one p)) (x : Vec p (Co p I))
    (h : SupportedOn (fun z => bad q (base z)) x) :
    compareBars q (proj M) x = 0 := by
  change ext _ _ = _
  refine Eq.trans ?_ (extNil (J := Word p I) x)
  apply extend_congr
  intro z hz
  split
  next he =>
    have hn : z.2.1 ≠ one p := fun e => h z hz ⟨he,show q z.2.1 from e.symm ▸ hu⟩
    simp [proj,M.aug,hn,tb]
  rfl


lemma down_action (d : I → ℕ) (n t : ℕ) (x : Vec p (Co p I))
    (hb : SupportedOn (fun z => bad q (base z)) x)
    (hx : SupportedOn (region d n t) x)
    (f : W p → V p) (hf : Down q f) :
    SupportedOn (fun z => bad q (base z) ∧ (base z).1.length + 1 = n ∧
      wtB (base z) + d z.2.2 = t) (applyW f x) := by
  apply SupportedOn.extend
  intro z hz
  obtain ⟨hl,hd⟩ := hx z hz
  apply SupportedOn.extend
  intro w hw
  obtain ⟨h,h',e⟩ := hf _ (hb z hz) w hw
  apply SupportedOn.basis
  exact ⟨h,h'.trans hl,(congrArg (· + d z.2.2) e).trans hd⟩

include T in
lemma exact_kernel (hp : p.Prime) (hq : quotientLaw M.mul M.comul q) (hu : q (one p))
    (d : I → ℕ) (s : Act p I) :
    KernelExact (complex M (allBars p) (ThomCobarChangeSpec.plus deg d)
        (induced M q s) (regular M)) (compareBars q (proj M)) := by
  intro n t x hx he
  have hm : x ∈ domain M q s d n t := hx.1
  obtain ⟨hbal,hr⟩ := (domain_iff M q s d n t x).mp hm
  have hb := bad_of_kernel M q s d n t x hm he
  obtain ⟨f,g,hf,hdown,_,_,h⟩ := homotopy M q T hp hq hu n
  have hz : applyW (δ M) x = 0 := by
    rw [act_delta]
    exact LinearMap.mem_ker.mp hx.2
  have eq : applyW g (applyW (δ M) x) = applyW (resid M f) x := by
    rw [act_comp]
    apply extend_congr
    intro z hz'
    rw [action,h _ (hb z hz') (hr z hz').1]; rfl
  rw [hz,applyW,ext_zero,act_resid,eq_comm,sub_eq_zero,act_delta] at eq
  have hd := down_action q d n t x hb hr f hdown
  cases n with
  | zero =>
    have ha : applyW f x = 0 := by
      ext z
      exact Finsupp.notMem_support_iff.mp fun h' => Nat.succ_ne_zero _ (hd z h').2.1
    rw [ha,map_zero] at eq
    exact eq
  | succ n =>
    refine ⟨applyW f x,?_,kernel_of_bad M q hu _ (fun z h' => (hd z h').1),eq.symm⟩
    apply (domain_iff M q s d n t _).mpr
    refine ⟨act_balanced M q f hf s x hbal,?_⟩
    intro z hz'
    exact ⟨Nat.succ.inj (hd z hz').2.1,(hd z hz').2.2⟩
end Resolution

theorem change : ThomCobarChangeSpec.change := by
  apply reduction
  intro p hp M _ q hq hu T I d s _
  exact Resolution.exact_kernel M q T hp hq hu d s

end IndexGeometry.TOP05.ThomCobarChange

