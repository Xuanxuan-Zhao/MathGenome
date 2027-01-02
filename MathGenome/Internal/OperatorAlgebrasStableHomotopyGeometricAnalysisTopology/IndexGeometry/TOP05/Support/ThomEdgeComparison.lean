import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomEdgeComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomCobarChange
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomStableCoaction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomIntegralTarget

noncomputable section
namespace IndexGeometry.TOP05.ThomEdgeComparison
open MilnorGradedModelSpec MilnorCoextensionSpec ThomCobarChangeSpec
open MilnorGradedModel MilnorGradedModel.Linear MilnorCoextension ThomCobarChange
open ThomStableCoactionSpec (includeP variableExp mono pExp)
open ThomComoduleSpec (Poly special augmentation solve first)
open ThomEdgeComparisonSpec
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} (M : Model p) (hp : p.Prime) (g : GeneratorLaws M)
attribute [local simp] ext_b ext_zero ext_add ext_smul ten_basis
local notation "u" => one p
local notation "v₀" => t p 0
local notation "tr" => ThomCobarChangeSpec.trivial p

lemma fixedE0 (a : B p) (ha : P a) : fixed M E0 (b p a) := by
  have e := polyFixed M a ha
  unfold fixed rho at *
  rw [← show ((ext M.comul (b p a)).filter (fun z => E z.2)).filter
      (fun z => E0 z.2) = (ext M.comul (b p a)).filter (fun z => E0 z.2) by
        ext z; by_cases h : E0 z.2
        · simp [h,h.1]
        simp [h],e,ten_basis,mask,ext_b,ite_eq_left un]

lemma complementCoact (L : Comodule M.toCoalgebra Exp) (h : ThomStableCoactionSpec.regular M L)
    (m : Exp) (hm : ∀ i, special p i → m i = 0) : L.coact m = b p (u,m) := by
  induction m using Finsupp.induction with
  | zero => exact h.2.1
  | @single_add i n m hi hn ih =>
    have hn' : ¬special p i := by
      intro e
      have := hm i e
      simp [Finsupp.notMem_support_iff.mp hi,hn] at this
    have hmi : ∀ j, special p j → m j = 0 := by
      intro j hj
      simpa [Finsupp.single_eq_of_ne (show j ≠ i by rintro rfl; contradiction)] using hm j hj
    have sn : L.coact (Finsupp.single i n) = b p (u,Finsupp.single i n) := by
      clear hm hn
      induction n with
      | zero => simpa using h.2.1
      | succ n ih =>
        rw [Finsupp.single_add,h.2.2.1,ih,show Finsupp.single i 1 = variableExp i from rfl,h.2.2.2.1 i hn']
        simp [ThomStableCoactionSpec.tensorMul,M.unit]
    rw [h.2.2.1,sn,ih hmi]
    simp [ThomStableCoactionSpec.tensorMul,M.unit]

include hp g in
lemma modelProof (L : Comodule M.toCoalgebra Exp) (h : ThomStableCoactionSpec.regular M L) :
    models M L := by
  obtain ⟨ch,polynomial'⟩ := ThomCobarChange.change p hp M g
  have a := ch E (.inl rfl)
  have c := ch E0 (.inr rfl)
  refine ⟨polynomial' _,⟨ThomStableCoaction.factors_injective hp,
    ThomStableCoaction.factors_surjective p⟩,?_,
    (a.1 _ cd tr (a.2.1 _ cd).1).1,(c.1 _ L.deg tr (c.2.1 _ L.deg).1).1,?_,?_⟩
  · rintro ⟨x,m⟩ hx
    change P x at hx
    refine ⟨?_,?_,?_⟩
    · simp only [merge,h.1,ThomHomology.add_weight,mul_add,
        ThomStableCoaction.degreeP hp x hx,ThomCobarChangeSpec.plus,cd,ThomEdgeComparisonSpec.wt]
    · simp only [merge,h.2.2.1,complementCoact M L h m.val m.property,
        h.2.2.2.2.1 x hx,ThomStableCoactionSpec.tensorMul,← ext_comp,ext_b,
        rightUnit,ten_basis,regular,ThomEdgeComparisonSpec.full]
    · generalize merge (x,m) = i
      rw [← ext_identity (L.coact i)]
      apply ext_mem
      intro z hz
      rw [trivial_iff]
      intro j
      simp only [column,ext_b]
      split
      · exact fixedE0 M _ (h.2.2.2.2.2.2 i z hz)
      simp [fixed,rho,Finsupp.filter_zero,bt]
  · intro z
    simpa only [ThomEdgeComparisonSpec.full,ext_b] using ((ThomIntegralTarget.target p hp M g).2.1 Exp L (ThomEdgeComparisonSpec.full z)).1
  · exact compare_composite E0 _ _ _ (fun z => L.counit (merge z))

open ThomCobarChange.ExteriorRetraction (back)
/-- Pull the exterior primitive back through the cofree coordinates. -/
def liftT (hp : p.Prime) (j : ℕ) := back M hp (u,t p j)
lemma du : deg u = 0 := by simp [deg,one,ThomComoduleSpec.degreeSum]
include hp in
lemma dt (j : ℕ) : deg (t p j) = 2*(p^j-1)+1 := by
  have : 0 < p^j := pow_pos hp.pos _
  by_cases h : p = 2
  · subst p
    simp [deg,t,slot,ThomComoduleSpec.degreeSum,MilnorSpec.xiDeg,pow_succ]
    omega
  simp [deg,t,slot,h,ThomComoduleSpec.degreeSum,MilnorSpec.tauDeg]
  omega

lemma liftGrade (j : ℕ) : homogeneous deg (deg (t p j)) (liftT M hp j) := by
  simpa only [liftT,du,zero_add] using ExteriorRetraction.graded M hp u (t p j) rfl

lemma liftRho (j : ℕ) : rho M E (liftT M hp j) =
    ten (liftT M hp j) (b p u) + b p (u,t p j) := by
  have hu := ExteriorRetraction.split M hp u
  rw [show rho M E (b p u) = _ from polyFixed M u rfl,ten_basis,ext_b] at hu
  rw [liftT,ExteriorRetraction.natural M hp u (t p j) rfl,delta,M.primitive,ext_add,ext_b,ext_b,hu,ten_basis]

lemma backMul (a : B p) (ha : P a) (j : ℕ) :
    back M hp (a,t p j) = ext (M.mul a) (liftT M hp j) := by
  apply (bij M hp).1
  apply ExteriorRetraction.unpack_inj
  rw [ExteriorRetraction.inv,ExteriorRetraction.coord_unpack _ (t p j) rfl,ite_eq_left ha,unpackChange]
  have e (x : A p) : rho M E (ext (M.mul a) x) =
      ext (fun z => ten (M.mul a z.1) (b p z.2)) (rho M E x) := by
    refine vector_induction x (by simp [rho,Finsupp.filter_zero]) ?_ ?_ ?_
    · intros; simp_all only [rho,ext_add,Finsupp.filter_add]
    · intros; simp_all only [rho,ext_smul,Finsupp.filter_smul]
    intro i _
    rw [ext_b,polR M a i ha]
  rw [e,liftRho,ext_add,ext_b,rightUnit,ten_basis,ext_add,ext_b,ite_eq_left ha]
  suffices ext (fun z : B p × B p => if P z.1 then b p z else 0)
      (ext (fun z => ten (M.mul a z.1) (b p z.2)) (ten (liftT M hp j) (b p u))) = 0 by
    rw [this,zero_add]
  have hn : project P (liftT M hp j) = 0 := by
    have h := congrArg (ext (fun z => if z.2 = u then b p z.1 else 0))
      (unpackChange M (liftT M hp j))
    rw [liftT,ExteriorRetraction.inv,ExteriorRetraction.coord_unpack _ (t p j) rfl] at h
    have ne' : t p j ≠ u := by simp [t,one]
    simp only [show P u from rfl,ite_true,ext_b,ite_eq_right ne',show back M hp (u,t p j) = liftT M hp j from rfl,liftRho,ext_add,
      bt,← ext_comp,apply_ite (ext _),ext_zero,add_zero] at h
    simpa only [project,mask] using h.symm
  simp only [bt,← ext_comp,ext_b,polAct M a _ ha]
  have H := congrArg (ext (fun i => b p (shift a i,u))) hn
  simp only [project,mask,← ext_comp,apply_ite (ext _),ext_b,ext_zero] at H
  refine Eq.trans ?_ H
  apply extend_congr
  intro i _
  split_ifs with h k k
  · rfl
  · exact False.elim (k h)
  · exact False.elim (h k)
  · rfl

/-- Coefficient of the first odd generator in the left coproduct factor. -/
def deriv (x : A p) := ThomCobarChangeSpec.slice v₀ (ext M.comul x)
include hp in
lemma derivMul (a : B p) (ha : P a) (x : A p) :
    deriv M (ext (M.mul a) x) = ext (M.mul a) (deriv M x) := by
  refine vector_induction x (by simp [deriv,ThomCobarChangeSpec.slice]) ?_ ?_ ?_
  · intros; simp_all only [deriv,ThomCobarChangeSpec.slice,ext_add]
  · intros; simp_all only [deriv,ThomCobarChangeSpec.slice,ext_smul]
  intro i _
  rw [ext_b,deriv,deriv,M.compat,ext_b]
  have e := congrArg (fun y => ext (fun j => ext (M.mul j)
    (ThomCobarChangeSpec.slice v₀ (M.comul i))) y) (M.left a)
  rw [ext_b,← ext_comp] at e
  rw [← e,ttimes,ThomCobarChangeSpec.slice,← ext_comp]
  apply extend_congr
  intro z hz
  obtain ⟨h₁,h₂⟩ := ThomStableCoaction.poly_support M a ha z hz
  have ev : ∀ n, sign p (deg z.2) n = 1 := by
    intro n
    rw [sign,← ThomStableCoaction.degreeP hp z.2 h₂,mul_assoc,pow_mul]
    simp
  rw [ext_smul,ext_b]
  simp only [← ext_comp,ev,one_smul,polAct M z.1 _ h₁,tb,ThomCobarChangeSpec.slice,ext_b,← extend_scale]
  apply extend_congr
  intro w _
  by_cases h : z.1 = u
  · have hh : shift z.1 w.1 = w.1 := Subtype.ext (Prod.ext (by simp [shift,h,one]) rfl)
    change ext (fun j => if shift z.1 w.1 = v₀ then b p j else 0) (M.mul z.2 w.2) = _
    simp only [hh]
    by_cases k : w.1 = v₀ <;> simp [k,M.aug,h,ext_identity,extNil]
  have hn : shift z.1 w.1 ≠ v₀ := by
    intro e
    have eq : z.1.val.1 + w.1.val.1 = 0 := congrArg (fun y : B p => y.val.1) e
    exact h (eOne _ h₁ (add_eq_zero.mp eq).1)
  change ext (fun j => if shift z.1 w.1 = v₀ then b p j else 0) (M.mul z.2 w.2) = _
  simp [hn,M.aug,h,extNil]

def encode (x : A p) := ext (fun i => b p (includeP p i)) x
def value (x : A p) := readCoeff p (encode x)
lemma value_b (i : B p) : value (b p i) = mono p (includeP p i) := by
  simp [value,encode,readCoeff,b,ext]
lemma valueMul (a : B p) (ha : P a) (x : A p) :
    value (ext (M.mul a) x) = mono p (includeP p a) * value x := by
  refine vector_induction x (by simp [value,encode]) ?_ ?_ ?_
  · intros; simp_all only [value,encode,ext_add,map_add,mul_add]
  · intros; simp_all only [value,encode,ext_smul,map_smul,mul_smul_comm]
  intro i _
  rw [ext_b,polAct M a i ha,value_b,value_b]
  exact (congrArg (mono p) (ThomStableCoaction.plusP_inc a i)).trans (ThomStableCoaction.mono_add ..)


lemma derivT (g : GeneratorLaws M) (j : ℕ) :
    deriv M (b p (t p j)) = if j = 0 then b p u else 0 := by
  have h : t p j = v₀ ↔ j = 0 := by
    constructor
    · intro he
      have eq := congrArg (fun y : B p => y.val.2 (slot p j)) he
      by_contra hn
      have hne : slot p j ≠ slot p 0 := by unfold slot; split <;> simp [hn]
      simp [t,hne] at eq
    rintro rfl; rfl
  rw [deriv,ext_b,g.2.2.2,ThomCobarChangeSpec.slice,ext_add,ext_b,ext_sum]
  rw [Finset.sum_eq_zero,add_zero,h]
  · split_ifs <;> rfl
  intro i _
  obtain ⟨a,ha,e⟩ := powP M (j-i.val) (p^i.val)
  have hn : a ≠ v₀ := fun e => (show ¬P v₀ by simp [P,t]) (e ▸ ha)
  rw [e,ten_basis,ext_b,ite_eq_right hn]

lemma backUnpack (x : A p) :
    ext (back M hp) (unpack (MilnorCoextensionSpec.change M x)) = x := by
  apply (bij M hp).1
  rw [← ExteriorRetraction.expand M (ext _ _),unpack,← ext_comp,← ext_comp]
  simp only [ext_b,ExteriorRetraction.expand,ExteriorRetraction.inv,ExteriorRetraction.coord,
    show ∀ i : B p, P (pol i) from fun _ => rfl,ite_true,
    show ∀ i : B p, join (pol i) (oddPart i) = i from fun _ => Subtype.ext rfl,ext_identity]

def entries (p j : ℕ) := mono p (pExp p j)
def obs (x : A p) := value (deriv M x)
lemma obsSum {ι : Type} (s : Finset ι) (f : ι → A p) :
    obs M (∑ i ∈ s, f i) = ∑ i ∈ s, obs M (f i) := by
  simp only [obs,value,encode,deriv,ThomCobarChangeSpec.slice,ext_sum,map_sum]

include g in
lemma recurrence (j : ℕ) :
    first (1 : Poly p) j = ∑ i ∈ Finset.range (j+1),
      entries p (j-i) ^ (p^i) * obs M (liftT M hp i) := by
  have e := matrix M g j
  have h := congrArg (fun x => obs M (ext (back M hp) x)) e
  simp only [backUnpack,ext_sum,obsSum] at h
  rw [← Fin.sum_univ_eq_sum_range]
  refine Eq.trans ?_ (h.trans ?_)
  · rw [obs,derivT M g,ThomComoduleSpec.first]
    split
    · rw [value_b]; simp [includeP,one,ThomStableCoaction.mono_zero]
    simp [value,encode]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨a,ha,e',hm⟩ := ThomStableCoaction.powerP M (j-i.val) (p^i.val)
  rw [e',ten_basis,ext_b,backMul M hp a ha,obs,derivMul M hp a ha,valueMul M a ha,hm]
  rfl

include g in
lemma solved (j : ℕ) :
    obs M (liftT M hp j) = solve p (entries p) (first 1) j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have e := recurrence M hp g j
    rw [Finset.sum_range_succ,Nat.sub_self,show entries p 0 = 1 by simp [entries,pExp,
      ThomStableCoaction.mono_zero],one_pow,one_mul] at e
    rw [solve,e,add_comm,add_sub_assoc]
    suffices (∑ i ∈ Finset.range j, entries p (j-i) ^ (p^i) * obs M (liftT M hp i)) =
        ∑ i ∈ Finset.range j, entries p (j-i) ^ (p^i) *
          (if _ : i < j then solve p (entries p) (first 1) i else 0) by rw [this,sub_self,add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ih i (Finset.mem_range.mp hi),dite_eq_left (Finset.mem_range.mp hi)]


/-- Subtract the unit term on the left. The mixed coaction identity puts
the right factor in the polynomial subcomodule (see rows). -/
def reduced (x : A p) := ext M.comul x - ten (b p u) x
def bar (z : B p × B p) := b p ([z.1],z.2,emptyC p)
def coc (x : A p) := ext bar (reduced M x)

lemma closed (x : A p) : (source M).D (coc M x) = 0 := by
  let y := ext (fun i => b p (([] : List (B p)),i,emptyC p)) x
  have e : coc M x = - cobar M (allBars p) (regular M) y := by
    change _ = - ext _ _
    simp only [coc,reduced,bar,exsub,tb,← ext_comp,ext_b,y,tailD,extDiff,regular,neg_sub]
    rfl
  rw [e,map_neg]
  exact (congrArg Neg.neg (cobar_square M _ (all_quotient M) True.intro _
    (regular_valid M cd).2.2.2 y)).trans neg_zero

local notation "row" => ThomCobarChangeSpec.slice
lemma rows (j : ℕ) (a : B p) : fixed M E (row a (reduced M (liftT M hp j))) := by
  have h := congrArg (row a) (mixed M E (liftT M hp j))
  rw [liftRho,ext_add,ext_b,M.unital,ext_b] at h
  have rr (y : Tensor p (B p) (B p)) :
      row a (ext (fun z => ten (b p z.1) (rho M E (b p z.2))) y) =
      rho M E (row a y) := by
    simp only [ThomCobarChangeSpec.slice,tb,rho,mask,← ext_comp,apply_ite (ext _),
      ext_b,ext_zero]
    apply extend_congr
    intro i _
    by_cases hi : i.1 = a <;> simp [hi,extNil]
  rw [rr] at h
  have l (x : A p) : ext (fun z => ext (fun w => b p (w.1,w.2,z.2)) (M.comul z.1))
      (ten x (b p u)) = ext (fun z => b p (z.1,z.2,u)) (ext M.comul x) := by
    simp only [bt,← ext_comp,ext_b]
  rw [l] at h
  have eq (y : Tensor p (B p) (B p)) :
      row a (ext (fun z => b p (z.1,z.2,u)) y) = ten (row a y) (b p u) := by
    simp only [ThomCobarChangeSpec.slice,bt,← ext_comp,apply_ite (ext _),ext_b,ext_zero]
  have add (y z : Tensor p (B p) (B p × B p)) : row a (y+z) = row a y + row a z := ext_add _ _ _
  rw [add,eq] at h
  have k (x : A p) : row a (ten (b p u) x) = if u = a then x else 0 := by
    simp only [ThomCobarChangeSpec.slice,tb,← ext_comp,ext_b,ei,ext_identity]
  have rs (y z : A p) : rho M E (y-z) = rho M E y - rho M E z := by
    simp only [rho,exsub,Finsupp.filter_sub]
  have sub (y z : Tensor p (B p) (B p)) : row a (y-z) = row a y - row a z := exsub _ _ _
  rw [fixed,reduced,sub,k,rs,← h]
  by_cases ha : u = a
  · rw [ite_eq_left ha,liftRho]
    simp only [ThomCobarChangeSpec.slice,ext_b,ite_eq_left ha,bt,exsub]
    abel
  simp only [ite_eq_right ha,ThomCobarChangeSpec.slice,ext_b,add_zero,sub_zero]
  simp [rho,Finsupp.filter_zero]

lemma chain (j : ℕ) : coc M (liftT M hp j) ∈ cycles (source M) 1 (deg (t p j)) := by
  refine ⟨?_,LinearMap.mem_ker.mpr (closed M _)⟩
  have hh : homogeneous (fun z => deg z.1 + deg z.2) (deg (t p j))
      (reduced M (liftT M hp j)) := by
    apply Resolution.support_sub
    · apply SupportedOn.extend
      intro i hi z hz
      simpa only [M.degree,liftGrade M hp j i hi] using M.graded i z hz
    rw [tb]
    apply SupportedOn.extend
    intro i hi
    exact SupportedOn.basis (by simp only [du,zero_add,liftGrade M hp j i hi])
  apply ext_mem
  rintro ⟨a,c⟩ hz
  have pc : P c := by
    have eq := (fixedIff M hp _).mp (rows M hp j a)
    by_contra hn
    have h := DFunLike.congr_fun eq c
    simp [project,hn,slice_apply] at h
    exact Finsupp.mem_support_iff.mp hz h.symm
  refine Submodule.subset_span ⟨[a],b p (c,emptyC p),deg c,rfl,fun _ _ => True.intro,?_,?_,?_,?_⟩
  · simpa using hh (a,c) hz
  · rw [trivial_iff]
    intro i
    simp only [column,ext_b]
    split
    · exact polyFixed M c pc
    simp [fixed,rho,Finsupp.filter_zero,bt]
  · apply SupportedOn.basis
    simp [ThomCobarChangeSpec.plus,cd,ThomEdgeComparisonSpec.wt,emptyC,ThomHomologySpec.weight]
  · exact (ten_basis ..).symm


lemma firstImage (x : A p) : toFirst p (coc M x) =
    ten (b p [v₀]) (encode (deriv M x)) := by
  let f := fun z : B p × B p =>
    if E0 z.1 then b p ([z.1],includeP p z.2) else 0
  have formula (y : Tensor p (B p) (B p)) : toFirst p (ext bar y) = ext f y := by
    change ext _ _ = _
    simp only [← ext_comp,bar,ext_b,ThomEdgeComparisonSpec.full,merge,emptyC,add_zero,
      List.forall_mem_singleton,ten_basis,f]
  rw [coc,formula,reduced,exsub]
  have a : ext (fun z => M.eps z.1 • b p z.2) (ext M.comul x) = x := by
    rw [← ext_comp]; simp only [M.left,ext_identity]
  rw [sub_eq_iff_eq_add]
  conv_rhs => rhs; rw [← a]
  unfold deriv
  generalize ext M.comul x = y
  simp only [ThomCobarChangeSpec.slice,encode,tb,← ext_comp,ext_b,ext_smul,
    apply_ite (ext _),ext_zero]
  refine vector_induction y (by simp) ?_ ?_ ?_
  · intro r s hr hs; rw [ext_add,hr,hs,ext_add,ext_add]; abel
  · intro r s hs; rw [ext_smul,hs,smul_add,ext_smul,ext_smul]
  rintro ⟨a,c⟩ _
  by_cases h : E0 a
  · rcases either a h with rfl|rfl <;>
      simp [f,M.aug,un,vn,MilnorCoextension.ne,Ne.symm MilnorCoextension.ne]
  have hu : a ≠ u := fun e => h (e.symm ▸ un)
  have hv : a ≠ v₀ := fun e => h (e.symm ▸ vn)
  simp [f,M.aug,h,hu,hv]

lemma extImage (j : ℕ) : toExterior M (coc M (liftT M hp j)) =
    b p ([t p j],emptyC p) := by
  let x := liftT M hp j
  let f := fun a : B p => if E a then b p ([a],emptyC p) else 0
  have hε (d : B p) (hd : d ∈ x.support) : M.eps d = 0 := by
    apply M.eps_deg
    rw [M.degree,liftGrade M hp j d hd,dt hp]; omega
  have e : project E x = b p (t p j) := by
    rw [← counit_rho M E,liftRho,ext_add,ext_b,M.aug,ite_eq_left rfl,one_smul,bt,← ext_comp]
    conv_rhs => rw [← zero_add (b p (t p j))]
    congr 1
    exact (extend_congr x (g := fun _ => 0) (by intro i hi; simp [hε i hi])).trans (extNil x)
  have h : ext f x = b p ([t p j],emptyC p) := by
    have v := congrArg (ext (fun a => b p ([a],emptyC p))) e
    simpa only [project,mask,← ext_comp,apply_ite (ext _),ext_b,ext_zero,f] using v
  have r : ext (fun z => M.eps z.2 • b p z.1) (ext M.comul x) = x := by
    rw [← ext_comp]; simp only [M.right,ext_identity]
  have form (y : Tensor p (B p) (B p)) : toExterior M (ext bar y) =
      ext f (ext (fun z => M.eps z.2 • b p z.1) y) := by
    change ext _ _ = _
    simp only [← ext_comp,bar,ext_b,List.forall_mem_singleton,proj,tb,ext_smul,f,smul_ite,smul_zero]
  rw [coc,form,reduced,exsub,r,tb,← ext_comp (f := fun i => b p (u,i))]
  have hz : ext (fun i => ext (fun z => M.eps z.2 • b p z.1) (b p (u,i))) x = 0 := by
    exact (extend_congr x (g := fun _ => 0) (by intro i hi; simp [hε i hi])).trans (extNil x)
  rw [hz,sub_zero,h]


lemma zeroImage (g : GeneratorLaws M) :
    encode (deriv M (liftT M hp 0)) = b p 0 := by
  have e : liftT M hp 0 = b p v₀ := by
    have h := backUnpack M hp (b p v₀)
    rw [matrix M g] at h
    simpa [polyGen,pow,times,M.unit,liftT] using h
  rw [e,derivT M g,ite_eq_left rfl,encode,ext_b]
  simp [includeP,one]

open MvPolynomial (X)
include g in
lemma normalize (comp : ThomComoduleSpec.comparison)
    (e : Poly p ≃ₐ[ZMod p] Poly p)
    (he : ∀ i, e.symm (X i) - X i ∈ augmentation p ^ 2)
    (j : ℕ) (hj : j ≠ 0) :
    e.symm (readCoeff p (sgn p j • encode (deriv M (liftT M hp j)))) -
      X (p^j-2) ∈ augmentation p ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  let I := (augmentation p).comap e.symm.toRingHom
  have h0 : entries p 0 = 1 := by simp [entries,pExp,ThomStableCoaction.mono_zero]
  have hx (i : ℕ) (hi : i ≠ 0) : entries p i = X (p^i-2) := by
    rw [entries,pExp,ite_eq_right hi]; rfl
  have hi (i : ℕ) (h : 0 < i) : entries p i ∈ I := by
    rw [hx i h.ne']
    change e.symm (X _) ∈ augmentation p
    have hz : (X (p^i-2) : Poly p) ∈ augmentation p :=
      RingHom.mem_ker.mpr (MvPolynomial.constantCoeff_X _ _)
    simpa using (augmentation p).add_mem (Ideal.pow_le_self two_ne_zero (he (p^i-2))) hz
  have a := (comp p hp (Poly p)).2.2.2 _ h0 I hi j (Nat.pos_of_ne_zero hj)
  rw [← solved M hp g,hx j hj] at a
  have c : e.symm (obs M (liftT M hp j) + X (p^j-2)) ∈ augmentation p ^ 2 :=
    Ideal.le_comap_pow (f := e.symm.toRingHom) (K := augmentation p) 2 a
  rw [map_add] at c
  rw [sgn,ite_eq_right hj,neg_one_smul,map_neg,map_neg]
  change -e.symm (obs M (liftT M hp j)) - X _ ∈ _
  have h := (augmentation p ^ 2).sub_mem (he (p^j-2)) c
  convert h using 1
  abel

lemma complementary (i : ℕ) (h : ¬special p i) :
    let x := b p (([] : List (B p)),u,complement h)
    x ∈ cycles (source M) 0 (2*(i+1)) ∧
    toExterior M x = b p ([],complement h) ∧
    toFirst p x = b p ([],variableExp i) := by
  refine ⟨⟨?_,LinearMap.mem_ker.mpr ?_⟩,?_,?_⟩
  · refine Submodule.subset_span ⟨[],b p (u,complement h),2*(i+1),rfl,
      fun _ _ => True.intro,by simp,?_,?_,(ten_basis ..).symm⟩
    · rw [trivial_iff]
      intro j
      simp only [column,ext_b]
      split
      · exact polyFixed M u rfl
      simp [fixed,rho,Finsupp.filter_zero,bt]
    apply SupportedOn.basis
    simp [ThomCobarChangeSpec.plus,du,cd,ThomEdgeComparisonSpec.wt,complement,
      ThomHomologySpec.weight,variableExp,Finsupp.sum_single_index]
  · change ext _ (b p _) = 0
    simp [tailD,regular,M.unital]
  · change ext _ (b p _) = _
    simp [proj,M.aug]
  · change ext _ (b p _) = _
    simp [ThomEdgeComparisonSpec.full,merge,includeP,one,complement]

lemma unitProof (L : Comodule M.toCoalgebra Exp) (h : models M L) : unitChain M L := by
  let f := fun z : B p × C p => L.coact (merge z)
  have support (y : Tensor p (B p) (C p)) (hy : y ∈ induced M E tr)
      (z : B p × C p) (hz : z ∈ y.support) : P z.1 := by
    have e := DFunLike.congr_fun ((h.1 y).mp hy) z
    by_contra hn
    simp [hn] at e
    exact Finsupp.mem_support_iff.mp hz e.symm
  have nat (y : Tensor p (B p) (C p)) (hy : y ∈ induced M E tr) :
      Colinear (allBars p) (regular M) (regular M) f y := by
    simp only [Colinear,allBars,ite_true,← ext_comp]
    apply extend_congr
    intro z hz
    have hz' := (h.2.2.1 z (support y hy z hz)).2.1
    change _ = ext (regular M) (L.coact (merge z))
    have e : ext (regular M) (L.coact (merge z)) =
        ext (fun w => ten (b p w.1) (L.coact w.2)) (L.coact (merge z)) := L.assoc _
    rw [e,hz']
    simp only [← ext_comp,ThomEdgeComparisonSpec.full,ten_basis,ext_b,f]
  intro n k x hx
  change x ∈ chains (allBars p) (ThomCobarChangeSpec.plus deg cd) (induced M E tr) n k at hx
  refine ⟨?_,compare_commutes M _ (all_quotient M) True.intro _ _ f _ _ nat n k x hx⟩
  change compareBars (allBars p) f x ∈ chains (allBars p)
    (ThomCobarChangeSpec.plus deg L.deg) (induced M E0 tr) n k
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem _ hy =>
    obtain ⟨l,y,d,rfl,hl,rfl,hy,hd,rfl⟩ := hy
    change compareBars (allBars p) f (word l y) ∈ _
    rw [comparison_word,ite_eq_left hl]
    refine word_mem _ _ _ l hl _ (ext_mem _ _ _ (fun z hz =>
      (h.2.2.1 z (support y hy z hz)).2.2)) d ?_
    apply SupportedOn.extend
    intro z hz w hw
    have e := L.graded (merge z) w hw
    simp only [M.degree,(h.2.2.1 z (support y hy z hz)).1,hd z hz] at e
    exact e

/-- The unsigned lift has linear coefficient −b at positive special weights.
Negating those lifts preserves the normalization of the weight-zero class. -/
theorem edge : ThomEdgeComparisonSpec.edge := by
  refine ⟨ThomStableCoaction.decomposition,ThomIntegralTarget.target,?_⟩
  intro comp res p hp M g L h
  have hm := modelProof M hp g L h
  refine ⟨hm,unitProof M L hm,?_⟩
  intro e he
  obtain ⟨f,hf,hr⟩ := res p
  have ef : e = f := by
    apply AlgEquiv.ext; intro i
    exact DFunLike.congr_fun (he.trans hf.symm) i
  subst f
  constructor
  · intro i hi
    obtain ⟨a,c,d⟩ := complementary M i hi
    exact ⟨a,c,d,(hr i).2⟩
  intro j
  refine ⟨dt hp j,sgn p j • coc M (liftT M hp j),
    sgn p j • encode (deriv M (liftT M hp j)),Submodule.smul_mem _ _ (chain M hp j),
    ?_,?_,?_,?_⟩
  · rw [map_smul,extImage]
  · rw [map_smul,firstImage,tb,tb,ext_smul]
  · rintro rfl
    rw [zeroImage M hp g,sgn,ite_eq_left rfl,one_smul]
  intro hj
  have hn := normalize M hp g comp e (fun i => (hr i).2) j hj
  refine ⟨hn,?_⟩
  intro G _ a ha lift hl
  rw [ha,hl _ _ hn]
end IndexGeometry.TOP05.ThomEdgeComparison

