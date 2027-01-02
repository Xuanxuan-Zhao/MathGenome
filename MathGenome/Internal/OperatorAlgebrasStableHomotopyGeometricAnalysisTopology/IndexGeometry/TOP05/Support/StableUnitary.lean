import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SUFamilies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ClassicalGroups
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StableUnitary

noncomputable section
namespace IndexGeometry.TOP05.StableUnitary
open StableUnitarySpec ThomTowerSpec ThomTowerSpec.Bott BundleGroup
open ClassicalGroups hiding cls
open BundleKSpec (K0 ofBundle)
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev StableSUClass {Z : Type} [TopologicalSpace Z] (z : Z) := StableUnitarySpec.StableSUClass z

variable {X : Type} [TopologicalSpace X] {x : X} {k m : ℕ}

open Matrix in
def direct (a : G k) (b : G m) : G (k+m) :=
  ⟨diagU a.val b.val,by
    change (Matrix.submatrix (Matrix.fromBlocks a.val.val 0 0 b.val.val)
      finSumFinEquiv.symm finSumFinEquiv.symm).det = 1
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁,a.property,b.property,one_mul]⟩

lemma direct_base : direct (base k) (base m) = base (k+m) := by
  apply Subtype.ext
  exact diagU_one

lemma direct_cont {a : X → G k} {b : X → G m} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => direct (a x) (b x)) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  simp only [Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp only [Matrix.fromBlocks,Matrix.of_apply]
  · exact (continuous_subtype_val.comp (continuous_subtype_val.comp ha)).matrix_elem _ _
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_subtype_val.comp (continuous_subtype_val.comp hb)).matrix_elem _ _

def loopFamily (A : X → I → G k) (c : Continuous (Function.uncurry A))
    (s : ∀ z, A z 0 = base k) (t : ∀ z, A z 1 = base k) : C(X,Loops k) :=
  ⟨fun z => ⟨⟨A z,c.comp (continuous_const.prodMk continuous_id)⟩,s z,t z⟩,
    Path.continuous_uncurry_iff.mp c⟩

def sumMap (f g : Family x) : C(X,Loops (f.k+g.k)) :=
  loopFamily (fun z t => direct (f.map z t) (g.map z t))
    (direct_cont ((f.map.continuous.comp continuous_fst).eval continuous_snd)
      ((g.map.continuous.comp continuous_fst).eval continuous_snd))
    (by intro z; rw [Path.source,Path.source,direct_base])
    (by intro z; rw [Path.target,Path.target,direct_base])

lemma sum_exists (f g : Family x) : ∃ l, SumRep f g l := by
  have b : sumMap f g x = Path.refl _ := by
    apply Path.ext
    funext t
    change direct (f.map x t) (g.map x t) = _
    rw [f.point,g.point]
    exact direct_base
  exact ⟨⟨_,Nat.le_trans f.pos (Nat.le_add_right _ _),sumMap f g,b⟩,
    sumMap f g,b,rfl,fun _ _ => rfl⟩

variable [CompactSpace X] [T2Space X]

def coefficient (c : comparison) (r : rankZero) (f : Family x) : ↥(vanishing X) :=
  let h := (c X _ f.map).1.exists
  ⟨h.choose,r X _ f.map _ h.choose_spec⟩

lemma coefficient_spec (c : comparison) (r : rankZero) (f : Family x) :
    SUIndex f.map (coefficient c r f).val := (c X _ f.map).1.exists.choose_spec

lemma coefficient_step (c : comparison) (r : rankZero) {f g : Family x}
    (h : Step x f g) : coefficient c r f = coefficient c r g := by
  apply Subtype.ext
  refine (c X _ g.map).1.unique ?_ (coefficient_spec c r g)
  have hc := (c X _ f.map).2 _ (coefficient_spec c r f)
  cases h with
  | homotopy _ _ _ _ _ H _ => exact hc.2.1 _ ⟨H⟩
  | pad _ _ _ e => exact hc.2.2.2.2 _ e

def indexMap (c : comparison) (r : rankZero) :
    StableUnitarySpec.StableSUClass x → ↥(vanishing X) :=
  Quot.lift (coefficient c r) (fun _ _ => coefficient_step c r)

lemma index_spec (c : comparison) (r : rankZero) (f : Family x) (a : K0 X) :
    SUIndex f.map a ↔ (indexMap c r (cls f)).val = a :=
  ⟨fun h => (c X _ f.map).1.unique (coefficient_spec c r f) h,
    fun h => h ▸ (show SUIndex f.map (indexMap c r (cls f)).val from coefficient_spec c r f)⟩

lemma index_sum (c : comparison) (r : rankZero) (f g l : Family x) (h : SumRep f g l) :
    indexMap c r (cls l) = indexMap c r (cls f) + indexMap c r (cls g) := by
  obtain ⟨m,b,rfl,eq⟩ := h
  apply Subtype.ext
  apply (index_spec c r _ _).mp
  exact ((c X _ f.map).2 _ (coefficient_spec c r f)).2.2.2.1 _ g.map m _
    (coefficient_spec c r g) eq


lemma assemble (c : comparison) (r : rankZero)
    (inj : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      (y : Y) (f g : Family y) (a : K0 Y), SUIndex f.map a → SUIndex g.map a → cls f = cls g)
    (surj : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      (y : Y) (a : ↥(vanishing Y)), ∃ f : Family y, SUIndex f.map a.val) :
    ∃ e : Comparison, ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      (y : Y), (∀ f : Family y, e y (cls f) = coefficient c r f) := by
  have bij {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (y : Y) :
      Function.Bijective (indexMap (x := y) c r) := by
    constructor
    · rintro ⟨f⟩ ⟨g⟩ h
      exact inj y f g _ (coefficient_spec c r f)
        ((index_spec c r g _).mpr (congrArg Subtype.val h.symm))
    · intro a
      obtain ⟨f,hf⟩ := surj y a
      exact ⟨cls f,Subtype.ext ((index_spec c r f _).mp hf)⟩
  exact ⟨fun y => Equiv.ofBijective _ (bij y),fun _ _ => rfl⟩

lemma compatibility (c : comparison) (r : rankZero) (e : Comparison)
    (he : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      (y : Y) (f : Family y), e y (cls f) = coefficient c r f)
    (x : X) (f : Family x) :
    (∀ a, SUIndex f.map a ↔ (e x (cls f)).val = a) ∧
    (∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      (y : Y) (h : C(Y,X)) (b : h y = x) (q : K0 X →+ K0 Y),
      BundleGroup.Pulls h q → (e y (cls (f.pull h b))).val = q (e x (cls f)).val) ∧
    (∀ g : Family x, (∃ l, SumRep f g l) ∧
      ∀ l, SumRep f g l → e x (cls l) = e x (cls f) + e x (cls g)) := by
  rw [he]
  refine ⟨index_spec c r f,?_,fun g => ⟨sum_exists f g,?_⟩⟩
  · intro Y _ _ _ y h b q hq
    rw [he]
    exact (index_spec c r (f.pull h b) _).mp
      (((c X _ f.map).2 _ (coefficient_spec c r f)).1 Y h q hq)
  · intro l hl
    rw [he,he]
    exact index_sum c r f g l hl

section
omit [CompactSpace X] [T2Space X]

def paddedMap (f : C(X,Loops k)) (m : ℕ) : C(X,Loops (k+m)) :=
  loopFamily (fun z t => direct (f z t) (base m))
    (direct_cont ((f.continuous.comp continuous_fst).eval continuous_snd) continuous_const)
    (by intro z; rw [Path.source,direct_base])
    (by intro z; rw [Path.target,direct_base])

def padded (f : Family x) (m : ℕ) : Family x :=
  ⟨_,Nat.le_trans f.pos (Nat.le_add_right _ _),paddedMap f.map m,by
    apply Path.ext
    funext t
    change direct (f.map x t) (base m) = _
    rw [f.point]
    exact direct_base⟩

lemma sameSize (f g : Family x) (h : f.k = g.k) :
    ∃ (k : ℕ) (p : 1 ≤ k) (u v : C(X,Loops k)) (a : u x = Path.refl _) (b : v x = Path.refl _),
      f = ⟨k,p,u,a⟩ ∧ g = ⟨k,p,v,b⟩ := by
  obtain ⟨k,p,u,a⟩ := f
  obtain ⟨m,q,v,b⟩ := g
  change k = m at h
  subst m
  exact ⟨k,p,u,v,a,b,rfl,rfl⟩
end

open private scalar_one from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ClassicalGroups

lemma cls_pad (f : Family x) (m : ℕ) : cls f = cls (padded f m) := by
  induction m with
  | zero =>
    have h : paddedMap f.map 0 = f.map := by
      apply ContinuousMap.ext; intro z; apply Path.ext; funext t
      exact Subtype.ext (pad_zero (f.map z t).val)
    have e : padded f 0 = f := by
      unfold padded
      simp only [h]
      rfl
    rw [e]
  | succ m ih =>
    refine ih.trans (Quot.sound (Step.pad (padded f m) (paddedMap f.map (m+1))
      (padded f (m+1)).point ?_))
    intro z t
    change (diagU (f.map z t).val (1 : U ℂ (m+1))).val =
      block (diagU (f.map z t).val (1 : U ℂ m)) 1
    rw [pad_succ,block,scalar_one]
    rfl

lemma pad_index (c : comparison) (r : rankZero) (f : Family x) (m : ℕ)
    {a : K0 X} (h : SUIndex f.map a) : SUIndex (padded f m).map a := by
  rw [index_spec c r,← cls_pad]
  exact (index_spec c r f _).mp h

lemma reduce_injective (c : comparison) (r : rankZero)
    (inj : ∀ (n : ℕ) (p : 1 ≤ n) (u v : C(X,Loops n))
      (s : u x = Path.refl _) (t : v x = Path.refl _) (a : K0 X),
      SUIndex u a → SUIndex v a →
      cls (x := x) ⟨n,p,u,s⟩ = cls ⟨n,p,v,t⟩)
    (f g : Family x) (a : K0 X) (hf : SUIndex f.map a) (hg : SUIndex g.map a) :
    cls f = cls g := by
  rw [cls_pad f g.k,cls_pad g f.k]
  have ha := pad_index c r f g.k hf
  have hb := pad_index c r g f.k hg
  obtain ⟨n,p,u,v,s,t,e,d⟩ := sameSize (padded f g.k) (padded g f.k) (Nat.add_comm _ _)
  rw [e,d]
  rw [e] at ha
  rw [d] at hb
  exact inj n p u v s t a ha hb

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

lemma polar_fix (a : U ℂ k) (h : IsUnit a.val) : polar a.val h = a := by
  apply Subtype.ext
  change a.val * (CFC.abs a.val)⁻¹ = a.val
  simp

def correct (a : U ℂ k) : G (k+1) :=
  ⟨⟨block a (star a.val.det),block_mem _ _ (by
    rw [star_star]
    exact (det_of_mem_unitary a.property).1)⟩,by
      change (block a (star a.val.det)).det = _
      rw [block_det]
      exact (det_of_mem_unitary a.property).2⟩

lemma correct_cont : Continuous (correct (k := k)) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  simp only [block,submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp only [fromBlocks,of_apply]
  · exact continuous_subtype_val.matrix_elem _ _
  all_goals try exact continuous_const
  rename_i a b
  fin_cases a
  fin_cases b
  exact (continuous_subtype_val.matrix_det).star

lemma correct_fix (a : G k) : correct a.val = direct a (base 1) := by
  apply Subtype.ext
  apply Subtype.ext
  change block a.val (star a.val.val.det) = (diagU a.val 1).val
  rw [a.property,star_one,block,scalar_one]
  rfl

def difference (a b : G k) : G k :=
  ⟨a.val * b.val⁻¹,by
    have h : ((b.val⁻¹).val * b.val.val).det = 1 := by
      change ((b.val⁻¹ * b.val).val).det = 1
      rw [inv_mul_cancel]
      exact det_one
    rw [det_mul,b.property,mul_one] at h
    change (a.val.val * (b.val⁻¹).val).det = 1
    rw [det_mul,h,a.property,one_mul]⟩

lemma difference_self (a : G k) : difference a a = base k :=
  Subtype.ext (mul_inv_cancel _)

lemma difference_base (a : G k) : difference a (base k) = a :=
  Subtype.ext (show a.val * (1 : U ℂ k)⁻¹ = a.val by simp)

lemma difference_cont {a b : X → G k} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z => difference (a z) (b z)) :=
  ((continuous_subtype_val.comp ha).mul (continuous_subtype_val.comp hb).inv).subtype_mk _

lemma free_to_based {u v : C(X,Loops k)} (p : 1 ≤ k)
    (s : u x = Path.refl _) (t : v x = Path.refl _) (H : u.Homotopy v) :
    cls (x := x) ⟨k,p,u,s⟩ = cls ⟨k,p,v,t⟩ := by
  let d : C(I × X,Loops k) := loopFamily
    (fun z r => difference (H z r) (H (z.1,x) r))
    (difference_cont ((H.continuous.comp continuous_fst).eval continuous_snd)
      ((H.continuous.comp (continuous_fst.fst.prodMk continuous_const)).eval continuous_snd))
    (by intro z; rw [Path.source,Path.source,difference_self])
    (by intro z; rw [Path.target,Path.target,difference_self])
  have a (y : X) : d (0,y) = u y := by
    apply Path.ext; funext r
    change difference (H (0,y) r) (H (0,x) r) = _
    rw [H.apply_zero,H.apply_zero,s]
    exact difference_base _
  have b (y : X) : d (1,y) = v y := by
    apply Path.ext; funext r
    change difference (H (1,y) r) (H (1,x) r) = _
    rw [H.apply_one,H.apply_one,t]
    exact difference_base _
  refine Quot.sound (.homotopy p u v s t ⟨d,a,b⟩ ?_)
  intro z
  apply Path.ext
  funext r
  exact difference_self (H (z,x) r)

def GLHom (A B : X → I → Mat k) : Prop :=
  ∃ H : (I × X) × I → Mat k, Continuous H ∧ (∀ z, IsUnit (H z)) ∧
    (∀ z, H (z,0) = 1) ∧ (∀ z, H (z,1) = 1) ∧
    (∀ y r, H ((0,y),r) = A y r) ∧ (∀ y r, H ((1,y),r) = B y r)

def entries (f : C(X,Loops k)) (y : X) (r : I) := (f y r).val.val

lemma gl_based {u v : C(X,Loops k)} (p : 1 ≤ k)
    (s : u x = Path.refl _) (t : v x = Path.refl _) (H : GLHom (entries u) (entries v)) :
    cls (x := x) ⟨k,p,u,s⟩ = cls ⟨k,p,v,t⟩ := by
  obtain ⟨A,c,h,l,r,a,b⟩ := H
  let d := fun z => correct (polar (A z) (h z))
  have fix (z) (g : G k) (e : A z = g.val.val) : d z = direct g (base 1) := by
    unfold d
    have q : ∀ M : Mat k, ∀ w : IsUnit M, M = g.val.val → polar M w = g.val := by
      rintro M w rfl'
      subst M
      exact polar_fix _ _
    rw [q _ _ e,correct_fix]
  let L : C(I × X,Loops (k+1)) := loopFamily (fun z i => d (z,i))
    (correct_cont.comp (continuous_polar A h c))
    (fun z => (fix _ (base k) (l z)).trans direct_base)
    (fun z => (fix _ (base k) (r z)).trans direct_base)
  let f : Family x := ⟨k,p,u,s⟩
  let g : Family x := ⟨k,p,v,t⟩
  refine (cls_pad f 1).trans (Eq.trans ?_ (cls_pad g 1).symm)
  refine free_to_based (Nat.succ_pos k) (padded f 1).point (padded g 1).point ⟨L,?_,?_⟩
  · intro y; apply Path.ext; funext i; exact fix _ (u y i) (a y i)
  · intro y; apply Path.ext; funext i; exact fix _ (v y i) (b y i)

def dbl (A B : Mat k) : Mat (k+k) :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

lemma dbl_mul (A B C D : Mat k) : dbl A B * dbl C D = dbl (A*C) (B*D) := by
  simp only [dbl,submatrix_mul_equiv,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
    zero_add,add_zero]

@[simp] lemma dbl_one : dbl (1 : Mat k) 1 = 1 := by simp [dbl,fromBlocks_one]

lemma dbl_unit {A : Mat k} (ha : IsUnit A) : IsUnit (dbl A 1) := by
  rw [isUnit_iff_isUnit_det,dbl,det_submatrix_equiv_self,det_fromBlocks_zero₂₁,det_one,mul_one]
  exact (isUnit_iff_isUnit_det _).mp ha

lemma dbl_cont {A : X → Mat k} (ha : Continuous A) : Continuous (fun x => dbl (A x) 1) := by
  apply continuous_matrix
  intro i j
  simp only [dbl,submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp only [fromBlocks,of_apply]
  · exact ha.matrix_elem _ _
  all_goals exact continuous_const

lemma swap_matrix (A : Mat k) :
    (swapU ℂ k).val * dbl A 1 = dbl 1 A * (swapU ℂ k).val := by
  simp only [swapU,dbl,submatrix_mul_equiv,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
    Matrix.one_mul,Matrix.mul_one,zero_add,add_zero]

lemma cancel_conjugation {u v : C(X,Loops k)} (p : 1 ≤ k)
    (s : u x = Path.refl _) (t : v x = Path.refl _)
    (A : (I × X) × I → Mat k) (ca : Continuous A) (ha : ∀ z, IsUnit (A z))
    (l : ∀ z, A (z,0) = 1) (r : ∀ z, A (z,1) = 1)
    (a : ∀ y i, A ((0,y),i) = entries u y i)
    (E D : X → Mat k) (ce : Continuous E) (cd : Continuous D)
    (ed : ∀ y, E y * D y = 1) (de : ∀ y, D y * E y = 1)
    (b : ∀ y i, E y * A ((1,y),i) = entries v y i * E y) :
    cls (x := x) ⟨k,p,u,s⟩ = cls ⟨k,p,v,t⟩ := by
  obtain ⟨R⟩ := unitary_joined _ (swapU ℂ k)
  let C (z : I × X) :=
    dbl (E z.2) 1 * (R z.1).val * dbl (D z.2) 1 * ((R z.1)⁻¹).val
  let B (z : I × X) :=
    (R z.1).val * dbl (E z.2) 1 * ((R z.1)⁻¹).val * dbl (D z.2) 1
  have rc := continuous_subtype_val.comp (R.continuous.comp (continuous_fst (Y := X)))
  have ri := continuous_subtype_val.comp (R.continuous.comp (continuous_fst (Y := X))).inv
  have ec := dbl_cont (ce.comp (continuous_snd (X := I)))
  have dc := dbl_cont (cd.comp (continuous_snd (X := I)))
  have cc : Continuous C := ((ec.matrix_mul rc).matrix_mul dc).matrix_mul ri
  have bc : Continuous B := ((rc.matrix_mul ec).matrix_mul ri).matrix_mul dc
  have CB (z) : C z * B z = 1 := by
    have h : ((R z.1)⁻¹).val * (R z.1).val = 1 :=
      congrArg Subtype.val (inv_mul_cancel (R z.1))
    have j : (R z.1).val * ((R z.1)⁻¹).val = 1 :=
      congrArg Subtype.val (mul_inv_cancel (R z.1))
    unfold C B
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ _ (R z.1).val,h,Matrix.mul_one,Matrix.mul_assoc _ (dbl (D _) 1),
      dbl_mul,de,Matrix.one_mul,dbl_one,Matrix.mul_one,Matrix.mul_assoc _ (R z.1).val,
      j,Matrix.mul_one,dbl_mul,ed,Matrix.one_mul,dbl_one]
  let f : Family x := ⟨k,p,u,s⟩
  let g : Family x := ⟨k,p,v,t⟩
  refine (cls_pad f k).trans (Eq.trans ?_ (cls_pad g k).symm)
  apply gl_based (k := k+k) (u := paddedMap u k) (v := paddedMap v k) (padded f k).pos (padded f k).point (padded g k).point
  refine ⟨fun z => C z.1 * dbl (A z) 1 * B z.1,
    ((cc.comp continuous_fst).matrix_mul (dbl_cont ca)).matrix_mul (bc.comp continuous_fst),
    fun z => ?_,fun z => ?_,fun z => ?_,fun y i => ?_,fun y i => ?_⟩
  · have h : IsUnit (C z.1 * B z.1) := by rw [CB]; exact isUnit_one
    exact ((isUnit_of_mul_isUnit_left h).mul (dbl_unit (ha z))).mul (isUnit_of_mul_isUnit_right h)
  all_goals dsimp only
  · rw [l,dbl_one,Matrix.mul_one,CB]
  · rw [r,dbl_one,Matrix.mul_one,CB]
  · have e : C (0,y) = 1 := by
      simp [C,R.source,dbl_mul,ed]
    have d := CB (0,y)
    rw [e,Matrix.one_mul] at d
    rw [e,d,a,Matrix.one_mul,Matrix.mul_one]
    rfl
  · have e : C (1,y) = dbl (E y) (D y) := by
      have j : (swapU ℂ k).val * ((swapU ℂ k)⁻¹).val = 1 :=
        congrArg Subtype.val (mul_inv_cancel (swapU ℂ k))
      unfold C
      simp only [R.target]
      rw [Matrix.mul_assoc _ (swapU ℂ k).val,swap_matrix,Matrix.mul_assoc,
        Matrix.mul_assoc _ (swapU ℂ k).val,j,Matrix.mul_one,dbl_mul,Matrix.one_mul,Matrix.mul_one]
    have he : C (1,y) * dbl (A ((1,y),i)) 1 = dbl (entries v y i) 1 * C (1,y) := by
      rw [e,dbl_mul,dbl_mul,b,Matrix.mul_one,Matrix.one_mul]
    rw [he,Matrix.mul_assoc,CB,Matrix.mul_one]
    rfl

open SUFamilies (Tr orderedSum ordered_apply)
open FamilyLoopsSpec BottSpec Transport

variable {V : PlaneBundle ℂ X}

def framed (e : V.Iso (Tr X k)) (y : X) (L : V.Fiber y ≃ₗ[ℂ] V.Fiber y) : Mat k :=
  LinearMap.toMatrix' (((fiberIso e y).symm.trans L).trans (fiberIso e y)).toLinearMap

lemma framed_apply (e : V.Iso (Tr X k)) (y : X) (L : V.Fiber y ≃ₗ[ℂ] V.Fiber y)
    (v : V.Fiber y) :
    (framed e y L).mulVec (e.hom.linear y v) = e.hom.linear y (L v) := by
  unfold framed
  rw [LinearMap.toMatrix'_mulVec]
  change e.hom.linear y (L (e.inv.linear y (e.hom.linear y v))) = _
  rw [e.left]

lemma framed_unit (e : V.Iso (Tr X k)) (y : X) (L : V.Fiber y ≃ₗ[ℂ] V.Fiber y) :
    IsUnit (framed e y L) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  unfold framed
  simp only [funext (LinearMap.toMatrix'_mulVec _)]
  exact (((fiberIso e y).symm.trans L).trans (fiberIso e y)).injective

lemma framed_cont {Y : Type} [TopologicalSpace Y] (e : V.Iso (Tr X k)) (p : Y → X)
    (hp : Continuous p) (L : ∀ y, V.Fiber (p y) ≃ₗ[ℂ] V.Fiber (p y))
    (h : ∀ v, Good V p v → Good V p (fun y => L y (v y))) :
    Continuous (fun y => framed e (p y) (L y)) := by
  apply continuous_matrix
  intro i j
  let v : Fin k → ℂ := Pi.single j 1
  have hc := (trivialGood k p hp (fun _ => v)).mpr continuous_const
  have hd := (isoGood (isoSymm e) p _).mp hc
  have he := (isoGood e p _).mp (h _ hd)
  exact (continuous_apply i).comp ((trivialGood k p hp _).mp he)

lemma frame_ext (e : V.Iso (Tr X k)) (y : X) {A B : Mat k}
    (h : ∀ v, A.mulVec (e.hom.linear y v) = B.mulVec (e.hom.linear y v)) : A = B := by
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨v,hv⟩ := (fiberIso e y).surjective (Pi.single i 1)
  rw [← hv]
  exact h v

def extendFrame (e : V.Iso (Tr X k)) (m : ℕ) :
    (V.sum (Tr X m)).Iso (Tr X (k+m)) :=
  isoTrans (sumIso e (isoRefl _)) (orderedSum X k m)

lemma extend_apply (e : V.Iso (Tr X k)) (y : X) (v : V.Fiber y) (w : Fin m → ℂ) :
    (extendFrame e m).hom.linear y (PencilSpec.coords V (Tr X m) y (v,w)) =
      (splitVec ℂ k m).symm (e.hom.linear y v,w) := by
  change (orderedSum X k m).hom.linear y (PencilSpec.coords (Tr X k) (Tr X m) y
    (((fiberIso e y).prodCongr (fiberIso (isoRefl (Tr X m)) y))
      ((PencilSpec.coords V (Tr X m) y).symm (PencilSpec.coords V (Tr X m) y (v,w))))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact ordered_apply y _ _

def Expresses (e : V.Iso (Tr X k)) (a : LoopIso V) (u : C(X,Loops k)) : Prop :=
  ∀ y i v, e.hom.linear y (action a y (circleParam i) v) =
    (entries u y i).mulVec (e.hom.linear y v)

lemma pad_expresses {e : V.Iso (Tr X k)} {a : LoopIso V} {u : C(X,Loops k)}
    (h : Expresses e a u) {b : LoopIso (V.sum (Tr X m))} (hb : Padding a _ b) :
    Expresses (extendFrame e m) b (paddedMap u m) := by
  intro y i v
  obtain ⟨⟨s,t⟩,rfl⟩ := (PencilSpec.coords V (Tr X m) y).surjective v
  erw [hb y (circleParam i) s t,extend_apply e y _ t,extend_apply e y s t,h]
  apply (splitVec ℂ k m).injective
  change _ = splitVec ℂ k m ((diagU (u y i).val 1).val.mulVec _)
  erw [diag_action,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  simp [entries]

lemma path_injective {u v : C(X,Loops k)} (p : 1 ≤ k)
    (s : u x = Path.refl _) (t : v x = Path.refl _)
    (e : V.Iso (Tr X k)) {a b : LoopIso V} (ha : Expresses e a u) (hb : Expresses e b v)
    (j : V.Iso V) (h : PathOf (action a) (conjugate j b) true) :
    cls (x := x) ⟨k,p,u,s⟩ = cls ⟨k,p,v,t⟩ := by
  obtain ⟨H,h₀,h₁,hn⟩ := h
  let P := (I × X) × I
  let y : P → X := fun z => z.1.2
  let L (z : P) : V.Fiber (y z) ≃ₗ[ℂ] V.Fiber (y z) :=
    fiberIso H ((y z,z.1.1),circleParam z.2)
  let A (z : P) := framed e (y z) (L z)
  have ca : Continuous A := by
    apply framed_cont e y continuous_fst.snd L
    intro w hw
    have cp : Continuous (fun z : P => ((y z,z.1.1),circleParam z.2)) := by
      exact (continuous_fst.snd.prodMk continuous_fst.fst).prodMk ((show Continuous circleParam by unfold circleParam; fun_prop).comp continuous_snd)
    have hh := isoGood H (fun z : P => ((y z,z.1.1),circleParam z.2)) w
    erw [pulled _ _ _ cp,pulled _ _ _ cp.fst,pulled _ _ _ cp,pulled _ _ _ cp.fst] at hh
    exact hh.mp hw
  have ends (z : I × X) (i : I) (hi : circleParam i = 1) : A (z,i) = 1 := by
    apply frame_ext e z.2
    intro w
    unfold A
    erw [framed_apply e (y (z,i)),Matrix.one_mulVec]
    apply congrArg (e.hom.linear z.2)
    change action H (z.2,z.1) (circleParam i) w = w
    rw [hi]
    exact hn rfl _ _
  let E (z : X) := framed e z (fiberIso j z)
  let D (z : X) := framed e z (fiberIso (isoSymm j) z)
  have fc (q : V.Iso V) := framed_cont e id continuous_id (fun z => fiberIso q z)
    (fun w => (isoGood q id w).mp)
  refine cancel_conjugation p s t A ca (fun z => framed_unit _ _ _)
    (fun z => ends z 0 (by simp [circleParam])) (fun z => ends z 1 (by simp [circleParam]))
    ?_ E D (fc j) (fc (isoSymm j)) ?_ ?_ ?_
  · intro z i
    apply frame_ext e z
    intro w
    unfold A
    erw [framed_apply e (y ((0,z),i))]
    change e.hom.linear z (H.hom.linear ((z,0),circleParam i) w) = _
    erw [h₀]
    exact ha _ _ _
  · intro z
    apply frame_ext e z
    intro w
    unfold E D
    rw [← mulVec_mulVec,framed_apply,framed_apply,Matrix.one_mulVec]
    exact congrArg (e.hom.linear z) (j.right z w)
  · intro z
    apply frame_ext e z
    intro w
    unfold E D
    rw [← mulVec_mulVec,framed_apply,framed_apply,Matrix.one_mulVec]
    exact congrArg (e.hom.linear z) (j.left z w)
  · intro z i
    apply frame_ext e z
    intro w
    unfold E A
    erw [← mulVec_mulVec,← mulVec_mulVec,framed_apply e (y ((1,z),i)),framed_apply,framed_apply]
    change e.hom.linear z (j.hom.linear z (H.hom.linear ((z,1),circleParam i) w)) = _
    erw [h₁]
    change e.hom.linear z (j.hom.linear z (j.inv.linear z
      (action b z (circleParam i) (j.hom.linear z w)))) = _
    rw [j.right]
    exact hb _ _ _

lemma injective (c : classification) (comp : comparison) (r : rankZero)
    (x : X) (f g : Family x) (a : K0 X) (hf : SUIndex f.map a) (hg : SUIndex g.map a) :
    cls f = cls g := by
  refine reduce_injective comp r ?_ f g a hf hg
  intro n p u v s t b hu hv
  obtain ⟨i,ni,hi,ai⟩ := hu
  obtain ⟨j,nj,hj,aj⟩ := hv
  obtain ⟨m,A,B,L,M,pa,pb,pl,pm,e,h⟩ :=
    (((c X).2.2 _ _ i j _ _ ai aj).2 ni nj).mp rfl
  let d := isoRefl (Tr X n)
  have di : Expresses d i u := hi
  have dj : Expresses d j v := hj
  let l : Family x := ⟨n,p,u,s⟩
  let w : Family x := ⟨n,p,v,t⟩
  refine (cls_pad l n).trans ((cls_pad (padded l n) m).trans
    (Eq.trans ?_ ((cls_pad w n).trans (cls_pad (padded w n) m)).symm))
  exact path_injective (padded (padded l n) m).pos (padded (padded l n) m).point
    (padded (padded w n) m).point _ (pad_expresses (pad_expresses di pa) pl)
    (pad_expresses (pad_expresses dj pb) pm) e h

open BottInverse (makeLoop value_of value_path value_twist_add flat_value twist idLoop)
open FamilyLoops.Clutch (clutches)
open Products

def autoLoop (A : X × Circle → Mat k) (c : Continuous A) (h : ∀ y, IsUnit (A y)) :
    LoopIso (Tr X k) :=
  makeLoop (E := Tr X k) (fun y w => (A (y,w)).mulVecLin)
    (fun y w => ⟨mulVec_injective_iff_isUnit.mpr (h _),mulVec_surjective_iff_isUnit.mpr (h _)⟩)
    (by
      intro T _ p q hp hq v hv
      exact (trivialGood k p hp _).mpr
        ((c.comp (hp.prodMk hq)).matrix_mulVec ((trivialGood k p hp _).mp hv)))

open private abs_unit polar_eq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ClassicalGroups

def segment (M : Mat k) (t : I) : Mat k :=
  (1-t.val) • CFC.abs M + t.val • (1 : Mat k)

lemma segment_unit (M : Mat k) (h : IsUnit M) (t : I) : IsUnit (segment M t) := by
  have hm := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg M)
  rcases t.property.1.eq_or_lt with e|e
  · simpa [segment,← e] using abs_unit h
  · exact ((Matrix.PosDef.one.smul e).posSemidef_add
      (hm.smul (sub_nonneg.mpr t.property.2))).isUnit

lemma abs_cont : Continuous (CFC.abs : Mat k → Mat k) := by
  let : NormedAlgebra ℝ (Mat k) := { (inferInstance : Algebra ℝ (Mat k)) with
    norm_smul_le := fun a x => by rw [RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul]; simp }
  exact CFC.continuous_abs (A := Mat k)

lemma polar_det {A B : Mat k} (ha : IsUnit A) (hb : IsUnit B) (h : A.det = B.det) :
    (polar A ha).val.det = (polar B hb).val.det := by
  have eq (M : Mat k) : (CFC.abs M).det = RCLike.sqrt (star M.det * M.det) := by
    unfold CFC.abs
    rw [star_eq_conjTranspose,(Matrix.posSemidef_conjTranspose_mul_self M).det_sqrt,det_mul,det_conjTranspose]
  change (A * (CFC.abs A)⁻¹).det = (B * (CFC.abs B)⁻¹).det
  rw [det_mul,det_mul,det_nonsing_inv,det_nonsing_inv,eq,eq,h]

lemma polar_index (A : X × Circle → Mat k) (c : Continuous A) (h : ∀ y, IsUnit (A y))
    {a : K0 X} (ha : HasIndex (autoLoop A c h) a)
    {g : LoopIso (Tr X k)} (hg : ∀ y w v, action g y w v =
      (polar (A (y,w)) (h _)).val.mulVec v) : HasIndex g a := by
  let P := (Tr X k).pullback (ContinuousMap.fst : C(X × I,X))
  let F (y : X × I) (w : Circle) :=
    (polar (A (y.1,w)) (h _)).val * segment (A (y.1,w)) y.2
  have hu (y w) : IsUnit (F y w) :=
    (Matrix.isUnit_iff_isUnit_det _ |>.mpr (UnitaryGroup.det_isUnit _)).mul (segment_unit _ (h _) _)
  let H := makeLoop (E := P) (fun y w => (F y w).mulVecLin)
    (fun y w => ⟨mulVec_injective_iff_isUnit.mpr (hu y w),mulVec_surjective_iff_isUnit.mpr (hu y w)⟩)
    (by
      intro T _ p q hp hq v hv
      unfold P at hv ⊢
      erw [pulled _ _ p hp,trivialGood k _ hp.fst] at hv ⊢
      have cp := hp.fst.prodMk hq
      have ct := continuous_subtype_val.comp hp.snd
      exact ((continuous_subtype_val.comp ((continuous_polar A h c).comp cp)).matrix_mul
        (((continuous_const.sub ct).smul (abs_cont.comp (c.comp cp))).add
          (ct.smul continuous_const))).matrix_mulVec hv)
  have path : PathOf (action (autoLoop A c h)) (action g) false := by
    refine ⟨H,?_,?_,by simp⟩
    · intro y w; apply LinearMap.ext; intro v
      change (F (y,0) w).mulVec v = (A (y,w)).mulVec v
      simp [F,segment,polar,polar_eq (h (y,w))]
    · intro y w; apply LinearMap.ext; intro v
      change (F (y,1) w).mulVec v = _
      erw [hg]
      simp [F,segment]
  intro D hd t ht p r hp hr
  rw [← value_of hd,← value_path path]
  exact ha _ (clutches _) t ht p r hp hr

lemma twist_index (V : PlaneBundle ℂ X) :
    HasIndex (twist (idLoop V)) (ofBundle V) := by
  intro D hd t ht p r hp hr
  rw [← value_of hd,value_twist_add t r ht hr,flat_value p hp]

lemma flat_index (V : PlaneBundle ℂ X) : HasIndex (idLoop V) 0 := by
  intro D hd t ht p r hp hr
  rw [← value_of hd,flat_value p hp,map_zero,map_zero,AddMonoidHom.zero_apply,add_zero]

lemma det_frame (e : V.Iso (Tr X k)) (y : X) (L : V.Fiber y ≃ₗ[ℂ] V.Fiber y) :
    (framed e y L).det = LinearMap.det L.toLinearMap := by
  unfold framed
  rw [LinearMap.det_toMatrix']
  exact LinearMap.det_conj L.toLinearMap (fiberIso e y)

lemma det_scalar_sum (E F : PlaneBundle ℂ X) (g : LoopIso (E.sum F))
    (h : BlockLoop (twist (idLoop E)) (idLoop F) g) (y : X) (w : Circle) :
    LinearMap.det (fiberIso g (y,w)).toLinearMap = z w ^ E.rank y := by
  let a : Module.End ℂ (E.Fiber y) := z w • (1 : Module.End ℂ (E.Fiber y))
  let b : Module.End ℂ (F.Fiber y) := 1
  let d := PencilSpec.coords E F y
  have eq : (fiberIso g (y,w)).toLinearMap =
      d.toLinearMap.comp ((a.prodMap b).comp d.symm.toLinearMap) := by
    apply LinearMap.ext
    intro v
    obtain ⟨⟨u,v⟩,rfl⟩ := d.surjective v
    change _ = d ((a.prodMap b) (d.symm (d (u,v))))
    rw [LinearEquiv.symm_apply_apply]
    exact h y w u v
  have dim : Module.finrank ℂ (E.Fiber y) = E.rank y :=
    (VectorBundle.continuousLinearEquivAt ℂ (E.part (E.rank y)).F
      (E.part (E.rank y)).E ⟨y,rfl⟩).toLinearEquiv.finrank_eq.trans (E.dimension _)
  erw [eq,LinearMap.det_conj,LinearMap.det_prodMap]
  unfold a b
  rw [LinearMap.det_smul,dim,map_one,map_one,mul_one,mul_one]

lemma positive_matrix (c : classification) (E : PlaneBundle ℂ X) :
    ∃ (n : ℕ) (A : X × Circle → Mat n) (ca : Continuous A) (ha : ∀ p, IsUnit (A p)),
      HasIndex (autoLoop A ca ha) (ofBundle E) ∧
      (∀ y, A (y,1) = 1) ∧ ∀ y w, (A (y,w)).det = z w ^ E.rank y := by
  obtain ⟨F,n,⟨e⟩⟩ := BundleGroup.complement E
  obtain ⟨g,hg,ig⟩ := ((c X).2.2 _ _ _ _ _ _ (twist_index E) (flat_index F)).1
  rw [add_zero] at ig
  let A (p : X × Circle) := framed e p.1 (fiberIso g p)
  have ca : Continuous A := by
    apply framed_cont e Prod.fst continuous_fst (fun p => fiberIso g p)
    exact fun v => (FamilyLoops.paramGood g Prod.fst Prod.snd continuous_fst continuous_snd v).mp
  have hu (p) : IsUnit (A p) := framed_unit _ _ _
  refine ⟨n,A,ca,hu,SUFamilies.transferIndex e ig ?_,?_,?_⟩
  · exact fun y w v => framed_apply e y (fiberIso g (y,w)) v
  · intro y
    apply frame_ext e y
    intro v
    unfold A
    erw [framed_apply,Matrix.one_mulVec]
    apply congrArg (e.hom.linear y)
    obtain ⟨⟨u,v⟩,rfl⟩ := (PencilSpec.coords E F y).surjective v
    refine (hg y 1 u v).trans ?_
    change PencilSpec.coords E F y ((1 : ℂ) • u,v) = _
    rw [one_smul]
  · intro y w
    exact (det_frame e y (fiberIso g (y,w))).trans (det_scalar_sum E F g hg y w)

lemma point_vanish (a : ↥(vanishing X)) (E : PlaneBundle ℂ X) (r : ℕ)
    (h : a.val = ofBundle E - ofBundle (Tr X r)) (x : X) :
    E.rank x = r ∧ pb (ContinuousMap.const X x) (ofBundle E) = ofBundle (Tr X r) := by
  let i := ContinuousMap.const Unit x
  let p := ContinuousMap.const X ()
  have eq : pb i (ofBundle E) = pb i (ofBundle (Tr X r)) := by
    have e := a.property x (pb i) (pb_of i)
    rw [h,map_sub] at e
    exact sub_eq_zero.mp e
  constructor
  · rw [pb_of,pb_of] at eq
    have e := congrArg (BundleKSpec.rankAt ℂ ()) eq
    change (E.rank x : ℤ) - (0 : ℕ) = (r : ℤ) - (0 : ℕ) at e
    omega
  · have e := congrArg (pb p) eq
    rw [pb_comp,pb_comp,pb_of (i.comp p) (Tr X r)] at e
    exact e.trans (BundleK.ofBundle_iso (SUFamilies.pullTr (i.comp p) r))

lemma positive_unitary (c : classification) (E : PlaneBundle ℂ X) :
    ∃ (n : ℕ) (A : C(X × Circle,U ℂ n)) (g : LoopIso (Tr X n)),
      HasIndex g (ofBundle E) ∧ (∀ y w v, action g y w v = (A (y,w)).val.mulVec v) ∧
      (∀ y, A (y,1) = 1) ∧
      ∀ x y w, E.rank x = E.rank y → (A (x,w)).val.det = (A (y,w)).val.det := by
  obtain ⟨n,M,cm,hm,h,one,det⟩ := positive_matrix c E
  let A : C(X × Circle,U ℂ n) := ⟨fun p => polar (M p) (hm p),continuous_polar M hm cm⟩
  let g := autoLoop (fun p => (A p).val) (continuous_subtype_val.comp A.continuous)
    (fun p => (Matrix.isUnit_iff_isUnit_det _).mpr (UnitaryGroup.det_isUnit (A p)))
  refine ⟨n,A,g,polar_index M cm hm h (g := g) (fun _ _ _ => rfl),fun _ _ _ => rfl,?_,?_⟩
  · intro y
    have he : ∀ B : Mat n, ∀ hB : IsUnit B, B = 1 → polar B hB = 1 := by
      rintro B hB rfl
      exact polar_fix (1 : U ℂ n) hB
    exact he _ (hm _) (one y)
  · intro x y w e
    exact polar_det (hm _) (hm _) (by rw [det,det,e])

lemma based_unitary (x : X) (A : C(X × Circle,U ℂ k))
    (one : ∀ y, A (y,1) = 1)
    (det : ∀ y w, (A (y,w)).val.det = (A (x,w)).val.det) :
    ∃ f : C(X,Loops k), f x = Path.refl _ ∧
      ∀ y i, (f y i).val * A (x,circleParam i) = A (y,circleParam i) := by
  let B (y : X) (w : Circle) : G k := ⟨A (y,w) * (A (x,w))⁻¹,by
    change ((A (y,w)).val * ((A (x,w))⁻¹).val).det = 1
    rw [det_mul,det,← det_mul]
    change ((A (x,w) * (A (x,w))⁻¹).val).det = 1
    rw [mul_inv_cancel]
    exact det_one⟩
  have cb : Continuous (fun p : X × I => B p.1 (circleParam p.2)) := by
    have h : Continuous (fun p : X × I => circleParam p.2) := by unfold circleParam; fun_prop
    exact ((A.continuous.comp (continuous_fst.prodMk h)).mul
      (A.continuous.comp (continuous_const.prodMk h)).inv).subtype_mk _
  have l (y) : B y 1 = base k := by
    apply Subtype.ext
    change A (y,1) * (A (x,1))⁻¹ = 1
    simp [one]
  let f := loopFamily (fun y i => B y (circleParam i)) cb
    (fun y => by rw [show circleParam 0 = 1 by simp [circleParam],l])
    (fun y => by rw [show circleParam 1 = 1 by simp [circleParam],l])
  refine ⟨f,?_,fun y i => inv_mul_cancel_right _ _⟩
  apply Path.ext
  funext i
  exact Subtype.ext (mul_inv_cancel (A (x,circleParam i)))

lemma based_index (c : classification) (n : naturality) (d : Bott.composition)
    (x : X) (a : ↥(vanishing X)) :
    ∃ (k : ℕ) (f : C(X,Loops k)), f x = Path.refl _ ∧ SUIndex f a.val := by
  obtain ⟨E,r,he⟩ := BundleGroup.normal a.val
  obtain ⟨k,A,g,hg,eq,one,det⟩ := positive_unitary c E
  obtain ⟨f,s,hf⟩ := based_unitary x A one (fun y w => det y x w
    ((point_vanish a E r he y).1.trans (point_vanish a E r he x).1.symm))
  obtain ⟨v,nv,hv⟩ := SUFamilies.realize f
  obtain ⟨b,hb,_⟩ := (c X).1 _ v
  let p := ContinuousMap.const X x
  obtain ⟨l,hl,il⟩ := n X X p (pb p) (pb_of p) _ g _ hg
  let w := autoLoop (fun z : X × Circle => (A (x,z.2)).val)
    (continuous_subtype_val.comp (A.continuous.comp (continuous_const.prodMk continuous_snd)))
    (fun z => (isUnit_iff_isUnit_det _).mpr (UnitaryGroup.det_isUnit (A (x,z.2))))
  have iw : HasIndex w (ofBundle (Tr X r)) := by
    rw [← (point_vanish a E r he x).2]
    refine SUFamilies.transferIndex (SUFamilies.pullTr p k) il ?_
    intro y z u
    change (A (x,z)).val.mulVec u = action l y z u
    rw [hl]
    exact (eq x z u).symm
  have sum : HasIndex g (b + ofBundle (Tr X r)) := by
    refine d X _ v w g _ _ hb iw ?_
    intro y z u
    obtain ⟨i,rfl⟩ := SUFamilies.onto z
    rw [eq,hv]
    change _ = (f y i).val.val.mulVec ((A (x,circleParam i)).val.mulVec u)
    rw [mulVec_mulVec,← UnitaryGroup.mul_val,hf]
  have hh := ((c X).1 _ g).unique sum hg
  have e : a.val = b := he.trans (by rw [← hh,add_sub_cancel_right])
  exact ⟨k,f,s,v,nv,hv,e.symm ▸ hb⟩

lemma surjective (c : classification) (n : naturality) (d : Bott.composition)
    (cmp : comparison) (x : X) (a : ↥(vanishing X)) :
    ∃ f : Family x, SUIndex f.map a.val := by
  obtain ⟨k,f,s,h⟩ := based_index c n d x a
  have b : paddedMap f 1 x = Path.refl _ := by
    apply Path.ext; funext t
    change direct (f x t) (base 1) = _
    rw [s]
    exact direct_base
  refine ⟨⟨k+1,Nat.succ_pos _,paddedMap f 1,b⟩,
    ((cmp X k f).2 _ h).2.2.2.2 (paddedMap f 1) ?_⟩
  intro y t
  rw [block,scalar_one]
  rfl

theorem stableClassification : StableUnitarySpec.stableClassification := by
  intro one col fib lift c n d
  have cmp := SUFamilies.comparison c n d
  have r := SUFamilies.rankZero one col fib lift c n d
  obtain ⟨e,he⟩ := assemble cmp r (fun x => injective c cmp r x) (fun x => surjective c n d cmp x)
  exact ⟨e,fun x f => compatibility cmp r e he x f⟩

end IndexGeometry.TOP05.StableUnitary
