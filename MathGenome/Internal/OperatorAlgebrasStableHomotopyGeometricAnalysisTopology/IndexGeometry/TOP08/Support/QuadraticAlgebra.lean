import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.QuadraticAlgebra
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Quadratic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.SetTheory.Cardinal.Order

noncomputable section
namespace IndexGeometry.TOP08.Quadratic
open KTheoryFoundations ElementaryBlockFactorization
open scoped Matrix
universe u
variable {G : Type u} [Group G] {k n m : ℕ}
abbrev evenGroup : AlgebraSpec.EvenType.{u} := Even
abbrev evenClass : AlgebraSpec.ClassType.{u} := @classOf

@[simp] theorem bar_one : bar (1 : Lambda G) = 1 := by
  change bar (MonoidAlgebra.single (1:G) (1:ℤ)) = _
  rw [bar_single, inv_one]
  rfl

theorem epsCases (G : Type u) [Group G] (k : ℕ) :
    epsilon G k = 1 ∨ epsilon G k = -1 := neg_one_pow_eq_or _ _
@[simp] theorem bar_eps : bar (epsilon G k) = epsilon G k := by
  rcases epsCases G k with h|h <;> simp [h]
@[simp] theorem eps_cancel (x : Lambda G) : epsilon G k * (epsilon G k * x) = x := by
  rcases epsCases G k with h|h <;> simp [h]
theorem eps_comm (x : Lambda G) : x * epsilon G k = epsilon G k * x := by
  rcases epsCases G k with h|h <;> simp [h]

theorem relation_iff (x : Lambda G) :
    project k x = 0 ↔ ∃ a, a - epsilon G k * bar a = x := by
  let f : Lambda G →+ Lambda G :=
    ⟨⟨fun a => a - epsilon G k * bar a, by simp⟩, by
      intros; simp only [map_add,mul_add]; abel⟩
  change (QuotientAddGroup.mk x : Q G k) = 0 ↔ x ∈ f.range
  rw [QuotientAddGroup.eq_zero_iff]
  change x ∈ AddSubgroup.closure (f.range : Set (Lambda G)) ↔ _
  rw [AddSubgroup.closure_eq]

theorem proj_eps (a : Lambda G) : project k (epsilon G k * bar a) = project k a := by
  have h := (relation_iff (k:=k) (a - epsilon G k * bar a)).mpr ⟨a,rfl⟩
  exact (sub_eq_zero.mp ((map_sub _ _ _).symm.trans h)).symm

theorem descentProof : AlgebraSpec.descent.{u} := by
  intro G _ k a
  let f : Lambda G →+ Q G k :=
    ⟨⟨fun b => project k (bar a * b * a), by simp⟩, by intros; simp [add_mul,mul_add]⟩
  refine ⟨QuotientAddGroup.lift _ f ?_, fun _ => rfl⟩
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨b,rfl⟩
  change project k (bar a * (b - epsilon G k * bar b) * a) = 0
  apply (relation_iff _).mpr
  refine ⟨bar a * b * a, ?_⟩
  rw [bar_mul,bar_mul,bar_bar,mul_sub,sub_mul,← mul_assoc (bar a) (epsilon G k),eps_comm]
  simp only [mul_assoc]

theorem eps_coeff (x : Lambda G) (g : G) :
    (epsilon G k * bar x).coeff g = (-1:ℤ)^k * x.coeff g⁻¹ := by
  have hb : (bar x).coeff g = x.coeff g⁻¹ :=
    Finsupp.mapDomain_equiv_apply (f:=Equiv.inv G) x.coeff g
  have hc : epsilon G k = ((-1:ℤ)^k : ℤ) := by simp [epsilon]
  rw [hc]
  rcases neg_one_pow_eq_or ℤ k with h|h <;> simp [h,hb]

theorem orbitsProof : AlgebraSpec.orbits.{u} := by
  intro G _ k x y
  rw [← sub_eq_zero, ← map_sub, relation_iff]
  generalize x - y = z
  constructor
  · rintro ⟨a,rfl⟩ g
    simp only [MonoidAlgebra.coeff_sub,Finsupp.sub_apply,eps_coeff,inv_inv]
    constructor
    · intro _
      rcases neg_one_pow_eq_or ℤ k with h|h <;> rw [h] <;> ring
    · intro h
      exact ⟨a.coeff g, by rw [← h]; ring⟩
  · intro h
    let : LinearOrder G := IsWellOrder.linearOrder WellOrderingRel
    let f := fun g : G => if g < g⁻¹ then z.coeff g else
      if g = g⁻¹ then z.coeff g / (1 - (-1:ℤ)^k) else 0
    have hf : ∀ g, f g ≠ 0 → g ∈ z.coeff.support := by
      intro g
      contrapose!
      rw [Finsupp.notMem_support_iff]; intro hg; simp [f,hg]
    let a : Lambda G := MonoidAlgebra.ofCoeff (Finsupp.onFinset _ f hf)
    refine ⟨a, MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)⟩
    rw [MonoidAlgebra.coeff_sub,Finsupp.sub_apply,eps_coeff]
    change f g - (-1:ℤ)^k * f g⁻¹ = z.coeff g
    rcases lt_trichotomy g g⁻¹ with hl|he|hr
    · simp [f,hl,not_lt.mpr hl.le,hl.ne']
    · rw [← he]
      have hv := (h g).2 he
      simp only [f,← he,lt_self_iff_false,↓reduceIte]
      rw [← one_sub_mul,Int.mul_ediv_cancel' hv]
    · have hv := (h g).1 hr.ne'
      simp [f,hr,not_lt.mpr hr.le,hr.ne']
      exact (eq_neg_of_add_eq_zero_left hv).symm

theorem symmetrizeProof : AlgebraSpec.symmetrize.{u} := by
  intro G _ k
  let f : Lambda G →+ Lambda G :=
    ⟨⟨fun b => b + epsilon G k * bar b, by simp⟩, by
      intros; simp only [map_add,mul_add]; abel⟩
  have hf : relations G k ≤ f.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨b,rfl⟩
    change _ - _ + epsilon G k * bar (b - epsilon G k * bar b) = 0
    simp only [map_sub,bar_mul,bar_bar,bar_eps,eps_comm,mul_sub,eps_cancel]
    abel
  refine ⟨QuotientAddGroup.lift _ f hf, fun _ => rfl, ?_⟩
  intro he x y
  induction x using QuotientAddGroup.induction_on with | _ a =>
  induction y using QuotientAddGroup.induction_on with | _ b =>
  change f a = f b → project k a = project k b
  intro h
  have hv := (map_sub f a b).trans (sub_eq_zero.mpr h)
  change a-b + epsilon G k * bar (a-b) = 0 at hv
  apply (orbitsProof G k a b).mpr
  intro g
  have hc := congrArg (fun z : Lambda G => z.coeff g) hv
  simp only [MonoidAlgebra.coeff_add,Finsupp.add_apply,eps_coeff,MonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hc
  refine ⟨fun _ => hc,fun hg => ?_⟩
  have hs : (-1:ℤ)^k = 1 := by
    have ht := eps_coeff (k:=k) (1 : Lambda G) 1
    simpa [he,MonoidAlgebra.one_def] using ht.symm
  rw [← hg,hs,one_mul] at hc
  rw [show (a-b).coeff g = 0 by omega]
  exact dvd_zero _

theorem simple_mul {A B : FiniteGL (Lambda G) n} (a : Simple A) (b : Simple B) :
    Simple (A * B) := by
  change WhiteheadGroup.mk G (KOne.of (StableGL.ofFinite n A)) = 1 at a
  change WhiteheadGroup.mk G (KOne.of (StableGL.ofFinite n B)) = 1 at b
  change WhiteheadGroup.mk G (KOne.of (StableGL.ofFinite n (A*B))) = 1
  rw [map_mul,map_mul,map_mul,a,b,one_mul]

theorem simple_el {A : FiniteGL (Lambda G) n}
    (a : A ∈ FiniteElementarySubgroup (Lambda G) n) : Simple A :=
  Wh.ofStable_elementary (mem_elementarySubgroup.mpr ⟨n,A,a,rfl⟩)

theorem simple_block {A : FiniteGL (Lambda G) n} {B : FiniteGL (Lambda G) m}
    (a : Simple A) (b : Simple B) : Simple (blockDiagonal A B) := by
  have h := congrArg Additive.toMul (KOne.addClass_blockDiagonal A B)
  change KOne.of _ = KOne.of _ * KOne.of _ at h
  change WhiteheadGroup.mk G (KOne.of (StableGL.ofFinite n A)) = 1 at a
  change WhiteheadGroup.mk G (KOne.of (StableGL.ofFinite m B)) = 1 at b
  change WhiteheadGroup.mk G (KOne.of (StableGL.ofFinite _ (blockDiagonal A B))) = 1
  rw [h,map_mul,a,b,one_mul]


namespace QuadraticLaws
variable {F : Form G k m} (h : QuadraticLaws F)
include h
theorem zeroR (x) : F.pairing x 0 = 0 := by
  simpa using h.add_right x 0 0
theorem zeroL (x) : F.pairing 0 x = 0 := by
  simpa using h.add_left 0 0 x
theorem zeroQ : F.refinement 0 = 0 := by
  simpa [h.zeroR] using h.polar 0 0

theorem sumR (x) (v : Fin n → Columns G m) (s : Finset (Fin n)) :
    F.pairing x (∑ i ∈ s, v i) = ∑ i ∈ s, F.pairing x (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [h.zeroR]
  | @insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,h.add_right,ih]

theorem sumL (x) (v : Fin n → Columns G m) (s : Finset (Fin n)) :
    F.pairing (∑ i ∈ s, v i) x = ∑ i ∈ s, F.pairing (v i) x := by
  induction s using Finset.induction_on with
  | empty => simp [h.zeroL]
  | @insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,h.add_left,ih]

theorem isoSpan (e : Fin n → Columns G m)
    (he : ∀ i j, F.pairing (e i) (e j) = 0) (x y : Columns G n) :
    F.pairing (∑ i, rightMul (e i) (x i)) (∑ i, rightMul (e i) (y i)) = 0 := by
  simp only [h.sumL,h.sumR,h.mul_left,h.mul_right,he,mul_zero,zero_mul,Finset.sum_const_zero]

theorem isoRef (e : Fin n → Columns G m)
    (he : ∀ i j, F.pairing (e i) (e j) = 0) (hq : ∀ i, F.refinement (e i) = 0)
    (x : Columns G n) : F.refinement (∑ i, rightMul (e i) (x i)) = 0 := by
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp [h.zeroQ]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,h.polar,ih,h.conjugate _ _ 0 (by simp [hq])]
    simp only [h.sumR,h.mul_left,h.mul_right,he,mul_zero,zero_mul,Finset.sum_const_zero,
      map_zero,add_zero]

theorem crossSpan (e f : Fin n → Columns G m)
    (hef : ∀ i j, F.pairing (e i) (f j) = if i = j then 1 else 0)
    (x y : Columns G n) :
    F.pairing (∑ i, rightMul (e i) (x i)) (∑ i, rightMul (f i) (y i)) =
    ∑ i, bar (x i) * y i := by
  simp [h.sumL,h.sumR,h.mul_left,h.mul_right,hef,ite_mul,mul_ite]

end QuadraticLaws

theorem expand (A : FiniteGL (Lambda G) (n+n)) (x : Columns G (n+n)) :
    A.val *ᵥ x =
      (∑ i : Fin n, rightMul (fun r => A.val r (Fin.castAdd n i)) (x (Fin.castAdd n i))) +
      (∑ i : Fin n, rightMul (fun r => A.val r (Fin.natAdd n i)) (x (Fin.natAdd n i))) := by
  funext r
  simp only [Pi.add_apply,Finset.sum_apply,rightMul_apply,Matrix.mulVec,dotProduct]
  exact Fin.sum_univ_add _

theorem standard_basis {F : Form G k (n+n)} (h : QuadraticLaws F)
    (A : FiniteGL (Lambda G) (n+n)) (ha : Simple A)
    (e f : Fin n → Columns G (n+n))
    (ae : ∀ i r, A.val r (Fin.castAdd n i) = e i r)
    (af : ∀ i r, A.val r (Fin.natAdd n i) = f i r)
    (ee : ∀ i j, F.pairing (e i) (e j) = 0) (eq : ∀ i, F.refinement (e i) = 0)
    (ff : ∀ i j, F.pairing (f i) (f j) = 0) (fq : ∀ i, F.refinement (f i) = 0)
    (ef : ∀ i j, F.pairing (e i) (f j) = if i = j then 1 else 0) :
    SimpleIsometry (hyperbolic G k n) F A := by
  refine ⟨ha, ?_, ?_⟩
  · intro x y
    simp only [expand,ae,af,h.add_left,h.add_right,h.isoSpan e ee,h.isoSpan f ff,
      h.crossSpan e f ef,zero_add,add_zero]
    rw [h.hermitian (∑ i, rightMul (e i) (y (Fin.castAdd n i))),h.crossSpan e f ef]
    rfl
  · intro x
    simp only [expand,ae,af,h.polar,h.isoRef e ee eq,h.isoRef f ff fq,
      h.crossSpan e f ef,zero_add]
    rfl

theorem block_apply (A : Matrix (Fin n) (Fin n) (Lambda G))
    (B : Matrix (Fin n) (Fin m) (Lambda G))
    (C : Matrix (Fin m) (Fin n) (Lambda G))
    (D : Matrix (Fin m) (Fin m) (Lambda G)) (i j) :
    blockMatrix A B C D i j = Matrix.fromBlocks A B C D
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := rfl

theorem upper_val (C : Matrix (Fin n) (Fin n) (Lambda G)) :
    (upperBlock C).val = blockMatrix 1 C 0 1 := rfl

theorem lower_val (C : Matrix (Fin n) (Fin n) (Lambda G)) :
    (lowerBlock C).val = blockMatrix 1 0 C 1 := rfl

theorem block_val (A : FiniteGL (Lambda G) n) (B : FiniteGL (Lambda G) m) :
    (blockDiagonal A B).val = blockMatrix A.val 0 0 B.val := rfl

theorem upper_cols (B : FiniteGL (Lambda G) (n+n)) (C : Matrix (Fin n) (Fin n) (Lambda G))
    (i : Fin n) (r : Fin (n+n)) :
    (B * upperBlock C).val r (Fin.castAdd n i) = B.val r (Fin.castAdd n i) ∧
    (B * upperBlock C).val r (Fin.natAdd n i) =
      B.val r (Fin.natAdd n i) + ∑ j : Fin n, B.val r (Fin.castAdd n j) * C j i := by
  simp only [Units.val_mul, Matrix.mul_apply,upper_val]
  rw [Fin.sum_univ_add,Fin.sum_univ_add (fun j => B.val r j *
    blockMatrix 1 C 0 1 j (Fin.natAdd n i))]
  simp only [block_apply,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd]
  simp [Matrix.one_apply,mul_ite,add_comm]


theorem correctionProof : AlgebraSpec.correction.{u} := by
  intro G _ k n F h e ee eq B hb be dual
  let f := fun j : Fin n => fun r => B.val r (Fin.natAdd n j)
  change ∀ i j, F.pairing (e i) (f j) = if i = j then 1 else 0 at dual
  have reps : ∀ i, ∃ b, project k b = F.refinement (f i) :=
    fun i => QuotientAddGroup.mk'_surjective _ _
  choose b hb' using reps
  let C : Matrix (Fin n) (Fin n) (Lambda G) := Matrix.of fun i j =>
    if i < j then -(epsilon G k * F.pairing (f i) (f j))
    else if i = j then -(epsilon G k * b i) else 0
  have diag (i) : C i i = -(epsilon G k * b i) := by simp [C]
  have tri (i j) (hji : j < i) : C i j = 0 := by simp [C,hji.not_gt,hji.ne']
  let v := fun j => ∑ i, rightMul (e i) (C i j)
  let w := fun j => f j + v j
  have ev (i j) : F.pairing (e i) (v j) = 0 := by
    simp [v,h.sumR,h.mul_right,ee]
  have fv (i j) : F.pairing (f i) (v j) = epsilon G k * C i j := by
    have fe (l) : F.pairing (f i) (e l) = epsilon G k * bar (if l = i then 1 else 0) :=
      (h.hermitian _ _).trans (by rw [dual])
    simp [v,h.sumR,h.mul_right,fe,apply_ite bar,mul_ite,ite_mul]
  have vv (i j) : F.pairing (v i) (v j) = 0 :=
    h.isoSpan e ee (fun l => C l i) (fun l => C l j)
  have ww (i j) : F.pairing (w i) (w j) =
      F.pairing (f i) (f j) + epsilon G k * C i j + bar (C j i) := by
    dsimp [w]
    rw [h.add_left,h.add_right,h.add_right,vv,add_zero,fv,h.hermitian (f j) (v i),fv,
      bar_mul,bar_eps,eps_comm,eps_cancel]
  have off (i j) (hij : i < j) : F.pairing (w i) (w j) = 0 := by
    rw [ww,tri _ _ hij,show C i j = _ from
      (ite_eq_left hij : (if i < j then -(epsilon G k * F.pairing (f i) (f j))
       else if i = j then -(epsilon G k * b i) else 0) = _)]
    simp
  refine ⟨C,tri,upperBlock_mem C,standard_basis h _ (simple_mul hb (simple_el (upperBlock_mem C)))
    e w (fun i r => (upper_cols B C i r).1.trans (be i r)) ?_ ee eq ?_ ?_ ?_⟩
  · intro i r
    rw [(upper_cols B C i r).2]
    simp only [w,v,f,Pi.add_apply,Finset.sum_apply,rightMul_apply,be]
  · intro i j
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact off i j hij
    · rw [ww,diag,h.diagonal _ _ (hb' i),mul_neg,eps_cancel,map_neg,bar_mul,bar_eps,eps_comm]
      abel
    · rw [h.hermitian,off j i hji,map_zero,mul_zero]
  · intro i
    have hv : F.refinement (v i) = 0 := h.isoRef e ee eq (fun l => C l i)
    dsimp [w]
    rw [h.polar,hv,fv,diag,mul_neg,eps_cancel,map_neg,hb',add_zero,add_neg_cancel]
  · intro i j
    dsimp [w]
    rw [h.add_right,ev,add_zero,dual]

open private integral from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_2

theorem simple_one : Simple (1 : FiniteGL (Lambda G) n) := simple_el (Subgroup.one_mem _)

theorem simple_neg {A : FiniteGL (Lambda G) n} (ha : Simple A) : Simple (-A) := by
  have h : Simple (-1 : FiniteGL (Lambda G) n) := by
    have he : (-1 : FiniteGL (Lambda G) n) =
        FiniteGL.map (Int.castRingHom (Lambda G)) n (-1) := by
      apply Units.ext
      ext i j : 1
      change (- (1 : Matrix (Fin n) (Fin n) (Lambda G))) i j =
        Int.castRingHom (Lambda G) ((- (1 : Matrix (Fin n) (Fin n) ℤ)) i j)
      simp [Matrix.one_apply,apply_ite]
    rw [he]
    exact integral _
  simpa using simple_mul h ha

theorem simple_inv {A : FiniteGL (Lambda G) n} (ha : Simple A) : Simple A⁻¹ := by
  change WhiteheadGroup.mk G (KOne.of (StableGL.ofFinite n A)) = 1 at ha
  change WhiteheadGroup.mk G (KOne.of (StableGL.ofFinite n A⁻¹)) = 1
  rw [map_inv,map_inv,map_inv,ha,inv_one]

theorem rep_conj (a b c : Lambda G) (h : project k b = project k c) :
    project k (bar a * b * a) = project k (bar a * c * a) := by
  obtain ⟨f,hf⟩ := descentProof G k a
  rw [← hf,← hf,h]

theorem rep_diag (b c : Lambda G) (h : project k b = project k c) :
    b + epsilon G k * bar b = c + epsilon G k * bar c := by
  obtain ⟨f,hf,_⟩ := symmetrizeProof G k
  rw [← hf,← hf,h]

theorem negative_valid (F : SimpleForm G k n) :
    QuadraticLaws (negative F.val) ∧ SimpleAdjoint (negative F.val) := by
  obtain ⟨h,A,ha,hs⟩ := F.property
  refine ⟨?_, -A, ?_, simple_neg hs⟩
  · constructor <;> intros <;> dsimp [negative] at *
    · rw [h.add_right]; abel
    · rw [h.mul_right,neg_mul]
    · rw [h.add_left]; abel
    · rw [h.mul_left,mul_neg]
    · rw [h.hermitian,map_neg,mul_neg]
    · rw [h.polar,map_neg]; abel
    · rename_i x a b hb
      rw [h.conjugate x a (-b) (by rw [map_neg,hb,neg_neg]),mul_neg,neg_mul,map_neg,neg_neg]
    · rename_i x b hb
      rw [h.diagonal x (-b) (by rw [map_neg,hb,neg_neg]),map_neg,mul_neg]
      abel
  · change -A.val = _
    rw [ha]
    rfl

theorem orth_laws {F : Form G k n} {H : Form G k m}
    (h : QuadraticLaws F) (t : QuadraticLaws H) : QuadraticLaws (orthogonal F H) := by
  have add (x y : Columns G (n+m)) {l} (i : Fin l → Fin (n+m)) :
      (x+y) ∘ i = x ∘ i + y ∘ i := rfl
  have mul (x : Columns G (n+m)) (a) {l} (i : Fin l → Fin (n+m)) :
      rightMul x a ∘ i = rightMul (x ∘ i) a := rfl
  constructor
  · intros; simp only [orthogonal,add,h.add_right,t.add_right]; abel
  · intros; simp only [orthogonal,mul,h.mul_right,t.mul_right,add_mul]
  · intros; simp only [orthogonal,add,h.add_left,t.add_left]; abel
  · intros; simp only [orthogonal,mul,h.mul_left,t.mul_left,mul_add]
  · intro x y
    dsimp [orthogonal]
    rw [h.hermitian,t.hermitian,map_add,mul_add]
  · intros; simp only [orthogonal,add,h.polar,t.polar,map_add]; abel
  · intro x a b hb
    obtain ⟨c,hc⟩ := QuotientAddGroup.mk'_surjective (relations G k)
      (F.refinement (x ∘ Fin.castAdd m))
    obtain ⟨d,hd⟩ := QuotientAddGroup.mk'_surjective (relations G k)
      (H.refinement (x ∘ Fin.natAdd n))
    have he : project k b = project k (c+d) := hb.trans (by rw [map_add]; exact congrArg₂ (·+·) hc.symm hd.symm)
    simp only [orthogonal,mul,h.conjugate _ _ _ hc,t.conjugate _ _ _ hd,rep_conj a b _ he,
      mul_add,add_mul,map_add]
  · intro x b hb
    obtain ⟨c,hc⟩ := QuotientAddGroup.mk'_surjective (relations G k)
      (F.refinement (x ∘ Fin.castAdd m))
    obtain ⟨d,hd⟩ := QuotientAddGroup.mk'_surjective (relations G k)
      (H.refinement (x ∘ Fin.natAdd n))
    have he : project k b = project k (c+d) := hb.trans (by rw [map_add]; exact congrArg₂ (·+·) hc.symm hd.symm)
    dsimp [orthogonal]
    rw [h.diagonal _ _ hc,t.diagonal _ _ hd,rep_diag _ _ he,map_add,mul_add]
    abel

@[simp] theorem left_unit (i : Fin n) :
    unitColumn G (Fin.castAdd m i) ∘ Fin.castAdd m = unitColumn G i := by
  funext r
  simp [unitColumn,Pi.single_apply]
@[simp] theorem left_zero (i : Fin n) :
    unitColumn G (Fin.castAdd m i) ∘ Fin.natAdd n = 0 := by
  funext r
  have h : Fin.natAdd n r ≠ Fin.castAdd m i := fun e => Sum.inr_ne_inl (finSumFinEquiv.injective e)
  simp only [Function.comp_apply,unitColumn,Pi.single_apply,h,↓reduceIte,Pi.zero_apply]
@[simp] theorem right_unit (j : Fin m) :
    unitColumn G (Fin.natAdd n j) ∘ Fin.natAdd n = unitColumn G j := by
  funext r
  simp [unitColumn,Pi.single_apply]
@[simp] theorem right_zero (j : Fin m) :
    unitColumn G (Fin.natAdd n j) ∘ Fin.castAdd m = 0 := by
  funext r
  have h : Fin.castAdd m r ≠ Fin.natAdd n j := fun e => Sum.inl_ne_inr (finSumFinEquiv.injective e)
  simp only [Function.comp_apply,unitColumn,Pi.single_apply,h,↓reduceIte,Pi.zero_apply]

theorem orth_valid (F : SimpleForm G k n) (H : SimpleForm G k m) :
    QuadraticLaws (orthogonal F.val H.val) ∧ SimpleAdjoint (orthogonal F.val H.val) := by
  obtain ⟨h,A,ha,hs⟩ := F.property
  obtain ⟨t,B,hb,ht⟩ := H.property
  refine ⟨orth_laws h t,blockDiagonal A B,?_,simple_block hs ht⟩
  rw [block_val,ha,hb]
  apply Matrix.ext
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [block_apply,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
      gram,Matrix.of_apply,orthogonal,left_unit,right_unit,left_zero,right_zero] <;>
    simp [h.zeroL,h.zeroR,t.zeroL,t.zeroR]

theorem hyp_laws (G : Type u) [Group G] (k n : ℕ) : QuadraticLaws (hyperbolic G k n) := by
  have ar (x y z : Columns G (n+n)) : crossTerm x (y+z) = crossTerm x y + crossTerm x z := by
    simp [crossTerm,mul_add,Finset.sum_add_distrib]
  have al (x y z : Columns G (n+n)) : crossTerm (x+y) z = crossTerm x z + crossTerm y z := by
    simp [crossTerm,add_mul,Finset.sum_add_distrib]
  have mr (x y : Columns G (n+n)) (a) : crossTerm x (rightMul y a) = crossTerm x y * a := by
    simp [crossTerm,rightMul_apply,Finset.sum_mul,mul_assoc]
  have ml (x y : Columns G (n+n)) (a) : crossTerm (rightMul x a) y = bar a * crossTerm x y := by
    simp [crossTerm,rightMul_apply,bar_mul,Finset.mul_sum,mul_assoc]
  constructor
  · intros; simp only [hyperbolic,ar,al,map_add,mul_add]; abel
  · intros; simp only [hyperbolic,mr,ml,bar_mul,bar_bar,add_mul,mul_assoc]
  · intros; simp only [hyperbolic,ar,al,map_add,mul_add]; abel
  · intro x y a
    simp only [hyperbolic,mr,ml,bar_mul,mul_add]
    rw [← mul_assoc (bar a),eps_comm,mul_assoc]
  · intro x y
    simp only [hyperbolic,map_add,bar_mul,bar_eps,bar_bar,mul_add,eps_comm,eps_cancel,add_comm]
  · intros; simp only [hyperbolic,al,ar,map_add,proj_eps]; abel
  · intro x a b hb
    simp only [hyperbolic,ml,mr,← mul_assoc]
    exact rep_conj a _ _ hb.symm
  · intro x b hb
    exact rep_diag _ _ hb.symm

theorem block_mul (A B C D E F H I : Matrix (Fin n) (Fin n) (Lambda G)) :
    blockMatrix A B C D * blockMatrix E F H I =
    blockMatrix (A*E+B*H) (A*F+B*I) (C*E+D*H) (C*F+D*I) := by
  let e := Matrix.reindexRingEquiv (Lambda G) (finSumFinEquiv (m:=n) (n:=n))
  change e (Matrix.fromBlocks A B C D) * e (Matrix.fromBlocks E F H I) = _
  rw [← map_mul,Matrix.fromBlocks_multiply]
  rfl

theorem hyp_gram (G : Type u) [Group G] (k n : ℕ) :
    gram (hyperbolic G k n) = blockMatrix 0 1 (epsilon G k • (1 : Matrix (Fin n) (Fin n) (Lambda G))) 0 := by
  have ct (x y : Columns G (n+n)) : crossTerm x y =
      ∑ i, bar ((x ∘ Fin.castAdd n) i) * (y ∘ Fin.natAdd n) i := rfl
  apply Matrix.ext
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [block_apply,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
      gram,Matrix.of_apply,hyperbolic,ct,left_unit,right_unit,left_zero,right_zero] <;>
    simp [unitColumn,Pi.single_apply,apply_ite bar,mul_ite,Matrix.one_apply,eq_comm]

theorem hyp_valid (G : Type u) [Group G] (k n : ℕ) :
    QuadraticLaws (hyperbolic G k n) ∧ SimpleAdjoint (hyperbolic G k n) := by
  refine ⟨hyp_laws G k n,?_⟩
  rw [SimpleAdjoint,hyp_gram]
  have hw : Simple (whiteheadBlock (1 : FiniteGL (Lambda G) n)) :=
    simple_el (whiteheadBlock_mem _)
  rcases epsCases G k with h|h
  · refine ⟨whiteheadBlock 1 * blockDiagonal (-1 : FiniteGL (Lambda G) n) 1,?_,
      simple_mul hw (simple_block (simple_neg simple_one) simple_one)⟩
    rw [Units.val_mul,whiteheadBlock_val,block_val,block_mul,h]
    simp
  · refine ⟨whiteheadBlock 1,?_,hw⟩
    rw [whiteheadBlock_val,h]
    simp

theorem pairing_col {F : Form G k n} (h : QuadraticLaws F)
    (M : Matrix (Fin n) (Fin n) (Lambda G)) (i j : Fin n) :
    F.pairing (unitColumn G i) (fun r => M r j) = (gram F * M) i j := by
  have hm : (fun r => M r j) = ∑ l, rightMul (unitColumn G l) (M l j) := by
    funext r
    simp [Finset.sum_apply,rightMul_apply,unitColumn,Pi.single_apply,ite_mul]
  rw [hm,h.sumR,Matrix.mul_apply]
  simp only [h.mul_right,gram,Matrix.of_apply]

theorem diagonal_lag (F : SimpleForm G k n) :
    BasedLagrangian (orthogonal F.val (negative F.val))
      (fun i => Fin.append (unitColumn G i) (unitColumn G i)) := by
  obtain ⟨h,A,ha,hs⟩ := F.property
  let B := lowerBlock (1 : Matrix (Fin n) (Fin n) (Lambda G)) *
    blockDiagonal (1 : FiniteGL (Lambda G) n) (-A⁻¹)
  have hb : Simple B := simple_mul (simple_el (lowerBlock_mem _))
    (simple_block simple_one (simple_neg (simple_inv hs)))
  have bv : B.val = blockMatrix 1 0 1 (-A.inv) := by
    unfold B
    rw [Units.val_mul,lower_val,block_val,block_mul]
    simp
  have l (x y : Columns G n) : Fin.append x y ∘ Fin.castAdd n = x :=
    funext (Fin.append_left x y)
  have r (x y : Columns G n) : Fin.append x y ∘ Fin.natAdd n = y :=
    funext (Fin.append_right x y)
  refine ⟨?_,?_,B,hb,?_,?_⟩
  · intros; simp [orthogonal,negative,l,r]
  · intros; simp [orthogonal,negative,l,r]
  · intro i t
    induction t using Fin.addCases <;>
      simp only [bv,block_apply,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
        Fin.append_left,Fin.append_right] <;> simp [unitColumn,Pi.single_apply,Matrix.one_apply]
  · intro i j
    have bl : (fun t => B.val t (Fin.natAdd n j)) ∘ Fin.castAdd n = 0 := by
      funext t
      simp only [Function.comp_apply,bv,block_apply,finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,Pi.zero_apply]
    have br : (fun t => B.val t (Fin.natAdd n j)) ∘ Fin.natAdd n =
        fun t => (-A.inv) t j := by
      funext t
      simp only [Function.comp_apply,bv,block_apply,finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₂₂]
    simp only [orthogonal,negative,l,r,bl,br,h.zeroR,zero_add]
    rw [pairing_col h,← ha,Matrix.mul_neg,A.val_inv,Matrix.neg_apply,neg_neg,Matrix.one_apply]

theorem relation_zero {x : FreeAbelianGroup (Objects G k)} (hx : Relator G k x) :
    (QuotientAddGroup.mk x : Even G k) = 0 :=
  by rw [QuotientAddGroup.eq_zero_iff]; exact AddSubgroup.subset_closure hx

theorem class_iso (F H : SimpleForm G k n) (A) (h : SimpleIsometry F.val H.val A) :
    classOf F = classOf H := by
  apply sub_eq_zero.mp
  have h' := relation_zero (Relator.iso F H A h)
  change QuotientAddGroup.mk' _ (generator F - generator H) = 0 at h'
  rw [map_sub] at h'
  exact h'

def sumForm (F : SimpleForm G k n) (H : SimpleForm G k m) : SimpleForm G k (n+m) :=
  ⟨_,orth_valid F H⟩
def hypForm (G : Type u) [Group G] (k n : ℕ) : SimpleForm G k (n+n) :=
  ⟨_,hyp_valid G k n⟩
def negForm (F : SimpleForm G k n) : SimpleForm G k n := ⟨_,negative_valid F⟩

theorem class_sum (F : SimpleForm G k n) (H : SimpleForm G k m) :
    classOf (sumForm F H) = classOf F + classOf H := by
  apply sub_eq_zero.mp
  have h := relation_zero (Relator.sum F H (sumForm F H) rfl)
  change QuotientAddGroup.mk' _ (generator (sumForm F H) - (generator F + generator H)) = 0 at h
  rw [map_sub,map_add] at h
  exact h

theorem class_hyp (G : Type u) [Group G] (k n : ℕ) :
    classOf (hypForm G k n) = 0 := relation_zero (Relator.hyp _ rfl)

theorem class_neg (F : SimpleForm G k n) : classOf (negForm F) = -classOf F := by
  obtain ⟨ee,eq,B,hb,be,dual⟩ := diagonal_lag F
  let D := sumForm F (negForm F)
  obtain ⟨C,_,_,iso⟩ := correctionProof G D.val D.property.1 _ ee eq B hb be dual
  have hz := class_iso (hypForm G k n) D _ iso
  rw [class_hyp,show D = sumForm F (negForm F) from rfl,class_sum] at hz
  exact eq_neg_of_add_eq_zero_right hz.symm

theorem class_surjective (G : Type u) [Group G] (k : ℕ) :
    Function.Surjective (fun F : Objects G k => classOf F.2) := by
  intro x
  induction x using QuotientAddGroup.induction_on with | _ a =>
  induction a using FreeAbelianGroup.induction_on with
  | zero => exact ⟨⟨_,hypForm G k 0⟩,(class_hyp G k 0).trans (map_zero (QuotientAddGroup.mk' _)).symm⟩
  | of F => exact ⟨F,rfl⟩
  | neg F _ =>
    refine ⟨⟨_,negForm F.2⟩,?_⟩
    exact (class_neg F.2).trans (map_neg (QuotientAddGroup.mk' _) (generator F.2)).symm
  | add a b ha hb =>
    obtain ⟨F,hf⟩ := ha
    obtain ⟨H,hh⟩ := hb
    refine ⟨⟨_,sumForm F.2 H.2⟩,?_⟩
    exact (class_sum F.2 H.2).trans ((congrArg₂ (·+·) hf hh).trans
      (map_add (QuotientAddGroup.mk' _) a b).symm)

theorem groupLawsProof : AlgebraSpec.groupLaws.{u} := by
  intro G _ k
  exact ⟨fun n => ⟨hypForm G k n,rfl,class_hyp G k n⟩,
    fun F H => ⟨sumForm F H,rfl,class_sum F H⟩,
    fun F H A => class_iso F H A,
    fun F => ⟨negForm F,rfl,diagonal_lag F,class_neg F⟩,
    class_surjective G k⟩

namespace Comparison


def join (x y : Objects G k) : Objects G k := ⟨_, sumForm x.2 y.2⟩
def plane (G : Type u) [Group G] (k n : ℕ) : Objects G k := ⟨_,hypForm G k n⟩

inductive Iso : Objects G k → Objects G k → Prop
  | mk {n : ℕ} {F H : SimpleForm G k n} {A : FiniteGL (Lambda G) n} (h : SimpleIsometry F.val H.val A) :
    Iso ⟨n,F⟩ ⟨n,H⟩

theorem refl (x : Objects G k) : Iso x x := by
  exact .mk (A := 1) ⟨simple_one, by simp, by simp⟩

theorem symm {x y : Objects G k} (h : Iso x y) : Iso y x := by
  cases h with
  | @mk n F H A h =>
    have inv (x : Columns G n) : A.val *ᵥ ((A⁻¹).val *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    refine .mk (A := A⁻¹) ⟨simple_inv h.1,fun x y => ?_,fun x => ?_⟩
    · exact (h.2.1 _ _).symm.trans (by rw [inv,inv])
    · exact (h.2.2 _).symm.trans (by rw [inv])

theorem trans {x y z : Objects G k} (h : Iso x y) (l : Iso y z) : Iso x z := by
  cases h with
  | @mk n F H A h =>
    cases l with
    | @mk _ _ D B l =>
      refine .mk (A := B*A) ⟨simple_mul l.1 h.1,fun x y => ?_,fun x => ?_⟩
      · simp only [Units.val_mul, ← Matrix.mulVec_mulVec,l.2.1,h.2.1]
      · simp only [Units.val_mul, ← Matrix.mulVec_mulVec,l.2.2,h.2.2]

def isoSetoid (G : Type u) [Group G] (k : ℕ) : Setoid (Objects G k) :=
  ⟨Iso, refl, symm, trans⟩

theorem blockAction (A : FiniteGL (Lambda G) n) (B : FiniteGL (Lambda G) m)
    (x : Columns G (n+m)) :
    ((blockDiagonal A B).val *ᵥ x) ∘ Fin.castAdd m = A.val *ᵥ (x ∘ Fin.castAdd m) ∧
    ((blockDiagonal A B).val *ᵥ x) ∘ Fin.natAdd n = B.val *ᵥ (x ∘ Fin.natAdd n) := by
  constructor <;> funext i <;>
    simp only [Function.comp_apply,Matrix.mulVec,dotProduct,block_val] <;>
    rw [Fin.sum_univ_add] <;> simp [block_apply]

theorem congr {x y z w : Objects G k} (h : Iso x y) (l : Iso z w) :
    Iso (join x z) (join y w) := by
  cases h with
  | @mk n F H A h =>
    cases l with
    | @mk m D E B l =>
      refine .mk (A := blockDiagonal A B) ⟨simple_block h.1 l.1,fun x y => ?_,fun x => ?_⟩ <;>
        simp only [sumForm,orthogonal,(blockAction A B _).1,(blockAction A B _).2,
          h.2.1,h.2.2,l.2.1,l.2.2]

theorem permute {F : SimpleForm G k n} {H : SimpleForm G k m}
    (e : Fin m ≃ Fin n)
    (p : ∀ x y, H.val.pairing (x ∘ e) (y ∘ e) = F.val.pairing x y)
    (q : ∀ x, H.val.refinement (x ∘ e) = F.val.refinement x) :
    Iso ⟨n,F⟩ ⟨m,H⟩ := by
  have he : m = n := by simpa using Fintype.card_congr e
  subst m
  let A := FiniteGL.map (Int.castRingHom (Lambda G)) n (MatrixCriterion.perm e)
  have act (x : Columns G n) : A.val *ᵥ x = x ∘ e := by
    funext i
    change (∑ j, Int.castRingHom (Lambda G) (e.toPEquiv.toMatrix i j : ℤ) * x j) = x (e i)
    simp [PEquiv.toMatrix_apply,apply_ite]
  refine .mk (A := A) ⟨integral _,?_,?_⟩ <;> simp only [act,p,q,implies_true]

theorem commute (x y : Objects G k) : Iso (join x y) (join y x) := by
  apply permute (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv))
  · intro a b
    simp [sumForm,orthogonal,Function.comp_def,add_comm]
  · intro a
    simp [sumForm,orthogonal,Function.comp_def,add_comm]

theorem associate (x y z : Objects G k) :
    Iso (join (join x y) z) (join x (join y z)) := by
  let e : Fin (x.1+(y.1+z.1)) ≃ Fin ((x.1+y.1)+z.1) :=
    finSumFinEquiv.symm.trans <| (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans <|
      (Equiv.sumAssoc _ _ _).symm.trans <|
      (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  apply permute e
  · intro a b
    simp [e,join,sumForm,orthogonal,Function.comp_def,add_assoc]
  · intro a
    simp [e,join,sumForm,orthogonal,Function.comp_def,add_assoc]

theorem empty (x : Objects G k) : Iso (join x (plane G k 0)) x := by
  apply permute (Equiv.refl _)
  · intro a b
    simp [plane,hypForm,hyperbolic,crossTerm,sumForm,orthogonal]
    rfl
  · intro a
    simp [plane,hypForm,hyperbolic,crossTerm,sumForm,orthogonal]
    rfl

theorem combine (G : Type u) [Group G] (k n m : ℕ) :
    Iso (join (plane G k n) (plane G k m)) (plane G k (n+m)) := by
  let e : Fin ((n+m)+(n+m)) ≃ Fin ((n+n)+(m+m)) :=
    finSumFinEquiv.symm.trans <| (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans <|
      (Equiv.sumSumSumComm _ _ _ _).trans <|
      (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv
  have c (a b : Columns G ((n+n)+(m+m))) :
      crossTerm (a ∘ e) (b ∘ e) =
        crossTerm (a ∘ Fin.castAdd (m+m)) (b ∘ Fin.castAdd (m+m)) +
        crossTerm (a ∘ Fin.natAdd (n+n)) (b ∘ Fin.natAdd (n+n)) := by
    unfold crossTerm
    rw [Fin.sum_univ_add]
    simp [e,Equiv.sumSumSumComm,-Fin.natAdd_eq_addNat]
  apply permute e
  · intro a b
    simp only [plane,hypForm,sumForm,orthogonal,hyperbolic,c,map_add,mul_add]
    abel
  · intro a
    simp only [plane,hypForm,sumForm,orthogonal,hyperbolic,c,map_add]

/-- First keep track of actual isometry, before stabilization. -/
abbrev Classes (G : Type u) [Group G] (k : ℕ) := Quotient (isoSetoid G k)
def rep (x : Objects G k) : Classes G k := Quotient.mk _ x

theorem sound {x y : Objects G k} (h : Iso x y) : rep x = rep y := Quotient.sound h

instance : Add (Classes G k) where
  add := Quotient.lift₂ (fun x y => rep (join x y))
    (fun _ _ _ _ h l => sound (congr h l))
instance : Zero (Classes G k) := ⟨rep (plane G k 0)⟩

instance : AddCommMonoid (Classes G k) where
  add_comm := by
    rintro ⟨x⟩ ⟨y⟩
    exact sound (commute x y)
  add_assoc := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    exact sound (associate x y z)
  add_zero := by
    rintro ⟨x⟩
    exact sound (empty x)
  zero_add := by
    rintro ⟨x⟩
    exact sound (trans (commute _ _) (empty x))
  nsmul := nsmulRec

def hyp (G : Type u) [Group G] (k : ℕ) : ℕ →+ Classes G k where
  toFun n := rep (plane G k n)
  map_zero' := rfl
  map_add' n m := (sound (combine G k n m)).symm

def stable (G : Type u) [Group G] (k : ℕ) : AddCon (Classes G k) where
  r x y := ∃ a b, x + hyp G k a = y + hyp G k b
  iseqv := by
    constructor
    · exact fun x => ⟨0,0,rfl⟩
    · rintro x y ⟨a,b,h⟩
      exact ⟨b,a,h.symm⟩
    · rintro x y z ⟨a,b,h⟩ ⟨c,d,l⟩
      exact ⟨a+c,d+b,by rw [map_add,map_add,← add_assoc,h,add_right_comm,l,add_assoc]⟩
  add' := by
    rintro x y z w ⟨a,b,h⟩ ⟨c,d,l⟩
    exact ⟨a+c,b+d,by rw [map_add,map_add,add_add_add_comm x, h,l,add_add_add_comm]⟩

def imageOf (x : Objects G k) := (stable G k).mk' (rep x)

theorem hyp_zero (G : Type u) [Group G] (k n : ℕ) : imageOf (plane G k n) = 0 := by
  change (stable G k).mk' (hyp G k n) = 0
  rw [← map_zero (stable G k).mk']
  apply (stable G k).eq.mpr
  exact ⟨0,n,by simp⟩

theorem inverse_exists (x : (stable G k).Quotient) : ∃ y, y + x = 0 := by
  obtain ⟨q,rfl⟩ := AddCon.mk'_surjective (c := stable G k) x
  obtain ⟨⟨n,F⟩,rfl⟩ := Quotient.exists_rep q
  refine ⟨imageOf ⟨_,negForm F⟩,?_⟩
  rw [add_comm]
  obtain ⟨ee,eq,B,hb,be,dual⟩ := diagonal_lag F
  let D := sumForm F (negForm F)
  obtain ⟨C,_,_,iso⟩ := correctionProof G D.val D.property.1 _ ee eq B hb be dual
  have hh : Iso (plane G k n) ⟨_,D⟩ := .mk iso
  exact (congrArg (stable G k).mk' (sound hh)).symm.trans (hyp_zero G k n)

local instance : Neg (stable G k).Quotient := ⟨fun x => (inverse_exists x).choose⟩
local instance : AddCommGroup (stable G k).Quotient where
  neg_add_cancel x := (inverse_exists x).choose_spec
  zsmul := zsmulRec

theorem kernel :
    AddSubgroup.closure {x | Relator G k x} ≤
      (FreeAbelianGroup.lift (imageOf (G := G) (k := k))).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  apply AddMonoidHom.mem_ker.mpr
  cases hx with
  | iso F H A h =>
    rw [map_sub,sub_eq_zero]
    simp only [generator,FreeAbelianGroup.lift_apply_of]
    exact congrArg (stable G k).mk' (sound (.mk h))
  | sum F H D h =>
    have hd : D = sumForm F H := Subtype.ext h
    subst D
    rw [map_sub,sub_eq_zero,map_add]
    simp only [generator,FreeAbelianGroup.lift_apply_of]
    rfl
  | @hyp n D h =>
    have hd : D = hypForm G k n := Subtype.ext h
    subst D
    rw [generator,FreeAbelianGroup.lift_apply_of]
    exact hyp_zero G k n

theorem comparison {x y : Objects G k} (h : Iso x y) :
    ∃ (p : x.1 = y.1) (A : FiniteGL (Lambda G) y.1),
      SimpleIsometry (p ▸ x.2.val : Form G k y.1) y.2.val A := by
  cases h with
  | mk h => exact ⟨rfl,_,h⟩

theorem ofComparison {n m : ℕ} (F : SimpleForm G k n) (H : SimpleForm G k m)
    (p : n = m) (A : FiniteGL (Lambda G) m)
    (h : SimpleIsometry (p ▸ F.val : Form G k m) H.val A) :
    classOf F = classOf H := by
  subst m
  exact class_iso F H A h

/-- The comparison map kills every defining relator. Equality in the
presentation therefore gives actual isometry after adding planes. -/
theorem realize (F : SimpleForm G k n) (H : SimpleForm G k m)
    (h : classOf F = classOf H) :
    ∃ a b, Iso (join ⟨n,F⟩ (plane G k a)) (join ⟨m,H⟩ (plane G k b)) := by
  let f := QuotientAddGroup.lift (AddSubgroup.closure {x | Relator G k x})
    (FreeAbelianGroup.lift imageOf) (fun _ hx => kernel hx)
  have hh := congrArg f h
  change FreeAbelianGroup.lift imageOf (generator F) =
    FreeAbelianGroup.lift imageOf (generator H) at hh
  simp only [generator,FreeAbelianGroup.lift_apply_of] at hh
  obtain ⟨a,b,he⟩ := (stable G k).eq.mp hh
  have hi : Iso (join ⟨n,F⟩ (plane G k a)) (join ⟨m,H⟩ (plane G k b)) :=
    Quotient.exact he
  exact ⟨a,b,hi⟩

end Comparison

open Comparison in
theorem hyperbolic_of_class_zero (F : SimpleForm G k n) (h : classOf F = 0) :
    ∃ (a b : ℕ) (p : n + (a+a) = b+b) (A : FiniteGL (Lambda G) (b+b)),
      SimpleIsometry (p ▸ orthogonal F.val (hyperbolic G k a) : Form G k (b+b))
        (hyperbolic G k b) A := by
  obtain ⟨a,b,hi⟩ := realize F (hypForm G k 0) (h.trans (class_hyp G k 0).symm)
  have hz : Iso (join (plane G k 0) (plane G k b)) (plane G k b) :=
    Comparison.trans (commute _ _) (empty _)
  exact ⟨a,b,comparison (Comparison.trans hi hz)⟩

open Comparison in
theorem classificationProof : AlgebraSpec.classification.{u} := by
  intro G _ k n m F H
  constructor
  · intro h
    obtain ⟨a,b,hi⟩ := realize F H h
    exact ⟨a,b,comparison hi⟩
  · rintro ⟨a,b,p,A,h⟩
    have hh := ofComparison (sumForm F (hypForm G k a)) (sumForm H (hypForm G k b)) p A h
    simpa only [class_sum,class_hyp,add_zero] using hh

end IndexGeometry.TOP08.Quadratic
