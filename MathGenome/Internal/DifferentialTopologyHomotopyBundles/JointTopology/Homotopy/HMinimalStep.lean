import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMinimalStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFreeAlgebra

noncomputable section
namespace JointTopology.Homotopy.PL.Step
open HFreeAlgebra
universe u v w
variable {B : CDGA.{u}} {A : CDGA.{v}}
set_option maxHeartbeats 800000

theorem primitive {i : ℕ} {x : A} (hx : x ∈ A.grade (i+1)) (he : Exact A x) :
    ∃ a ∈ A.grade i, A.d a = x := by
  obtain ⟨a,rfl⟩ := he
  refine ⟨_, ((DirectSum.decompose A.grade a) i).property, ?_⟩
  suffices A.d ((DirectSum.decompose A.grade a) i) =
      ((DirectSum.decompose A.grade (A.d a)) (i+1)).val from
    this.trans (DirectSum.decompose_of_mem_same _ hx)
  clear hx
  induction a using DirectSum.Decomposition.inductionOn A.grade with
  | zero => simp
  | add x y h k => simp [DirectSum.decompose_add, h,k]
  | @homogeneous j x =>
    by_cases h : j = i
    · subst j
      rw [DirectSum.decompose_of_mem_same _ x.property,
        DirectSum.decompose_of_mem_same _ (A.degree x.property)]
    · rw [DirectSum.decompose_of_mem_ne _ x.property h,map_zero,
        DirectSum.decompose_of_mem_ne _ (A.degree x.property) (by omega)]

/- A pair (b,a) prescribes the differential b and the image a of one new
   generator. The pairs with b = 0 account for missing cohomology classes.
   Modulo trivial pairs, projection to [b] hits the next kernel. Choosing a
   complement at once allows arbitrary lifts of a basis of that kernel. -/
def Good (f : CDGA.Hom B A) (n : ℕ) : Submodule ℚ (B × A) where
  carrier := {p | p.1 ∈ B.grade (n+1) ∧ B.d p.1 = 0 ∧ p.2 ∈ A.grade n ∧
    f.toAlgHom p.1 = A.d p.2}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨a,b,c,d⟩ ⟨e,h,i,j⟩
    exact ⟨add_mem a e,by simp [b,h],add_mem c i,by simp [d,j]⟩
  smul_mem' := by
    rintro r x ⟨a,b,c,d⟩
    exact ⟨Submodule.smul_mem _ r a,by simp [b],Submodule.smul_mem _ r c,by simp [d]⟩

def trivialPairs (f : CDGA.Hom B A) (n : ℕ) : Submodule ℚ (B × A) where
  carrier := {p | ∃ x ∈ B.grade n, B.d x = p.1 ∧ Exact A (p.2 - f.toAlgHom x)}
  zero_mem' := ⟨0,zero_mem _,map_zero _,0,by simp⟩
  add_mem' := by
    rintro x y ⟨a,b,c,u,d⟩ ⟨e,h,i,v,j⟩
    exact ⟨a+e,add_mem b h,by simp [c,i],u+v,by simp [d,j]; abel⟩
  smul_mem' := by
    rintro r x ⟨a,b,c,u,d⟩
    exact ⟨r • a,Submodule.smul_mem _ r b,by simp [c],r • u,by simp [d,smul_sub]⟩

/- Projection to the first component has finite-dimensional target. On
   its kernel the second component gives an injective cohomology class map. -/
theorem pairsFinite (f : CDGA.Hom B A) (n : ℕ)
    [FiniteDimensional ℚ (B.grade (n+1))] [FiniteDimensional ℚ (A.cohomologyGrade n)]
    (W : Submodule ℚ (B × A)) (hw : W ≤ Good f n) (hd : Disjoint (trivialPairs f n) W) :
    FiniteDimensional ℚ W := by
  let p : W →ₗ[ℚ] B.grade (n+1) :=
    ((LinearMap.fst ℚ B A).comp W.subtype).codRestrict _ (fun x => (hw x.property).1)
  have hp (x : LinearMap.ker p) : x.val.val.1 = 0 := congrArg Subtype.val
    (show p x.val = 0 from x.property)
  let q : LinearMap.ker p →ₗ[ℚ] A.cycles :=
    ((LinearMap.snd ℚ B A).comp (W.subtype.comp (LinearMap.ker p).subtype)).codRestrict A.cycles.toSubmodule
      (fun x => by
        change A.d x.val.val.2 = 0
        rw [← (hw x.val.property).2.2.2,hp,map_zero])
  let r : LinearMap.ker p →ₗ[ℚ] A.cohomologyGrade n :=
    ((Ideal.Quotient.mkₐ ℚ A.boundaries).toLinearMap.comp q).codRestrict _
      (fun x => ⟨q x,(hw x.val.property).2.2.1,rfl⟩)
  obtain ⟨s,hs⟩ := r.exists_extend
  apply FiniteDimensional.of_injective (p.prod s)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h : p x = 0 := congrArg Prod.fst hx
  let z : LinearMap.ker p := ⟨x,h⟩
  have hz : r z = 0 := (LinearMap.congr_fun hs z).symm.trans (congrArg Prod.snd hx)
  have hq : Ideal.Quotient.mk A.boundaries (q z) = 0 := congrArg Subtype.val hz
  have he : Exact A x.val.2 := Ideal.Quotient.eq_zero_iff_mem.mp hq
  apply Subtype.ext
  exact Submodule.disjoint_def.mp hd x.val
    ⟨0,zero_mem _,(map_zero _).trans (hp z).symm,by simpa using he⟩ x.property

structure Choices (f : CDGA.Hom B A) (n : ℕ) (E : Type) [AddCommGroup E] [Module ℚ E] where
  b : E →ₗ[ℚ] B
  a : E →ₗ[ℚ] A
  good : ∀ x, (b x,a x) ∈ Good f n
  independent : ∀ x, (b x,a x) ∈ trivialPairs f n → x = 0
  span : ∀ p ∈ Good f n, ∃ x, p - (b x,a x) ∈ trivialPairs f n

theorem choices (f : CDGA.Hom B A) (n : ℕ)
    [FiniteDimensional ℚ (B.grade (n+1))] [FiniteDimensional ℚ (A.cohomologyGrade n)] :
    ∃ k, Nonempty (Choices f n (Fin k → ℚ)) := by
  let P := Good f n
  let U := trivialPairs f n
  obtain ⟨L,hL⟩ := (U ⊓ P).exists_isCompl
  let W := P ⊓ L
  have hd : Disjoint U W := Submodule.disjoint_def.mpr fun x hx hxw =>
    Submodule.disjoint_def.mp hL.disjoint x ⟨hx,hxw.1⟩ hxw.2
  let := pairsFinite f n W inf_le_left hd
  let e := (Module.finBasis ℚ W).equivFun.symm
  let t := W.subtype.comp e.toLinearMap
  refine ⟨_,⟨⟨(LinearMap.fst ℚ B A).comp t,(LinearMap.snd ℚ B A).comp t,
    fun x => (e x).property.1,?_,?_⟩⟩⟩
  · intro x hx
    apply e.injective
    rw [map_zero]
    exact Subtype.ext (Submodule.disjoint_def.mp hd _ hx (e x).property)
  · intro p hp
    obtain ⟨y,hy,z,hz,h⟩ := Submodule.mem_sup.mp
      (show p ∈ (U ⊓ P) ⊔ L by rw [hL.sup_eq_top]; trivial)
    have hzp : z ∈ P := by
      rw [← h] at hp
      simpa using P.sub_mem hp hy.2
    let w : W := ⟨z,hzp,hz⟩
    refine ⟨e.symm w,?_⟩
    change p - (e (e.symm w)).val ∈ U
    rw [e.apply_symm_apply]
    change p - z ∈ U
    rw [← h,add_sub_cancel_right]
    exact hy.1

variable {E : Type} [AddCommGroup E] [Module ℚ E] {f : CDGA.Hom B A} {n : ℕ}
  {C : CDGA.{u}} {j : CDGA.Hom B C} {g : CDGA.Hom C A}

structure Attached (q : Choices f n E) (j : CDGA.Hom B C) (g : CDGA.Hom C A) where
  t : E →ₗ[ℚ] C
  deg : ∀ x, t x ∈ C.grade n
  diff : ∀ x, C.d (t x) = j.toAlgHom (q.b x)
  image : ∀ x, g.toAlgHom (t x) = q.a x
  inj : Function.Injective j.toAlgHom
  extendsMap : ∀ x, g.toAlgHom (j.toAlgHom x) = f.toAlgHom x
  split : ∀ i, i ≤ n+1 → ∀ x ∈ C.grade i,
    ∃ y ∈ B.grade i, ∃ z, x = j.toAlgHom y + t z ∧ (i ≠ n → z = 0)

variable {q : Choices f n E}

theorem Attached.onto (T : Attached q j g) (old : ∀ i, i < n → Onto f i)
    (i : ℕ) (hi : i < n+1) : Onto g i := by
  intro a ha da
  by_cases h : i = n
  · subst i
    obtain ⟨z,y,hy,dy,he⟩ := q.span (0,a) ⟨zero_mem _,map_zero _,ha,by simp [da]⟩
    change B.d y = 0 - q.b z at dy
    change Exact A (a - q.a z - f.toAlgHom y) at he
    refine ⟨T.t z + j.toAlgHom y,add_mem (T.deg z) (j.graded hy),?_,?_⟩
    · rw [map_add,T.diff,← j.chain,dy,map_sub,map_zero,zero_sub,add_neg_cancel]
    · rw [map_add,T.image,T.extendsMap,← sub_sub]
      exact he
  obtain ⟨x,hx,dx,he⟩ := old i (by omega) a ha da
  exact ⟨j.toAlgHom x,j.graded hx,by rw [← j.chain,dx,map_zero],by rw [T.extendsMap]; exact he⟩

theorem Attached.injective (T : Attached q j g) (old : ∀ i, i ≤ n → Inj f i)
    (i : ℕ) (hi : i ≤ n+1) : Inj g i := by
  intro x hx dx he
  obtain ⟨y,hy,z,rfl,hz⟩ := T.split i hi x hx
  rw [map_add,T.diff,← j.chain,← map_add] at dx
  have h : B.d y + q.b z = 0 := T.inj (dx.trans (map_zero _).symm)
  rw [map_add,T.image,T.extendsMap] at he
  by_cases hn : i = n
  · subst i
    have hz' : z = 0 := by
      apply q.independent
      refine ⟨-y,neg_mem hy,?_,?_⟩
      · rw [map_neg,eq_neg_of_add_eq_zero_left h,neg_neg]
      · change Exact A (q.a z - f.toAlgHom (-y))
        rw [map_neg,sub_neg_eq_add,add_comm]
        exact he
    subst z
    simp only [map_zero,add_zero] at h he ⊢
    obtain ⟨b,hb⟩ := old n le_rfl y hy h he
    exact ⟨j.toAlgHom b,by rw [← j.chain,hb]⟩
  specialize hz hn
  subst z
  simp only [map_zero,add_zero] at h he ⊢
  by_cases hn' : i ≤ n
  · obtain ⟨b,hb⟩ := old i hn' y hy h he
    exact ⟨j.toAlgHom b,by rw [← j.chain,hb]⟩
  have hi' : i = n+1 := by omega
  subst i
  obtain ⟨a,ha,da⟩ := primitive (f.graded hy) he
  obtain ⟨w,b,_,db,_⟩ := q.span (y,a) ⟨hy,h,ha,da.symm⟩
  change B.d b = y - q.b w at db
  exact ⟨j.toAlgHom b + T.t w,by rw [map_add,T.diff,← j.chain,db,map_sub,sub_add_cancel]⟩

section Algebra
variable (V : ℕ → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]

theorem gradedLift (T : CDGA.{v}) (l : ∀ i, V i →ₗ[ℚ] T)
    (hl : ∀ i x, l i x ∈ T.grade i) :
    ∃ F : Lambda V →ₐ[ℚ] T, (∀ i x, F (generator V i x) = l i x) ∧
      ∀ i a, a ∈ lambdaGrade V i → F a ∈ T.grade i := by
  obtain ⟨F,hF,_⟩ := universal V T l (fun i j x y => T.comm (hl i x) (hl j y))
  refine ⟨F,hF,?_⟩
  intro i a ha
  induction ha using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | smul r _ _ h => rw [map_smul]; exact Submodule.smul_mem _ r h
  | mem a ha =>
    change Monomial V i a at ha
    induction ha with
    | unit => rw [map_one]; exact SetLike.one_mem_graded _
    | cons j x _ ih =>
      rw [map_mul,hF]
      exact SetLike.mul_mem_graded (hl j x) ih

theorem derivExt (T : CDGA.{v}) (F : Lambda V →ₐ[ℚ] T)
    (D L : Lambda V →ₗ[ℚ] T)
    (hd : ∀ i a, a ∈ lambdaGrade V i → ∀ b,
      D (a*b) = D a * F b + ((-1:ℚ)^i) • (F a * D b))
    (hl : ∀ i a, a ∈ lambdaGrade V i → ∀ b,
      L (a*b) = L a * F b + ((-1:ℚ)^i) • (F a * L b))
    (ho : D 1 = L 1) (hg : ∀ i x, D (generator V i x) = L (generator V i x)) :
    ∀ a, D a = L a := by
  intro a
  induction a using DirectSum.Decomposition.inductionOn (lambdaGrade V) with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | @homogeneous i x =>
    obtain ⟨a,ha⟩ := x
    change D a = L a
    induction ha using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => simp [h,k]
    | smul _ _ _ h => simp [h]
    | mem a ha =>
      change Monomial V i a at ha
      induction ha with
      | unit => exact ho
      | cons j x _ ih => rw [hd _ _ (gen_mem V j x),hl _ _ (gen_mem V j x),hg,ih]

theorem leibnizAll (D : Lambda V →ₗ[ℚ] Lambda V)
    (h : IsDifferential (lambdaGrade V) D) (a b : Lambda V) :
    D (a*b) = D a * b + parity (lambdaGrade V) a * D b := by
  induction a using DirectSum.Decomposition.inductionOn (lambdaGrade V) with
  | zero => simp
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add,map_add,add_mul,add_mul]; abel
  | @homogeneous i x =>
    rw [h.2 _ _ x.property,(plain V).parity_mem x.property,smul_mul_assoc]

end Algebra

def Dec (B : CDGA) (n : ℕ) := Submodule.span ℚ
    {z | ∃ i j : ℕ, 2 ≤ i ∧ 2 ≤ j ∧ i+j = n+1 ∧
      ∃ a ∈ B.grade i, ∃ b ∈ B.grade j, z = a*b}

theorem mapDec (F : B →ₐ[ℚ] A) (h : ∀ i x, x ∈ B.grade i → F x ∈ A.grade i)
    {x : B} (hx : x ∈ Dec B n) : F x ∈ Dec A n := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul r _ _ a => rw [map_smul]; exact Submodule.smul_mem _ r a
  | mem x hx =>
    obtain ⟨i,j,a,b,c,y,hy,z,hz,rfl⟩ := hx
    rw [map_mul]
    exact Submodule.subset_span ⟨i,j,a,b,c,_,h _ _ hy,_,h _ _ hz,rfl⟩

abbrev gen (M : Minimal B) (i : ℕ) := M.e.toLinearEquiv.toLinearMap.comp (generator M.V i)
theorem genGrade (M : Minimal B) (i : ℕ) (x : M.V i) : gen M i x ∈ B.grade i :=
  (M.graded _ _).mpr (gen_mem M.V i x)

/- For a minimal algebra the only products needed in homogeneous induction
   have both factors in degrees at least two. -/
theorem pieceInd (M : Minimal B) (P : ℕ → Submodule ℚ B)
    (one : 1 ∈ P 0) (letter : ∀ i x, gen M i x ∈ P i)
    (mul : ∀ i j, 2 ≤ i → 2 ≤ j → ∀ a ∈ B.grade i, a ∈ P i →
      ∀ b ∈ B.grade j, b ∈ P j → a*b ∈ P (i+j)) :
    ∀ i x, x ∈ B.grade i → x ∈ P i := by
  intro i x hx
  obtain ⟨y,rfl⟩ := M.e.surjective x
  replace hx := (M.graded i y).mp hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | smul r _ _ h => rw [map_smul]; exact Submodule.smul_mem _ r h
  | mem y hy =>
    change Monomial M.V i y at hy
    induction hy with
    | unit => rw [map_one]; exact one
    | @cons j w i x hw ih =>
      rw [map_mul]
      by_cases hi : i < 2
      · have := M.low i hi
        rw [Subsingleton.elim x 0,map_zero,map_zero,zero_mul]
        exact zero_mem _
      by_cases hj : j < 2
      · cases hw with
        | unit => rw [map_one,mul_one]; exact letter i x
        | cons k z _ =>
          have := M.low k (by omega)
          rw [Subsingleton.elim z 0,map_zero,zero_mul,map_zero,mul_zero]
          exact zero_mem _
      exact mul i j (by omega) (by omega) _ (genGrade M i x) (letter i x) _
        ((M.graded _ _).mpr (Submodule.subset_span hw)) ih

theorem allDec (M : Minimal B) (high : ∀ i, n ≤ i → Subsingleton (M.V i))
    (x : B) (hx : x ∈ B.grade (n+1)) : x ∈ Dec B n := by
  let P (i : ℕ) : Submodule ℚ B := if i = n+1 then Dec B n else ⊤
  suffices x ∈ P (n+1) by simpa [P] using this
  refine pieceInd M P (by simp [P]) ?_ ?_ _ _ hx
  · intro i y
    by_cases h : i = n+1
    · have := high i (by omega)
      rw [Subsingleton.elim y 0,map_zero]
      exact zero_mem _
    simp [P,h]
  · intro i j hi hj a ha _ b hb _
    by_cases h : i+j = n+1
    · simp only [P,ite_eq_left h]
      exact Submodule.subset_span ⟨i,j,hi,hj,h,a,ha,b,hb,rfl⟩
    simp [P,h]

def splitPiece (j : CDGA.Hom B C) (t : E →ₗ[ℚ] C) (n i : ℕ) : Submodule ℚ C where
  carrier := {x | i ≤ n+1 → ∃ y ∈ B.grade i, ∃ z, x = j.toAlgHom y + t z ∧ (i ≠ n → z = 0)}
  zero_mem' := fun _ => ⟨0,zero_mem _,0,by simp,fun _ => rfl⟩
  add_mem' := by
    intro a b ha hb h
    obtain ⟨x,hx,y,rfl,hy⟩ := ha h
    obtain ⟨z,hz,w,rfl,hw⟩ := hb h
    exact ⟨x+z,add_mem hx hz,y+w,by rw [map_add,map_add]; abel,
      fun hn => by rw [hy hn,hw hn,add_zero]⟩
  smul_mem' := by
    intro r a ha h
    obtain ⟨x,hx,y,rfl,hy⟩ := ha h
    exact ⟨r • x,Submodule.smul_mem _ r hx,r • y,by simp [smul_add],
      fun hn => by rw [hy hn,smul_zero]⟩

theorem splitSmall (N : Minimal C) (t : E →ₗ[ℚ] C)
    (hgen : ∀ i x, gen N i x ∈ splitPiece j t n i)
    (i : ℕ) (hi : i ≤ n+1) (x : C) (hx : x ∈ C.grade i) :
    ∃ y ∈ B.grade i, ∃ z, x = j.toAlgHom y + t z ∧ (i ≠ n → z = 0) := by
  suffices x ∈ splitPiece j t n i from this hi
  refine pieceInd N (splitPiece j t n) (fun _ => ⟨1,SetLike.one_mem_graded _,0,by simp,fun _ => rfl⟩)
    hgen ?_ i x hx
  intro k l hk hl a _ ha b _ hb h
  obtain ⟨u,hu,z,rfl,hz⟩ := ha (by omega)
  obtain ⟨v,hv,w,rfl,hw⟩ := hb (by omega)
  refine ⟨u*v,SetLike.mul_mem_graded hu hv,0,?_,fun _ => rfl⟩
  simp [hz (by omega),hw (by omega)]

abbrev enlarged (M : Minimal B) (n : ℕ) (E : Type) (i : ℕ) :=
  M.V i × (PLift (i = n) → E)

def extra (M : Minimal B) (n : ℕ) (E : Type) [AddCommGroup E] [Module ℚ E] (i : ℕ) :
    enlarged M n E i →ₗ[ℚ] E :=
  if h : i = n then (LinearMap.proj (PLift.up h)).comp (LinearMap.snd ℚ _ _) else 0

theorem extra_zero (M : Minimal B) (i : ℕ) (x : enlarged M n E i) (h : i ≠ n) :
    extra M n E i x = 0 := by simp [extra,h]

theorem extra_old (n : ℕ) (E : Type) [AddCommGroup E] [Module ℚ E] (M : Minimal B) (i : ℕ) (x : M.V i) :
    extra M n E i (x,0) = 0 := by
  by_cases h : i = n <;> simp [extra,h]

def oldGen (M : Minimal B) (n : ℕ) (E : Type) [AddCommGroup E] [Module ℚ E] (i : ℕ) :=
  (generator (enlarged M n E) i).comp (LinearMap.inl ℚ (M.V i) (PLift (i = n) → E))

def newGen (M : Minimal B) (n : ℕ) (E : Type) [AddCommGroup E] [Module ℚ E] :
    E →ₗ[ℚ] Lambda (enlarged M n E) where
  toFun z := generator (enlarged M n E) n (0,fun _ => z)
  map_add' x y := by rw [← map_add]; simp; rfl
  map_smul' r x := by rw [RingHom.id_apply,← map_smul]; simp; rfl

theorem genSum (M : Minimal B) (i : ℕ) (x : enlarged M n E i) :
    generator (enlarged M n E) i x =
      oldGen M n E i x.1 + newGen M n E (extra M n E i x) := by
  by_cases h : i = n
  · subst i
    simp only [oldGen,newGen,LinearMap.comp_apply,LinearMap.inl_apply,LinearMap.coe_mk,
      AddHom.coe_mk,← map_add]
    congr 1
    ext <;> simp [extra]
  rw [extra_zero M i x h,map_zero,add_zero]
  change _ = generator (enlarged M n E) i (x.1,0)
  congr 1
  exact Prod.ext rfl (funext fun e => (h e.down).elim)

theorem inclusion (M : Minimal B) (n : ℕ) (E : Type) [AddCommGroup E] [Module ℚ E] :
    ∃ J : B →ₐ[ℚ] Lambda (enlarged M n E), Function.Injective J ∧
      (∀ i x, x ∈ B.grade i → J x ∈ lambdaGrade (enlarged M n E) i) ∧
      ∀ i x, J (gen M i x) = oldGen M n E i x := by
  let W := enlarged M n E
  obtain ⟨F,hF,dF⟩ := gradedLift M.V (plain W) (oldGen M n E)
    (fun i x => gen_mem W i (x,0))
  obtain ⟨R,hR,_⟩ := gradedLift W (plain M.V)
    (fun i => (generator M.V i).comp (LinearMap.fst ℚ _ _))
    (fun i x => gen_mem M.V i x.1)
  have hr : R.comp F = AlgHom.id ℚ (Lambda M.V) := by
    apply gen_ext M.V
    intro i x
    rw [AlgHom.comp_apply,hF]
    exact hR i (x,0)
  have hf : Function.Injective F := Function.LeftInverse.injective
    (show Function.LeftInverse R F from fun a => DFunLike.congr_fun hr a)
  refine ⟨F.comp M.e.symm.toAlgHom,hf.comp M.e.symm.injective,?_,?_⟩
  · intro i x hx
    exact dF i _ ((M.graded _ _).mp (by simpa using hx : M.e (M.e.symm x) ∈ B.grade i))
  · intro i x
    change F (M.e.symm (M.e _)) = _
    rw [M.e.symm_apply_apply,hF]

theorem chainGen (M : Minimal B) (T : CDGA.{v}) (F : B →ₐ[ℚ] T)
    (hF : ∀ i x, x ∈ B.grade i → F x ∈ T.grade i)
    (D : T →ₗ[ℚ] T) (hd : IsDifferential T.grade D)
    (hg : ∀ i x, F (B.d (gen M i x)) = D (F (gen M i x))) :
    ∀ a, F (B.d a) = D (F a) := by
  intro a
  obtain ⟨x,rfl⟩ := M.e.surjective a
  refine derivExt M.V T (F.comp M.e.toAlgHom)
    (F.toLinearMap.comp (B.d.comp M.e.toLinearEquiv.toLinearMap))
    (D.comp (F.comp M.e.toAlgHom).toLinearMap) ?_ ?_ ?_ hg x
  · intro i a ha b
    change F (B.d (M.e (a*b))) = F (B.d (M.e a)) * F (M.e b) +
      ((-1:ℚ)^i) • (F (M.e a) * F (B.d (M.e b)))
    rw [map_mul,B.leibniz,B.parity_mem ((M.graded i a).mpr ha),smul_mul_assoc,
      map_add,map_mul,map_smul,map_mul]
  · intro i a ha b
    change D (F (M.e (a*b))) = _
    rw [map_mul,map_mul]
    exact hd.2 i _ (hF i _ ((M.graded _ _).mpr ha)) _
  · change F (B.d (M.e 1)) = D (F (M.e 1))
    rw [map_one,B.d_one,map_zero,map_one,deriv_one T D hd]

theorem attachDifferential (M : Minimal B) (q : Choices f n E)
    (J : B →ₐ[ℚ] Lambda (enlarged M n E))
    (hJ : ∀ i x, x ∈ B.grade i → J x ∈ lambdaGrade (enlarged M n E) i)
    (old : ∀ i x, J (gen M i x) = oldGen M n E i x) :
    ∃ D : Lambda (enlarged M n E) →ₗ[ℚ] Lambda (enlarged M n E),
      IsDifferential (lambdaGrade (enlarged M n E)) D ∧
      (∀ a, D (D a) = 0) ∧ (∀ a, J (B.d a) = D (J a)) ∧
      ∀ z, D (newGen M n E z) = J (q.b z) := by
  let W := enlarged M n E
  let δ (i : ℕ) : W i →ₗ[ℚ] Lambda W := J.toLinearMap.comp
    ((B.d.comp ((gen M i).comp (LinearMap.fst ℚ _ _))) + q.b.comp (extra M n E i))
  have he (i) (x : W i) :
      δ i x = J (B.d (gen M i x.1) + q.b (extra M n E i x)) := rfl
  have hδ (i) (x : W i) : δ i x ∈ lambdaGrade W (i+1) := by
    rw [he]
    apply hJ
    apply add_mem (B.degree (genGrade M i _))
    by_cases h : i = n
    · subst i
      exact (q.good _).1
    rw [extra_zero M i x h,map_zero]
    exact zero_mem _
  obtain ⟨D,⟨hd,hg,hs⟩,_⟩ := extension W δ hδ
  have hc : ∀ a, J (B.d a) = D (J a) := by
    apply chainGen M (plain W) J hJ D hd
    intro i x
    rw [old]
    change _ = D (generator W i (x,0))
    rw [hg,he,extra_old,map_zero,add_zero]
  refine ⟨D,hd,hs ?_,hc,?_⟩
  · intro i x
    rw [he,← hc,map_add,B.square,(q.good _).2.1,add_zero,map_zero]
  · intro z
    change D (generator W n (0,fun _ => z)) = _
    rw [hg,he]
    simp [extra]

theorem attachMap (M : Minimal B) (q : Choices f n E)
    (J : B →ₐ[ℚ] Lambda (enlarged M n E))
    (old : ∀ i x, J (gen M i x) = oldGen M n E i x) :
    ∃ G : Lambda (enlarged M n E) →ₐ[ℚ] A,
      (∀ i x, x ∈ lambdaGrade (enlarged M n E) i → G x ∈ A.grade i) ∧
      (∀ x, G (J x) = f.toAlgHom x) ∧ ∀ z, G (newGen M n E z) = q.a z := by
  let W := enlarged M n E
  let l (i : ℕ) : W i →ₗ[ℚ] A :=
    f.toAlgHom.toLinearMap.comp ((gen M i).comp (LinearMap.fst ℚ _ _)) +
      q.a.comp (extra M n E i)
  have he (i) (x : W i) :
      l i x = f.toAlgHom (gen M i x.1) + q.a (extra M n E i x) := rfl
  have hl (i) (x : W i) : l i x ∈ A.grade i := by
    rw [he]
    apply add_mem (f.graded (genGrade M i _))
    by_cases h : i = n
    · subst i
      exact (q.good _).2.2.1
    rw [extra_zero M i x h,map_zero]
    exact zero_mem _
  obtain ⟨G,hG,dG⟩ := gradedLift W A l hl
  refine ⟨G,dG,?_,?_⟩
  · have eq : (G.comp J).comp M.e.toAlgHom = f.toAlgHom.comp M.e.toAlgHom := by
      apply gen_ext M.V
      intro i x
      change G (J (gen M i x)) = f.toAlgHom (gen M i x)
      rw [old]
      change G (generator W i (x,0)) = _
      rw [hG,he,extra_old,map_zero,add_zero]
    intro x
    obtain ⟨a,rfl⟩ := M.e.surjective x
    exact DFunLike.congr_fun eq a
  · intro z
    change G (generator W n (0,fun _ => z)) = _
    rw [hG,he]
    simp [extra]

theorem lowEquiv (M : Minimal B) (E : Type) [AddCommGroup E] [Module ℚ E]
    (i : ℕ) (h : i ≠ n) :
    ∃ e : M.V i ≃ₗ[ℚ] enlarged M n E i, ∀ x, e x = (x,0) := by
  exact ⟨{ toFun := fun x => (x,0)
           invFun := Prod.fst
           left_inv := fun _ => rfl
           right_inv := fun x => Prod.ext rfl (funext fun e => (h e.down).elim)
           map_add' := by intros; simp
           map_smul' := by intros; simp },fun _ => rfl⟩

theorem pieceFinite (M : Minimal B) (fin : ∀ i, FiniteDimensional ℚ (M.V i)) (i : ℕ) :
    FiniteDimensional ℚ (B.grade i) := by
  have := finitePieces M.V (M.low 0 (by decide)) fin i
  let l : B.grade i →ₗ[ℚ] lambdaGrade M.V i :=
    (M.e.symm.toLinearEquiv.toLinearMap.comp (B.grade i).subtype).codRestrict _
      (fun x => (M.graded i (M.e.symm x.val)).mp (by rw [M.e.apply_symm_apply]; exact x.property))
  apply FiniteDimensional.of_injective (V₂ := ↥(lambdaGrade M.V i)) l
  intro x y h
  apply Subtype.ext
  apply M.e.symm.injective
  exact congrArg (fun z : lambdaGrade M.V i => z.val) h

theorem smallSpace (M : Minimal B) (E : Type) [AddCommGroup E] [Module ℚ E]
    (i : ℕ) (h : i ≠ n) [Subsingleton (M.V i)] : Subsingleton (enlarged M n E i) :=
  ⟨fun _ _ => Prod.ext (Subsingleton.elim _ _) (funext fun e => (h e.down).elim)⟩

theorem cdgaDiff (T : CDGA) : IsDifferential T.grade T.d := by
  refine ⟨fun _ _ h => T.degree h,?_⟩
  intro i a ha b
  rw [T.leibniz,T.parity_mem ha,smul_mul_assoc]

set_option maxHeartbeats 2400000 in
theorem step : stepSpec.{u,v} := by
  intro A B M f n hn finA part
  obtain ⟨fin,high,hinj,honto⟩ := part
  have := pieceFinite M fin (n+1)
  have := finA n
  obtain ⟨k,⟨q⟩⟩ := choices f n
  let E := Fin k → ℚ
  let W := enlarged M n E
  obtain ⟨J,hJi,hJ,old⟩ := inclusion M n E
  obtain ⟨D,hd,hs,hc,ht⟩ := attachDifferential M q J hJ old
  obtain ⟨G,hG,hGJ,hGt⟩ := attachMap M q J old
  let C : CDGA.{u} := {
    Carrier := Lambda W
    grade := lambdaGrade W
    comm := gradedComm W
    d := D
    degree := fun h => hd.1 _ _ h
    square := hs
    leibniz := leibnizAll W D hd }
  let j : CDGA.Hom B C := ⟨J,fun h => hJ _ _ h,hc⟩
  let t := newGen M n E
  have sum (i) (x : W i) :
      generator W i x = J (gen M i x.1) + t (extra M n E i x) := by
    rw [old]
    exact genSum M i x
  have low (i) (hi : i < 2) : Subsingleton (W i) := by
    have := M.low i hi
    exact smallSpace M E i (by omega)
  have dec (i) (x : W i) : D (generator W i x) ∈ Dec C i := by
    rw [sum,map_add,← hc,ht]
    apply add_mem (mapDec (A := C) J hJ (M.decomposable i x.1))
    apply mapDec (A := C) J hJ
    by_cases h : i = n
    · subst i
      exact allDec M high _ (q.good _).1
    rw [extra_zero M i x h,map_zero]
    exact zero_mem _
  let N : Minimal C := {
    V := W
    low := low
    e := AlgEquiv.refl
    graded := fun _ _ => Iff.rfl
    decomposable := dec }
  have chain : ∀ a, G (C.d a) = A.d (G a) := by
    apply chainGen N A G hG A.d (cdgaDiff A)
    intro i x
    change G (D (generator W i x)) = A.d (G (generator W i x))
    rw [sum,map_add D,← hc,ht,map_add G,hGJ,hGJ,map_add G,hGJ,hGt,
      map_add A.d,f.chain,(q.good _).2.2.2]
  let g : CDGA.Hom C A := ⟨G,fun h => hG _ _ h,chain⟩
  have splitGen (i) (x : N.V i) : gen N i x ∈ splitPiece j t n i := by
    intro _
    exact ⟨_,genGrade M i x.1,_,sum i x,extra_zero M i x⟩
  let T : Attached q j g := ⟨t,fun z => gen_mem W n (0,fun _ => z),ht,hGt,hJi,hGJ,
    splitSmall N t splitGen⟩
  refine ⟨C,N,g,j,⟨?_,?_,T.injective hinj,T.onto honto⟩,hJi,hGJ,?_⟩
  · intro i
    have := fin i
    change FiniteDimensional ℚ (M.V i × (PLift (i = n) → Fin k → ℚ))
    infer_instance
  · intro i hi
    have := high i (by omega)
    exact smallSpace M E i (by omega)
  · intro i hi
    obtain ⟨e,he⟩ := lowEquiv (n := n) M E i (by omega)
    refine ⟨e,fun x => ?_⟩
    change J (gen M i x) = generator W i (e x)
    rw [old,he]
    rfl

end JointTopology.Homotopy.PL.Step
