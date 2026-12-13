import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LaurentCompletion

noncomputable section
namespace GeoVolumeTwo.LaurentCompletion
open Gauss Toric UniformSpace AddMonoidAlgebra LaurentTypes IsUltrametricDist
universe u
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Density makes the closure of the image of I stable under arbitrary completed scalars. -/
private lemma approximate {R : Type u} [NormedCommRing R] (I : Ideal R)
    (h : Ideal.map (Completion.coeRingHom : R →+* Completion R) I = ⊤) :
    ∃ g ∈ I, ‖g - 1‖ < 1 := by
  let S : Set (Completion R) := (↑) '' (I : Set R)
  let J : Ideal (Completion R) :=
    { carrier := closure S
      zero_mem' := subset_closure (s := S) ⟨0, I.zero_mem, Completion.coe_zero⟩
      add_mem' := by
        intro a b ha hb
        rw [← closure_closure (s := S)]
        apply map_mem_closure (t := closure S) (continuous_add_const b) ha
        rintro _ ⟨x,hx,rfl⟩
        change (↑x : Completion R) + b ∈ closure S
        apply map_mem_closure (t := S) (continuous_const_add (x : Completion R)) hb
        rintro _ ⟨y,hy,rfl⟩
        exact ⟨_, I.add_mem hx hy, Completion.coe_add x y⟩
      smul_mem' := by
        intro a b hb
        rw [← closure_closure (s := S)]
        apply map_mem_closure (t := closure S) (continuous_const_mul a) hb
        rintro _ ⟨y,hy,rfl⟩
        change a * (↑y : Completion R) ∈ closure S
        apply map_mem_closure (t := S) (continuous_mul_const (y : Completion R)) (Completion.denseRange_coe a)
        rintro _ ⟨x,rfl⟩
        exact ⟨_, I.mul_mem_left x hy, Completion.coe_mul x y⟩ }
  have hl : Ideal.map (Completion.coeRingHom : R →+* Completion R) I ≤ J :=
    Ideal.map_le_iff_le_comap.mpr fun x hx => subset_closure (s := S) ⟨x,hx,rfl⟩
  rw [h] at hl
  have hm : (1 : Completion R) ∈ closure S := hl trivial
  obtain ⟨_,⟨g,hg,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hm 1 zero_lt_one
  refine ⟨g,hg,?_⟩
  rwa [dist_comm, dist_eq_norm, ← Completion.coe_one, ← Completion.coe_sub,
    Completion.norm_coe] at hd

theorem proper : LaurentTypes.proper.{u} := by
  intro K _ _ _ v hv n I hi ht
  obtain ⟨g,hg,h⟩ := approximate I ht
  let a : Exponents n → Trop.integers v := fun i =>
    ⟨(g-1).coeff i, ((hv _).mpr ((bound _ i).trans_lt h)).le⟩
  have hf : (Function.support a).Finite := by
    refine (g-1).coeff.support.finite_toSet.subset fun i hi => Finsupp.mem_support_iff.mpr ?_
    exact fun he => hi (Subtype.ext he)
  let p : Trop.integralLaurent v n := ofCoeff (Finsupp.ofSupportFinite a hf)
  have he : Trop.extend v p = g - 1 := by
    apply AddMonoidAlgebra.ext
    ext i
    rw [Trop.extend, coeff_mapRingHom]
    rfl
  have hr : Trop.reduce v p = 0 := by
    apply AddMonoidAlgebra.ext
    ext i
    rw [Trop.reduce, coeff_mapRingHom]
    exact (IsLocalRing.residue_eq_zero_iff (a i)).mpr
      ((v.mem_maximalIdeal_iff).mpr ((hv _).mpr ((bound (g-1) i).trans_lt h)))
  apply hi
  apply (Ideal.eq_top_iff_one _).mpr
  apply Ideal.subset_span
  refine ⟨p+1, by rw [map_add,hr,map_one,zero_add],g,hg,?_⟩
  rw [map_add,he,map_one,sub_add_cancel]
  clear * - g v
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add, ← h, ← k]
  | single m c => simp [Trop.rescale,Trop.twist]

section Operators
variable {M N : Type} [AddCommMonoid M] [AddCommMonoid N]
abbrev Poly (K : Type u) [NontriviallyNormedField K] (M : Type) := AddMonoidAlgebra K M

def linearize (g : M → Poly K N) : Poly K M →+ Poly K N :=
  (Finsupp.liftAddHom fun m => (AddMonoidHom.mulRight (g m)).comp (singleAddHom 0)).comp
    coeffAddEquiv.toAddMonoidHom

omit [IsUltrametricDist K] [AddCommMonoid M] in
lemma lin_single (g : M → Poly K N) (m : M) (a : K) :
    linearize g (single m a) = single 0 a * g m := by
  unfold linearize
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  change Finsupp.liftAddHom _ (Finsupp.single m a) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

variable (g : M → Poly K N) (hg : ∀ m, ‖g m‖ ≤ 1)
include hg in
lemma lin_bound (p : Poly K M) : ‖linearize g p‖ ≤ ‖p‖ := by
  conv_lhs => rw [← sum_coeff_single p, Finsupp.sum, map_sum]
  apply norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro m _
  rw [lin_single]
  apply (norm_mul_le ..).trans
  rw [norm_single]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hg m)).trans (bound p m)

include hg in
lemma lin_uc : UniformContinuous (linearize g) := by
  apply LipschitzWith.uniformContinuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub,NNReal.coe_one,one_mul]
  exact lin_bound g hg _

/-- For bounded monomial images, this computes the limit of the images of finite sums. -/
def op (x : Series K M) : Series K N := Completion.map (linearize g) x

@[fun_prop] lemma op_cont : Continuous (op g) := Completion.continuous_map

include hg in
lemma op_coe (p : Poly K M) : op g p = ↑(linearize g p) :=
  Completion.map_coe (lin_uc g hg) _

include hg in
lemma op_bound (x : Series K M) : ‖op g x‖ ≤ ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih p => rw [op_coe g hg, Completion.norm_coe, Completion.norm_coe]; exact lin_bound g hg _
end Operators

variable {n : ℕ}
def rep (z : Exponents n) : Powers n :=
  Fin.append (fun i => (z i).toNat) (fun i => (-z i).toNat)

lemma diff_rep (z : Exponents n) : difference (rep z) = z := by
  funext i
  simp only [difference,rep,Fin.append_left,Fin.append_right]
  omega

lemma diff_add (a b : Powers n) : difference (a+b) = difference a + difference b := by
  funext i
  simp [difference]
  omega

lemma pair_left (i j : Fin n) : pair i (Fin.castAdd n j) = if j = i then 1 else 0 := by
  simp [pair,Pi.single_apply,Fin.ext_iff]
  omega
lemma pair_right (i j : Fin n) : pair i (Fin.natAdd n j) = if j = i then 1 else 0 := by
  simp [pair,Pi.single_apply,Fin.ext_iff]
  omega

lemma diff_pair (i : Fin n) : difference (pair i) = 0 := by
  funext j
  simp only [difference,pair_left,pair_right]; simp

lemma peel (m : Powers n) (h : m ≠ rep (difference m)) :
    ∃ (i : Fin n) (b : Powers n), m = b + pair i ∧
      (∑ j, b j) < ∑ j, m j := by
  by_cases e : ∃ i, 0 < m (Fin.castAdd n i) ∧ 0 < m (Fin.natAdd n i)
  · obtain ⟨i,hi,hj⟩ := e
    have hp : pair i ≤ m := by
      intro k
      induction k using Fin.addCases with
      | left j => rw [pair_left]; split <;> subst_vars <;> first | exact hi | exact Nat.zero_le _
      | right j => rw [pair_right]; split <;> subst_vars <;> first | exact hj | exact Nat.zero_le _
    refine ⟨i, m - pair i, by funext j; exact (Nat.sub_add_cancel (hp j)).symm, ?_⟩
    apply Finset.sum_lt_sum
    · exact fun j _ => Nat.sub_le _ _
    · exact ⟨Fin.castAdd n i, Finset.mem_univ _, by simp [pair_left]; omega⟩
  · push Not at e
    apply False.elim ∘ h
    funext k
    induction k using Fin.addCases with
    | left i => specialize e i; simp only [difference,rep,Fin.append_left]; omega
    | right i => specialize e i; simp only [difference,rep,Fin.append_right]; omega

def mono {M : Type} (m : M) : Poly K M := single m 1

lemma mono_norm {M : Type} [AddCommMonoid M] (m : M) : ‖mono (K := K) m‖ ≤ 1 := by
  simp [mono,norm_single]

lemma decomp (m : Powers n) :
    ∃ q : Fin n → Poly K (Powers n), (∀ i, ‖q i‖ ≤ 1) ∧
      mono m - mono (rep (difference m)) =
        ∑ i, q i * (mono (pair i) - 1) := by
  by_cases h : m = rep (difference m)
  · exact ⟨0,by simp,by rw [show mono (K := K) m = mono (rep (difference m)) from congrArg mono h]; simp⟩
  obtain ⟨i,b,e,lt⟩ := peel m h
  obtain ⟨q,hq,eq⟩ := decomp b
  refine ⟨fun j => q j + if j = i then mono b else 0, fun j =>
    (norm_add_le_max ..).trans (max_le (hq j) ?_), ?_⟩
  · split
    · exact mono_norm _
    · simp
  · rw [e,diff_add,diff_pair,add_zero]
    simp only [add_mul,Finset.sum_add_distrib,← eq,ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_sub, mul_one, show mono b * mono (pair i) = mono (K := K) (b + pair i) by
      simp [mono,single_mul_single]]
    abel
termination_by ∑ j, m j

def component (i : Fin n) (m : Powers n) : Poly K (Powers n) :=
  (decomp (K := K) m).choose i

lemma component_bound (i : Fin n) (m : Powers n) :
    ‖component (K := K) i m‖ ≤ 1 := (decomp m).choose_spec.1 i

def down (m : Powers n) : Poly K (Exponents n) := mono (difference m)
def up (z : Exponents n) : Poly K (Powers n) := mono (rep z)
lemma down_bound (m : Powers n) : ‖down (K := K) m‖ ≤ 1 := mono_norm _
lemma up_bound (z : Exponents n) : ‖up (K := K) z‖ ≤ 1 := mono_norm _

omit [IsUltrametricDist K] in
lemma down_single (m : Powers n) (a : K) :
    linearize down (single m a) = single (difference m) a := by
  simp [lin_single,down,mono,single_mul_single]

omit [IsUltrametricDist K] in
lemma up_single (z : Exponents n) (a : K) :
    linearize up (single z a) = single (rep z) a := by
  simp [lin_single,up,mono,single_mul_single]

omit [IsUltrametricDist K] in
lemma down_mul (x y : Poly K (Powers n)) :
    linearize down (x*y) = linearize down x * linearize down y := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => rw [add_mul,map_add,h,k,map_add,add_mul]
  | single m a =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h k => rw [mul_add,map_add,h,k,map_add,mul_add]
    | single l b => rw [single_mul_single,down_single,down_single,down_single,single_mul_single,diff_add]

def contraction : Tate K (n+n) →ₐ[K] RestrictedLaurent K n where
  toFun := op down
  map_zero' := by
    rw [← Completion.coe_zero, op_coe down down_bound,map_zero,Completion.coe_zero]
  map_one' := by
    rw [← Completion.coe_one, op_coe down down_bound,one_def,down_single]
    rw [show difference (0 : Powers n) = 0 by funext i; simp [difference], ← one_def, Completion.coe_one]
  map_add' x y := by
    induction x,y using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a b => rw [← Completion.coe_add, op_coe down down_bound, map_add,
        Completion.coe_add, op_coe down down_bound, op_coe down down_bound]
  map_mul' x y := by
    induction x,y using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a b => rw [← Completion.coe_mul, op_coe down down_bound, down_mul,
        Completion.coe_mul, op_coe down down_bound, op_coe down down_bound]
  commutes' a := by
    change op down (single (0 : Powers n) a) = (single (0 : Exponents n) a : Series K (Exponents n))
    rw [op_coe down down_bound,down_single]
    congr 2

lemma right_inverse (y : RestrictedLaurent K n) : op down (op up y) = y := by
  induction y using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) continuous_id
  | ih p =>
    rw [op_coe up up_bound, op_coe down down_bound]
    apply congrArg (Completion.coe' (α := CoordLaurent K n))
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h k => rw [map_add,map_add,h,k]
    | single m a => rw [up_single,down_single,diff_rep]

lemma poly_identity (p : Poly K (Powers n)) :
    p - linearize up (linearize down p) =
    ∑ i : Fin n, linearize (component i) p * (mono (pair i) - 1) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y h k =>
    simp only [map_add,add_mul,Finset.sum_add_distrib,← h,← k]
    abel
  | single m a =>
    rw [down_single,up_single]
    have e := congrArg (fun x => single (0 : Powers n) a * x) (decomp (K := K) m).choose_spec.2
    simp only [mul_sub,mono,single_mul_single,zero_add,mul_one,Finset.mul_sum] at e
    simp only [lin_single,component,mono,mul_assoc,mul_sub,mul_one]
    exact e

/-- Each coefficient of a relation is obtained by its own continuous extension. -/
lemma series_identity (x : Tate K (n+n)) :
    x - op up (op down x) =
    ∑ i : Fin n, op (component i) x * relation K i := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih p =>
    rw [op_coe down down_bound, op_coe up up_bound,← Completion.coe_sub,poly_identity]
    change Completion.coeRingHom (∑ i : Fin n, linearize (component i) p * (mono (pair i) - 1)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [op_coe _ (component_bound i),map_mul,map_sub,map_one]
    rfl

lemma contraction_single (m : Powers n) (a : K) :
    contraction (single m a) = (single (difference m) a : RestrictedLaurent K n) := by
  change op (K := K) (down (n := n)) (single m a) = _
  rw [op_coe down down_bound,down_single]

lemma contraction_kernel :
    RingHom.ker (contraction (K := K) (n := n)) =
      Ideal.span (Set.range (relation K (n := n))) := by
  apply le_antisymm
  · intro x hx
    change op down x = 0 at hx
    have e := series_identity x
    have hz : op up (0 : RestrictedLaurent K n) = 0 := by
      rw [← Completion.coe_zero,op_coe up up_bound,map_zero,Completion.coe_zero]
    rw [hx,hz,sub_zero] at e
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,relation,map_sub,map_one,contraction_single,
      diff_pair, ← one_def,Completion.coe_one,sub_self]

def quotientEquiv :
    (Tate K (n+n) ⧸ Ideal.span (Set.range (relation K (n := n)))) ≃ₐ[K]
      RestrictedLaurent K n :=
  (Ideal.quotientEquivAlgOfEq K contraction_kernel.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := contraction)
      (fun y => ⟨op up y, right_inverse y⟩))

theorem presentation : LaurentTypes.presentation.{u} := by
  intro K _ _ _ n
  exact ⟨contraction,contraction_single,op_bound down down_bound,
    fun y => ⟨op up y,right_inverse y⟩,contraction_kernel⟩

end GeoVolumeTwo.LaurentCompletion
