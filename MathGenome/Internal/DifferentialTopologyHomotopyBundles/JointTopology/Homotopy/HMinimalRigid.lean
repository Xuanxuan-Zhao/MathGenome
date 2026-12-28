import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMinimalRigid
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_11

noncomputable section
namespace JointTopology.Homotopy.HMinimalRigid
open PL HFreeAlgebra DirectSum
universe u v
variable {A : CDGA.{u}} {B : CDGA.{v}}

def part (A : CDGA) (i : ℕ) (x : A) : A := (decompose A.grade x i).val

lemma part_add (i : ℕ) (x y : A) : part A i (x+y) = part A i x + part A i y := by
  unfold part
  rw [decompose_add]
  rfl

lemma part_mem (i : ℕ) (x : A) : part A i x ∈ A.grade i := (decompose A.grade x i).property

lemma same {i : ℕ} {x : A} (h : x ∈ A.grade i) : part A i x = x :=
  decompose_of_mem_same A.grade h

lemma other {i j : ℕ} {x : A} (h : x ∈ A.grade i) (hne : i ≠ j) : part A j x = 0 :=
  decompose_of_mem_ne A.grade h hne

lemma part_zero (i) : part A i 0 = 0 := same ((A.grade i).zero_mem)

lemma part_map (f : CDGA.Hom A B) (i) (x : A) :
    part B i (f.toAlgHom x) = f.toAlgHom (part A i x) := by
  induction x using Decomposition.inductionOn A.grade with
  | zero => simp only [map_zero, part_zero]
  | add x y h k => rw [map_add, part_add, part_add, map_add, h, k]
  | @homogeneous j x =>
    by_cases e : j = i
    · subst j
      rw [same x.property, same (f.graded x.property)]
    rw [other x.property e, other (f.graded x.property) e, map_zero]

lemma part_d (i : ℕ) (x : A) :
    part A i (A.d x) = if i = 0 then 0 else A.d (part A (i-1) x) := by
  induction x using Decomposition.inductionOn A.grade with
  | zero => simp [part_zero]
  | add x y h k =>
    rw [map_add, part_add, h, k, part_add, map_add]
    split <;> simp
  | @homogeneous j x =>
    split
    · exact other (A.degree x.property) (by omega)
    · by_cases e : j+1 = i
      · subst i
        rw [same (A.degree x.property), Nat.add_sub_cancel, same x.property]
      rw [other (A.degree x.property) e, other x.property (show j ≠ i-1 by omega), map_zero]

lemma reflect (f : CDGA.Hom A B) (hf : f.IsQuasiIso) {x : A} (hx : A.d x = 0)
    {y : B} (h : B.d y = f.toAlgHom x) : ∃ a, A.d a = x := by
  let c : A.cycles := ⟨x,hx⟩
  have z : Ideal.Quotient.mk A.boundaries c = 0 := by
    apply hf.1
    rw [map_zero]
    change Ideal.Quotient.mk B.boundaries (f.onCycles c) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨y,h⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mp z

lemma liftCycle (f : CDGA.Hom A B) (hf : f.IsQuasiIso) {y : B} (hy : B.d y = 0) :
    ∃ a : A, ∃ b : B, f.toAlgHom a = y + B.d b := by
  let c : B.cycles := ⟨y,hy⟩
  obtain ⟨z,hz⟩ := hf.2 (Ideal.Quotient.mk B.boundaries c)
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.mk B.boundaries (f.onCycles a) = Ideal.Quotient.mk B.boundaries c at hz
  obtain ⟨b,hb⟩ := Ideal.Quotient.eq.mp hz
  change B.d b = f.toAlgHom a.val - y at hb
  exact ⟨a.val,b,by rw [hb,add_sub_cancel]⟩

abbrev low (A : CDGA) (n : ℕ) := Algebra.adjoin ℚ {a : A | ∃ i < n, a ∈ A.grade i}

lemma below {i n : ℕ} {a : A} (hi : i < n) (ha : a ∈ A.grade i) : a ∈ low A n :=
  Algebra.subset_adjoin ⟨i,hi,ha⟩

lemma map_low (f : CDGA.Hom A B) {n} {x : A} (h : x ∈ low A n) :
    f.toAlgHom x ∈ low B n := by
  induction h using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,hi,ha⟩ := ha
    exact below hi (f.graded ha)
  | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | mul _ _ _ _ h k => rw [map_mul]; exact mul_mem h k

lemma d_low (M : Minimal A) {n i : ℕ} (hi : i ≤ n) {a : A} (ha : a ∈ A.grade i) :
    A.d a ∈ low A n := by
  obtain ⟨z,rfl⟩ := M.e.surjective a
  replace ha := (M.graded i z).mp ha
  induction ha using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,map_add]; exact add_mem h k
  | smul _ _ _ h => rw [map_smul,map_smul]; exact Subalgebra.smul_mem _ h _
  | mem z hz =>
    change Monomial M.V i z at hz
    induction hz with
    | unit => simp [A.d_one]
    | @cons j w k x hw ih =>
      by_cases h : k < 2
      · have := M.low k h
        rw [Subsingleton.elim x 0]
        simp
      have hg := (M.graded k _).mpr (gen_mem M.V k x)
      have hd : A.d (M.e (generator M.V k x)) ∈ low A n := by
        apply (show _ ≤ (low A n).toSubmodule from Submodule.span_le.mpr ?_) (M.decomposable k x)
        rintro _ ⟨p,q,hp,hq,e,b,hb,c,hc,rfl⟩
        exact (low A n).mul_mem (below (by omega) hb) (below (by omega) hc)
      by_cases hj : j = 0
      · cases hw with
        | unit => simpa using hd
        | cons l y _ =>
          have hl : l = 0 := by omega
          have := M.low l (by omega)
          rw [Subsingleton.elim y 0]
          simp
      rw [map_mul,A.leibniz,A.parity_mem hg]
      exact add_mem (mul_mem hd (below (by omega) ((M.graded j w).mpr
        (Submodule.subset_span hw)))) (mul_mem ((low A n).smul_mem (below (by omega) hg) _)
          (ih (by omega)))

lemma stable (M : Minimal A) {n} {x : A} (h : x ∈ low A n) : A.d x ∈ low A n := by
  suffices ∀ y ∈ low A n, A.d y ∈ low A n → A.d (x*y) ∈ low A n by
    simpa using this 1 (one_mem _) (by simp [A.d_one])
  induction h using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,hi,ha⟩ := ha
    intro y hy hd
    rw [A.leibniz,A.parity_mem ha]
    exact add_mem (mul_mem (d_low M hi.le ha) hy)
      (mul_mem ((low A n).smul_mem (below hi ha) _) hd)
  | algebraMap r =>
    intro y _ hd
    rw [← Algebra.smul_def,map_smul]
    exact (low A n).smul_mem hd _
  | add a b _ _ h k =>
    intro y hy hd
    rw [add_mul,map_add]
    exact add_mem (h y hy hd) (k y hy hd)
  | mul a b _ hb h k =>
    intro y hy hd
    rw [mul_assoc]
    exact h _ (mul_mem hb hy) (k y hy hd)

def piece (f : CDGA.Hom A B) (i) : A.grade i →ₗ[ℚ] B.grade i :=
  (f.toAlgHom.toLinearMap.comp (A.grade i).subtype).codRestrict _ fun x => f.graded x.property

lemma low_bij (N : Minimal B) (f : CDGA.Hom A B) (n : ℕ)
    (ih : ∀ i < n, Function.Bijective (piece f i)) :
    (∀ a ∈ low A n, f.toAlgHom a = 0 → a = 0) ∧
    ∀ b ∈ low B n, ∃ a ∈ low A n, f.toAlgHom a = b := by
  let E := fun i hi => LinearEquiv.ofBijective (piece f i) (ih i hi)
  let L : ∀ i, N.V i →ₗ[ℚ] B.grade i := fun i =>
    (N.e.toLinearMap.comp (generator N.V i)).codRestrict _ fun x =>
      (N.graded i _).mpr (gen_mem N.V i x)
  let G : ∀ i, N.V i →ₗ[ℚ] A := fun i => if h : i < n then
    (A.grade i).subtype.comp ((E i h).symm.toLinearMap.comp (L i)) else 0
  have gr (i x) : G i x ∈ A.grade i := by
    unfold G
    split
    · exact Subtype.property _
    · simp
  obtain ⟨F,hF,_⟩ := universal N.V A G (fun i j x y => A.comm (gr i x) (gr j y))
  let g := F.comp N.e.symm.toAlgHom
  have aux (i) (hi : i < n) (b : B) (hb : b ∈ B.grade i) :
      g b ∈ A.grade i ∧ f.toAlgHom (g b) = b := by
    obtain ⟨z,rfl⟩ := N.e.surjective b
    replace hb := (N.graded i z).mp hb
    induction hb using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k =>
      simp only [map_add,h.2,k.2,and_true]
      exact add_mem h.1 k.1
    | smul _ _ _ h =>
      simp only [map_smul,h.2,and_true]
      exact Submodule.smul_mem _ _ h.1
    | mem z hz =>
      change Monomial N.V i z at hz
      induction hz with
      | unit => simp only [map_one,and_true]; exact SetLike.one_mem_graded A.grade
      | @cons j w k x hw ind =>
        have hk : k < n := by omega
        have hw' := ind (by omega)
        have eq : g (N.e (generator N.V k x)) = G k x := by simp [g,hF]
        have inv : f.toAlgHom (G k x) = N.e (generator N.V k x) := by
          unfold G
          rw [dite_eq_left hk]
          exact congrArg Subtype.val ((E k hk).apply_symm_apply (L k x))
        rw [map_mul,map_mul,eq,map_mul,inv,hw'.2]
        exact ⟨SetLike.mul_mem_graded (gr k x) hw'.1,rfl⟩
  constructor
  · intro a ha h
    suffices g (f.toAlgHom a) = a by simpa [h] using this.symm
    clear h
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i,hi,ha⟩ := ha
      obtain ⟨h₁,h₂⟩ := aux i hi _ (f.graded ha)
      exact congrArg Subtype.val ((ih i hi).1 (a₁ := ⟨_,h₁⟩) (a₂ := ⟨_,ha⟩)
        (Subtype.ext h₂))
    | algebraMap r => simp
    | add _ _ _ _ h k => rw [map_add,map_add,h,k]
    | mul _ _ _ _ h k => rw [map_mul,map_mul,h,k]
  · intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨i,hi,hb⟩ := hb
      exact ⟨g b,below hi (aux i hi b hb).1,(aux i hi b hb).2⟩
    | algebraMap r => exact ⟨_,Subalgebra.algebraMap_mem _ r,f.toAlgHom.commutes r⟩
    | add _ _ _ _ h k =>
      obtain ⟨a,ha,rfl⟩ := h
      obtain ⟨b,hb,rfl⟩ := k
      exact ⟨_,add_mem ha hb,map_add _ _ _⟩
    | mul _ _ _ _ h k =>
      obtain ⟨a,ha,rfl⟩ := h
      obtain ⟨b,hb,rfl⟩ := k
      exact ⟨_,mul_mem ha hb,map_mul _ _ _⟩

lemma boundary_low (M : Minimal A) (n : ℕ) (a : A) : part A n (A.d a) ∈ low A n := by
  rw [part_d]
  split
  · exact zero_mem _
  · exact d_low M (Nat.sub_le _ _) (part_mem _ _)

theorem piece_bij (M : Minimal A) (N : Minimal B) (f : CDGA.Hom A B)
    (hf : f.IsQuasiIso) (n : ℕ) : Function.Bijective (piece f n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨inj,sur⟩ := low_bij N f n ih
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      change piece f n x = 0 at hx
      have h : f.toAlgHom x.val = 0 := congrArg Subtype.val hx
      have dz := inj _ (d_low M le_rfl x.property) (by rw [f.chain,h,map_zero])
      obtain ⟨a,ha⟩ := reflect f hf dz (y := 0) (by rw [map_zero,h])
      have hl := boundary_low M n a
      rw [ha,same x.property] at hl
      exact Subtype.ext (inj _ hl h)
    · intro y
      obtain ⟨a,ha,e⟩ := sur _ (d_low N le_rfl y.property)
      have dz := inj _ (stable M ha) (by rw [f.chain,e,B.square])
      obtain ⟨x,hx⟩ := reflect f hf dz e.symm
      have cy : B.d (y.val - f.toAlgHom x) = 0 := by
        rw [map_sub,← f.chain,hx,e,sub_self]
      obtain ⟨z,b,hz⟩ := liftCycle f hf cy
      obtain ⟨w,_,hw⟩ := sur _ (boundary_low N n b)
      have eq : f.toAlgHom (z+x) = y.val + B.d b := by
        rw [map_add,hz,add_right_comm,sub_add_cancel]
      refine ⟨⟨part A n (z+x) - part A n w, sub_mem (part_mem _ _) (part_mem _ _)⟩,
        Subtype.ext ?_⟩
      change f.toAlgHom (_ - _) = y.val
      rw [map_sub,← part_map,← part_map,eq,hw,part_add,same y.property,
        same (part_mem n (B.d b)),add_sub_cancel_right]

theorem total_bij (f : CDGA.Hom A B) (h : ∀ n, Function.Bijective (piece f n)) :
    Function.Bijective f.toAlgHom := by
  constructor
  · intro a b hab
    apply (decompose A.grade).injective
    apply DirectSum.ext
    intro i
    apply (h i).1
    apply Subtype.ext
    change f.toAlgHom (part A i a) = f.toAlgHom (part A i b)
    rw [← part_map,← part_map,hab]
  · intro b
    induction b using Decomposition.inductionOn B.grade with
    | zero => exact ⟨0,map_zero _⟩
    | @homogeneous i x =>
      obtain ⟨a,ha⟩ := (h i).2 x
      exact ⟨a.val,congrArg Subtype.val ha⟩
    | add x y hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨a+b,map_add _ _ _⟩

theorem rigidity : rigiditySpec.{u,v} := by
  intro A B M N f hf
  have h := piece_bij M N f hf
  have bij := total_bij f h
  let E := AlgEquiv.ofBijective f.toAlgHom bij
  have ri (b : B) : f.toAlgHom (E.symm b) = b := E.apply_symm_apply b
  let g : CDGA.Hom B A := {
    toAlgHom := E.symm.toAlgHom
    graded := by
      intro i b hb
      change E.symm b ∈ A.grade i
      have eq : part A i (E.symm b) = E.symm b := by
        apply bij.1
        rw [← part_map,ri,same hb]
      exact eq ▸ part_mem i (E.symm b)
    chain := by
      intro b
      change E.symm (B.d b) = A.d (E.symm b)
      apply bij.1
      rw [ri,f.chain,ri] }
  refine ⟨⟨g,fun a => E.symm_apply_apply a,ri⟩,?_⟩
  intro n
  let e := LinearEquiv.ofBijective (piece f n) (h n)
  have eq : (lowerPart A n).map e.toLinearMap = lowerPart B n := by
    apply le_antisymm
    · rintro _ ⟨a,ha,rfl⟩
      exact map_low f (n := n) (x := a.val) ha
    · intro b hb
      refine ⟨piece g n b,map_low g (n := n) (x := b.val) hb,Subtype.ext (ri b.val)⟩
  exact ⟨Submodule.Quotient.equiv _ _ e eq,fun _ => rfl⟩

end JointTopology.Homotopy.HMinimalRigid
