import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HBaseDegree
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFreeAlgebra
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_1
noncomputable section
open scoped TensorProduct
open JointTopology.Homotopy JointTopology.Homotopy.HFreeAlgebra
universe u v w
namespace JointTopology.BaseDegree
variable {A : CDGA.{u}} {V : ℕ → Type v} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℚ (V i)] {T : CDGA.{w}} (X : Extension A V T)
variable {p q n m r : ℤ} {x y : T}

lemma pure_mem {i j : ℕ} {a : A} {b : Lambda V} (ha : a ∈ A.grade i)
    (hb : b ∈ lambdaGrade V j) (hp : p ≤ i) (hn : n = (i:ℤ)+j) :
    X.l a * X.r b ∈ F X p n :=
  Submodule.subset_span ⟨i,j,hp,hn,a,ha,b,hb,rfl⟩

lemma antiF (h : p ≤ q) (n) : F X q n ≤ F X p n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,hi,hn,a,ha,b,hb,rfl⟩
  exact pure_mem X ha hb (h.trans hi) hn

lemma vanish (h : n < p) : F X p n = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,hi,hn,_⟩
  omega

lemma inPiece (p n) : F X p n ≤ piece T n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,hi,hn,a,ha,b,hb,rfl⟩
  rw [piece,ite_eq_right (by omega),show n.toNat = i+j by omega]
  exact SetLike.mul_mem_graded (X.left i a ha) (X.right j b hb)

lemma full (h : p ≤ 0) (n) : F X p n = piece T n := by
  apply le_antisymm (inPiece X p n)
  unfold piece
  split
  · exact bot_le
  intro z hz
  exact tensor_hom_ind V T X.r A X.l X.left X.e X.pure_eq n.toNat
    (fun t => t ∈ F X p n) (zero_mem _) (fun _ _ => add_mem) X.right
    (fun i a ha j b hb e => pure_mem X ha hb (by omega) (by omega)) z hz

lemma product (hx : x ∈ F X p n) (hy : y ∈ F X q m) :
    x*y ∈ F X (p+q) (n+m) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [add_mul]; exact add_mem h k
  | smul _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨i,j,hi,hn,a,ha,b,hb,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => rw [mul_add]; exact add_mem h k
    | smul _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
    | mem y hy =>
      obtain ⟨k,l,hk,hm,c,hc,d,hd,rfl⟩ := hy
      rw [cross _ _ _ _ _ (T.comm (X.right _ _ hb) (X.left _ _ hc)), ← map_mul, ← map_mul]
      exact Submodule.smul_mem _ _ (pure_mem X (SetLike.mul_mem_graded ha hc)
        (SetLike.mul_mem_graded hb hd) (by omega) (by omega))

lemma gradeF (hx : x ∈ F X p n) : x ∈ T.grade n.toNat := by
  have h := inPiece X p n hx
  unfold piece at h
  split at h
  · exact bot_le (a := T.grade n.toNat) h
  exact h

lemma ruleF (hx : x ∈ F X p n) (y : T) :
    T.d (x*y) = T.d x*y + ((-1 : ℚ)^n.toNat) • (x*T.d y) := by
  rw [T.leibniz,T.parity_mem (gradeF X hx),smul_mul_assoc]

lemma leftF {i} {a : A} (ha : a ∈ A.grade i) :
    X.l a ∈ F X i i := by
  simpa using pure_mem X ha (SetLike.one_mem_graded (lambdaGrade V))
    (p := i) (n := i) le_rfl (by simp)

lemma rightF {j} {b : Lambda V} (hb : b ∈ lambdaGrade V j) :
    X.r b ∈ F X 0 j := by
  simpa using pure_mem X (SetLike.one_mem_graded A.grade) hb
    (p := 0) (n := j) le_rfl (by simp)

lemma preserve (hx : x ∈ F X p n) : T.d x ∈ F X p (n+1) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨i,j,hi,hn,a,ha,b,hb,rfl⟩ := hx
    rw [ruleF X (leftF X ha),X.chain]
    apply add_mem
    · exact pure_mem X (A.degree ha) hb (by omega) (by omega)
    apply Submodule.smul_mem
    have h : T.d (X.r b) ∈ F X 0 (↑j+1) := by
      rw [full X le_rfl,piece,ite_eq_right (by omega), show ((j:ℤ)+1).toNat = j+1 by omega]
      exact T.degree (X.right _ _ hb)
    rw [show n+1 = ↑i+(↑j+1) by omega]
    exact antiF X (show p ≤ ↑i+0 by omega) _ (product X (leftF X ha) h)

lemma memB (hr : r ≠ 0) : x ∈ B X r p n ↔
    ∃ y z, y ∈ F X (p+1) n ∧ T.d y ∈ F X (p+1+(r-1)) (n+1) ∧
      z ∈ F X (p-r+1) (n-1) ∧ T.d z ∈ F X p n ∧ y + T.d z = x := by
  rw [B,ite_eq_right hr,Submodule.mem_sup]
  constructor
  · rintro ⟨y,⟨h,k⟩,_,⟨l,z,hz,rfl⟩,e⟩
    exact ⟨y,z,h,k,hz,l,e⟩
  · rintro ⟨y,z,h,k,hz,l,e⟩
    exact ⟨y,⟨h,k⟩,_,⟨l,z,hz,rfl⟩,e⟩

lemma truncate (j N : ℤ) (h : j+1 ≤ N) : Truncation X j N := by
  let K := F X (N+1)
  let π := fun n => (K n).mkQ
  let d := fun n => (K n).mapQ (K (n+1)) T.d (fun _ hx => preserve X hx)
  have inj (n) (hn : n ≤ j+1) : Function.Injective (π n) := by
    apply LinearMap.ker_eq_bot.mp
    rw [show π n = (K n).mkQ from rfl,Submodule.ker_mkQ]; exact vanish X (by omega)
  have reflM (n) (hn : n ≤ j+1) (S : Submodule ℚ T) (a : T) :
      π n a ∈ S.map (π n) ↔ a ∈ S := by
    simp only [Submodule.mem_map,(inj n hn).eq_iff,exists_eq_right]
  have comm (n) (a : T) : d n (π n a) = π (n+1) (T.d a) := rfl
  dsimp only [π,K] at inj reflM comm
  refine ⟨d,comm,?_,fun n _ hn => ⟨inj n hn,(K n).mkQ_surjective⟩,?_,?_,?_,?_⟩
  · intro n y
    obtain ⟨x,rfl⟩ := (K n).mkQ_surjective y
    change d _ (d n (π n x)) = 0
    rw [comm,comm,T.square,map_zero]
  · intro p x
    simp only [closed,Submodule.mem_inf,LinearMap.mem_ker,reflM j (by omega),comm,
      map_eq_zero_iff _ (inj (j+1) le_rfl)]
  · intro x
    simp only [exacts,Submodule.mem_map,(inj j (by omega)).eq_iff]
  · intro r p x
    simp only [Z,Submodule.mem_inf,Submodule.mem_comap,comm,reflM j (by omega),
      reflM (j+1) le_rfl]
  · intro r p x
    split
    next hr => rw [B,ite_eq_left hr,reflM j (by omega)]
    next hr =>
      simp only [memB X hr,reflM j (by omega),reflM (j-1) (by omega),
        reflM (j+1) le_rfl,(inj j (by omega)).eq_iff]

lemma stable : Stable X := by
  intro j hj p r hr
  have nr : r ≠ 0 := by omega
  have deeper {x : T} (hx : x ∈ closed X (p+1) j) : x ∈ B X r p j := by
    rw [B,ite_eq_right nr]
    apply Submodule.mem_sup_left
    exact ⟨hx.1,show T.d x ∈ F X _ _ by rw [show T.d x = 0 from hx.2]; exact zero_mem _⟩
  refine ⟨fun x hx => ⟨hx.1,show T.d x ∈ F X _ _ by
    rw [show T.d x = 0 from hx.2]; exact zero_mem _⟩,?_,?_⟩
  · intro x hx
    by_cases hp : p < 0
    · refine ⟨0,zero_mem _,?_⟩
      rw [sub_zero,B,ite_eq_right nr]
      apply Submodule.mem_sup_left
      rw [Z,full X (by omega),show p+1+(r-1) = p+r by omega]
      exact ⟨inPiece X _ _ hx.1,hx.2⟩
    have hd : T.d x ∈ F X (p+r) (j+1) := hx.2
    rw [vanish X (by omega)] at hd
    exact ⟨x,⟨hx.1,hd⟩,by simp⟩
  intro x hx
  by_cases hp : p < 0
  · have h : x ∈ closed X (p+1) j := by
      rw [closed,full X (by omega)]
      exact ⟨inPiece X _ _ hx.1,hx.2⟩
    exact iff_of_true (deeper h) (Submodule.mem_sup_left h)
  constructor
  · intro hb
    obtain ⟨y,z,hy,hd,hz,_,rfl⟩ := (memB X nr).mp hb
    rw [vanish X (by omega)] at hd
    exact Submodule.mem_sup.mpr ⟨y,⟨hy,hd⟩,_,⟨z,inPiece X _ _ hz,rfl⟩,rfl⟩
  · intro hb
    by_cases hjp : j < p
    · have h := hx.1
      rw [vanish X hjp] at h
      rw [show x = 0 from h]
      exact zero_mem _
    obtain ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hb
    apply add_mem (deeper hy)
    rw [B,ite_eq_right nr,full X (show p-r+1 ≤ 0 by omega)]
    apply Submodule.mem_sup_right
    exact ⟨(Submodule.add_mem_iff_right _ (antiF X (show p ≤ p+1 by omega) j hy.1)).mp hx.1,z,hz,rfl⟩

lemma intoZ (hx : x ∈ B X r p n) : x ∈ Z X r p n := by
  by_cases hr : r = 0
  · subst r
    rw [B,ite_eq_left rfl] at hx
    have h := antiF X (show p ≤ p+1 by omega) _ hx
    rw [Z,add_zero]
    exact ⟨h,preserve X h⟩
  obtain ⟨a,b,ha,hd,hb,hdb,rfl⟩ := (memB X hr).mp hx
  refine ⟨add_mem (antiF X (by omega) _ ha) hdb,?_⟩
  change T.d (a+T.d b) ∈ F X _ _
  rw [map_add,T.square,add_zero,show p+r = p+1+(r-1) by omega]
  exact hd

lemma dZ (hx : x ∈ Z X r p n) : T.d x ∈ Z X r (p+r) (n+1) := by
  refine ⟨hx.2,?_⟩
  change T.d (T.d x) ∈ F X _ _
  rw [T.square]
  exact zero_mem _

lemma dB (hx : x ∈ B X r p n) : T.d x ∈ B X r (p+r) (n+1) := by
  by_cases hr : r = 0
  · subst r
    simp only [B,add_zero] at hx ⊢
    exact preserve X hx
  obtain ⟨a,b,ha,hd,hb,hdb,rfl⟩ := (memB X hr).mp hx
  rw [map_add,T.square,add_zero,B,ite_eq_right hr]
  apply Submodule.mem_sup_right
  rw [show p+r-r+1 = p+1 by omega,show n+1-1 = n by omega]
  exact ⟨antiF X (by omega) _ hd,a,ha,rfl⟩

lemma mulZ (_hr : 0 ≤ r) (hx : x ∈ Z X r p n) (hy : y ∈ Z X r q m) :
    x*y ∈ Z X r (p+q) (n+m) := by
  refine ⟨product X hx.1 hy.1,?_⟩
  change T.d (x*y) ∈ F X (p+q+r) (n+m+1)
  rw [ruleF X hx.1]
  apply add_mem
  · rw [show p+q+r = p+r+q by omega,show n+m+1 = n+1+m by omega]
    exact product X hx.2 hy.1
  rw [add_assoc p,add_assoc n]
  exact Submodule.smul_mem _ _ (product X hx.1 hy.2)

lemma negligible (hr : r ≠ 0) (hx : x ∈ Z X r p n)
    {z : T} (hz : z ∈ F X (p-r+1) (n-1)) (h : x - T.d z ∈ F X (p+1) n) :
    x ∈ B X r p n := by
  refine (memB X hr).mpr ⟨_,z,h,?_,hz,?_,sub_add_cancel _ _⟩
  · rw [map_sub,T.square,sub_zero,show p+1+(r-1) = p+r by omega]
    exact hx.2
  · simpa using sub_mem hx.1 (antiF X (show p ≤ p+1 by omega) _ h)

lemma mulB (hr : 0 ≤ r) (hx : x ∈ B X r p n) (hy : y ∈ Z X r q m) :
    x*y ∈ B X r (p+q) (n+m) := by
  have h := mulZ X hr (intoZ X hx) hy
  by_cases h0 : r = 0
  · subst r
    simp only [B] at hx ⊢
    rw [show p+q+1 = p+1+q by omega]
    exact product X hx hy.1
  obtain ⟨a,b,ha,hd,hb,hdb,rfl⟩ := (memB X h0).mp hx
  apply negligible X h0 h (z := b*y)
  · rw [show p+q-r+1 = p-r+1+q by omega,show n+m-1 = n-1+m by omega]
    exact product X hb hy.1
  rw [add_mul,ruleF X hb,add_comm (T.d b * y),add_sub_add_right_eq_sub]
  apply sub_mem
  · rw [show p+q+1 = p+1+q by omega]
    exact product X ha hy.1
  rw [show p+q+1 = p-r+1+(q+r) by omega,show n+m = n-1+(m+1) by omega]
  exact Submodule.smul_mem _ _ (product X hb hy.2)

lemma pages : Pages X := by
  intro r hr p n
  refine ⟨fun _ => intoZ X,fun _ => dZ X,fun _ => dB X,?_⟩
  intro q m x y hx hy
  refine ⟨mulZ X hr hx hy,fun h => mulB X hr h hy,?_,ruleF X hx.1 y⟩
  intro h
  rw [T.comm (gradeF X hx.1) (gradeF X hy.1),add_comm p q,add_comm n m]
  exact Submodule.smul_mem _ _ (mulB X hr h hx)

end JointTopology.BaseDegree
open JointTopology.BaseDegree
theorem JointTopology.baseDegreeConvergence : Specs.JointTopology.baseDegreeConvergence.{u,v,w} := by
  intro A V _ _ T X
  exact ⟨fun _ _ n h => antiF X h n,fun p n =>
    ⟨inPiece X p n,fun h => full X h n,fun h => vanish X h,fun _ => preserve X⟩,
    fun _ _ _ _ _ _ => product X,fun j N _ h => truncate X j N h,stable X,pages X⟩
namespace JointTopology.BaseDegree
variable {A : CDGA.{u}} {V : ℕ → Type v} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℚ (V i)] {T : CDGA.{w}} (X : Extension A V T)
variable {p q n m r : ℤ} {x y : T}

lemma twist (ht : PureTwist X) {j} {b : Lambda V} (hb : b ∈ lambdaGrade V j) :
    T.d (X.r b) ∈ F X 2 (↑j+1) := by
  induction hb using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,map_add]; exact add_mem h k
  | smul _ _ _ h => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ h
  | mem b hb =>
    change Monomial V j b at hb
    induction hb with
    | unit => rw [map_one,T.d_one]; exact zero_mem _
    | @cons j b i a h ih =>
      by_cases hi : i = 0
      · subst i
        have := ht.1
        rw [Subsingleton.elim a 0]
        simp
      obtain ⟨c,hc,_,e⟩ := ht.2 i a
      have hg := rightF X (gen_mem V i a)
      rw [map_mul,ruleF X hg,e]
      apply add_mem
      · exact pure_mem X hc (Submodule.subset_span h : b ∈ lambdaGrade V j) (by omega) (by omega)
      rw [show ((↑(i+j):ℤ)+1) = ↑i+(↑j+1) by omega,show (2:ℤ) = 0+2 by rfl]
      exact Submodule.smul_mem _ _ (product X hg ih)

lemma pureD (a : A) (b : Lambda V) : baseD X (X.l a * X.r b) = X.l (A.d a) * X.r b := by
  rw [← X.pure_eq,← X.pure_eq]
  simp [baseD]

lemma raises (ht : PureTwist X) (hx : x ∈ F X p n) :
    T.d x - baseD X x ∈ F X (p+2) (n+1) ∧ T.d x ∈ F X (p+1) (n+1) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k =>
    rw [map_add,map_add,add_sub_add_comm]
    exact ⟨add_mem h.1 k.1,add_mem h.2 k.2⟩
  | smul _ _ _ h =>
    rw [map_smul,map_smul,← smul_sub]
    exact ⟨Submodule.smul_mem _ _ h.1,Submodule.smul_mem _ _ h.2⟩
  | mem x hx =>
    obtain ⟨i,j,hi,hn,a,ha,b,hb,rfl⟩ := hx
    rw [pureD,ruleF X (leftF X ha),X.chain,add_sub_cancel_left]
    have h : ((-1:ℚ)^(i:ℤ).toNat) • (X.l a*T.d (X.r b)) ∈ F X (p+2) (n+1) := by
      rw [show n+1 = ↑i+(↑j+1) by omega]
      exact Submodule.smul_mem _ _ (antiF X (by omega) _ (product X (leftF X ha) (twist X ht hb)))
    exact ⟨h,add_mem (pure_mem X (A.degree ha) hb (by omega) (by omega))
      (antiF X (by omega) _ h)⟩

section Split
variable (A : CDGA.{u})
abbrev pr (k : ℕ) := GradedAlgebra.proj A.grade k

lemma pr_mem (k : ℕ) (a : A) : pr A k a ∈ A.grade k := by
  rw [pr,GradedAlgebra.proj_apply]
  exact Subtype.property _

lemma pr_same {k : ℕ} {a : A} (ha : a ∈ A.grade k) : pr A k a = a := by
  simp [pr,GradedAlgebra.proj_apply,DirectSum.decompose_of_mem _ ha]

lemma pr_other {k i : ℕ} {a : A} (ha : a ∈ A.grade i) (h : k ≠ i) : pr A k a = 0 := by
  rw [pr,GradedAlgebra.proj_apply,DirectSum.decompose_of_mem _ ha,DirectSum.of_eq_of_ne _ _ _ h]
  rfl

lemma pr_d (k : ℕ) (a : A) : pr A (k+1) (A.d a) = A.d (pr A k a) := by
  induction a using DirectSum.Decomposition.inductionOn A.grade with
  | zero => simp
  | add _ _ h g => simp only [map_add,h,g]
  | @homogeneous i a =>
    by_cases e : k = i
    · subst k
      rw [pr_same A a.property,pr_same A (A.degree a.property)]
    rw [pr_other A a.property e,pr_other A (A.degree a.property) (by omega),map_zero]

def prev : ℕ → A →ₗ[ℚ] A
  | 0 => 0
  | k+1 => pr A k

lemma d_prev (k : ℕ) (a : A) : A.d (prev A k a) = pr A k (A.d a) := by
  cases k with
  | succ k => exact (pr_d A k a).symm
  | zero =>
    simp only [prev,LinearMap.zero_apply,map_zero]
    induction a using DirectSum.Decomposition.inductionOn A.grade with
    | zero => simp
    | add _ _ h g => rw [map_add,map_add,← h,← g,add_zero]
    | homogeneous a => exact (pr_other A (A.degree a.property) (by omega)).symm

structure Splitting where
  s : A →ₗ[ℚ] A
  ds : ∀ a, A.d (s (A.d a)) = A.d a
  g : A.Cohomology →ₗ[ℚ] A.cycles
  cg : ∀ x, cl (g x) = x

lemma splitting : Nonempty (Splitting A) := by
  obtain ⟨s,hs⟩ := A.d.rangeRestrict.exists_rightInverse_of_surjective A.d.range_rangeRestrict
  obtain ⟨f,hf⟩ := s.exists_extend
  obtain ⟨g,hg⟩ := (Ideal.Quotient.mkₐ ℚ A.boundaries).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective ℚ _))
  refine ⟨f,?_,g,fun x => LinearMap.congr_fun hg x⟩
  intro a
  have h : f (A.d a) = s (A.d.rangeRestrict a) := LinearMap.congr_fun hf (A.d.rangeRestrict a)
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (A.d.rangeRestrict a))

end Split
namespace Splitting
variable (S : Splitting A)
def back (k : ℕ) := prev A k ∘ₗ S.s ∘ₗ pr A k

lemma back_d (k : ℕ) (a : A) : A.d (S.back k (A.d a)) = pr A k (A.d a) := by
  simp only [back,LinearMap.comp_apply,d_prev]
  rw [← d_prev A k a, S.ds,d_prev]
  exact pr_same A (pr_mem A _ _)

def P (k : ℕ) : A →ₗ[ℚ] A.cycles :=
  (pr A k - S.back (k+1) ∘ₗ A.d).codRestrict A.cycles.toSubmodule (by
    intro a
    change A.d (pr A k a - S.back (k+1) (A.d a)) = 0
    rw [map_sub,back_d,pr_d,sub_self])

lemma P_mem (k : ℕ) (a : A) : (S.P k a).val ∈ A.grade k :=
  sub_mem (pr_mem A _ _) (pr_mem A k (S.s (pr A (k+1) (A.d a))))

def H (k : ℕ) := (Ideal.Quotient.mkₐ ℚ A.boundaries).toLinearMap ∘ₗ S.P k
def L (k : ℕ) := pr A k ∘ₗ A.cycles.val.toLinearMap ∘ₗ S.g
def U (k : ℕ) := S.back k ∘ₗ A.cycles.val.toLinearMap ∘ₗ (S.P k - S.g ∘ₗ S.H k)

lemma H_closed (k : ℕ) (a : A.cycles) (ha : a.val ∈ A.grade k) :
    S.H k a.val = cl a := by
  have h : S.P k a.val = a := by
    apply Subtype.ext
    change pr A k a.val - S.back (k+1) (A.d a.val) = a.val
    rw [pr_same A ha,show A.d a.val = 0 from a.property,map_zero,sub_zero]
  exact congrArg (fun z : A.cycles => cl z) h

lemma H_d (k : ℕ) (a : A) : S.H k (A.d a) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  refine ⟨prev A k a,?_⟩
  change A.d _ = pr A k (A.d a) - S.back (k+1) (A.d (A.d a))
  rw [A.square,map_zero,sub_zero,d_prev]

lemma decomp (k : ℕ) (a : A) :
    pr A k a - S.back (k+1) (A.d a) - S.L k (S.H k a) = A.d (S.U k a) := by
  let z := S.P k a - S.g (S.H k a)
  have hz : z ∈ A.boundaries := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change cl z = 0
    dsimp only [z,cl]
    rw [map_sub,show Ideal.Quotient.mkₐ ℚ A.boundaries (S.g (S.H k a)) = S.H k a from S.cg _]
    exact sub_self _
  obtain ⟨b,hb⟩ := hz
  change (S.P k a).val - pr A k (S.g (S.H k a)).val = A.d (S.back k z.val)
  rw [← hb,back_d,hb]
  change _ = pr A k ((S.P k a).val - (S.g (S.H k a)).val)
  rw [map_sub,pr_same A (S.P_mem k a)]

lemma off {k i : ℕ} {a : A} (ha : a ∈ A.grade i) (h : k ≠ i) :
    S.H k a = 0 ∧ S.U k a = 0 := by
  have e : S.P k a = 0 := by
    apply Subtype.ext
    change pr A k a - prev A (k+1) (S.s (pr A (k+1) (A.d a))) = 0
    rw [pr_other A ha h,pr_other A (A.degree ha) (by omega),map_zero,map_zero,sub_zero]
  simp [H,U,e]
end Splitting

variable (S : Splitting A)
def act (f : A →ₗ[ℚ] A) :=
  X.e.toLinearMap ∘ₗ TensorProduct.map f LinearMap.id ∘ₗ X.e.symm.toLinearMap

def readH (k : ℕ) :=
  TensorProduct.map (S.H k) LinearMap.id ∘ₗ X.e.symm.toLinearMap

def writeH (k : ℕ) : (A.Cohomology ⊗[ℚ] Lambda V) →ₗ[ℚ] T :=
  X.e.toLinearMap ∘ₗ TensorProduct.map (S.L k) LinearMap.id

lemma act_pure (f : A →ₗ[ℚ] A) (a : A) (b : Lambda V) :
    act X f (X.l a * X.r b) = X.l (f a) * X.r b := by
  rw [← X.pure_eq,← X.pure_eq]
  simp [act]

lemma read_pure (k : ℕ) (a : A) (b : Lambda V) :
    readH X S k (X.l a * X.r b) = S.H k a ⊗ₜ[ℚ] b := by
  rw [← X.pure_eq]
  simp [readH]

lemma write_pure (k : ℕ) (a : A.Cohomology) (b : Lambda V) :
    writeH X S k (a ⊗ₜ[ℚ] b) = X.l (S.L k a) * X.r b := by
  simp [writeH,X.pure_eq]

lemma kills {k : ℕ} (h : ↑k < p) (hx : x ∈ F X p n) :
    readH X S k x = 0 ∧ act X (S.back k) x = 0 := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => simp [a,b]
  | smul _ _ _ a => simp [a]
  | mem x hx =>
    obtain ⟨i,j,hi,hn,a,ha,b,hb,rfl⟩ := hx
    have e : k ≠ i := by omega
    rw [read_pure,act_pure,(S.off ha e).1]
    simp [Splitting.back,pr_other A ha e]

lemma lead (k : ℕ) (hx : x ∈ F X k n) :
    x - act X (pr A k) x ∈ F X (↑k+1) n := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,add_sub_add_comm]; exact add_mem a b
  | smul _ _ _ a => rw [map_smul,← smul_sub]; exact Submodule.smul_mem _ _ a
  | mem x hx =>
    obtain ⟨i,j,hi,hn,a,ha,b,hb,rfl⟩ := hx
    rw [act_pure]
    by_cases h : k = i
    · subst k
      rw [pr_same A ha,sub_self]
      exact zero_mem _
    rw [pr_other A ha h,map_zero,zero_mul,sub_zero]
    exact pure_mem X ha hb (by omega) hn

lemma primitive (k : ℕ) (hx : x ∈ F X k n) :
    act X (S.U k) x ∈ F X (↑k-1) (n-1) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul _ _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a
  | mem x hx =>
    obtain ⟨i,j,hi,hn,a,ha,b,hb,rfl⟩ := hx
    rw [act_pure]
    by_cases h : k = i
    · subst i
      cases k with
      | zero => simp [Splitting.U,Splitting.back,prev]
      | succ k =>
        have hu : S.U (k+1) a ∈ A.grade k := by
          simp only [Splitting.U,Splitting.back,LinearMap.comp_apply,prev]
          exact pr_mem A _ _
        exact pure_mem X hu hb (by omega) (by omega)
    rw [(S.off ha h).2,map_zero,zero_mul]
    exact zero_mem _

lemma tensor_decomp (k : ℕ) (x : T) :
    act X (pr A k) x - act X (S.back (k+1)) (baseD X x) -
      writeH X S k (readH X S k x) = baseD X (act X (S.U k) x) := by
  revert x
  refine tensor_ind V T X.r A X.l X.e X.pure_eq _ (by simp) ?_ ?_
  · intro x y h g
    simp only [map_add,add_sub_add_comm,h,g]
  · intro i a ha j b hb
    rw [act_pure,pureD,act_pure,read_pure,write_pure,act_pure,pureD,
      ← sub_mul,← sub_mul,← map_sub,← map_sub,S.decomp]

lemma read_boundary (ht : PureTwist X) (k : ℕ) (hx : x ∈ F X (↑k-1) n) :
    readH X S k (T.d x) = 0 := by
  have e := (kills X S (k := k) (by omega) (raises X ht hx).1).1
  rw [map_sub,sub_eq_zero] at e
  rw [e]
  clear e
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => simp only [map_add,a,b,add_zero]
  | smul _ _ _ a => simp only [map_smul,a,smul_zero]
  | mem x hx =>
    obtain ⟨i,j,hi,hn,a,ha,b,hb,rfl⟩ := hx
    rw [pureD,read_pure,S.H_d,TensorProduct.zero_tmul]

lemma kernel (ht : PureTwist X) (k : ℕ) (hx : x ∈ Z X 2 k n) :
    readH X S k x = 0 ↔ x ∈ B X 2 k n := by
  constructor
  · intro h
    have hd : T.d x ∈ F X (↑k+2) (n+1) := hx.2
    have hb : baseD X x ∈ F X (↑k+2) (n+1) := by
      simpa using sub_mem hd (raises X ht hx.1).1
    have e := tensor_decomp X S k x
    rw [(kills X S (k := k+1) (by omega) hb).2,h,map_zero,sub_zero,sub_zero] at e
    have hu := primitive X S k hx.1
    apply negligible X (by decide) hx (z := act X (S.U k) x)
    · rw [show (↑k:ℤ)-2+1 = ↑k-1 by omega]
      exact hu
    have ht' := (raises X ht hu).1
    rw [show (↑k:ℤ)-1+2 = ↑k+1 by omega,show n-1+1 = n by omega,← e] at ht'
    simpa only [sub_sub_sub_cancel_right] using sub_mem (lead X k hx.1) ht'
  · intro h
    obtain ⟨a,b,ha,_,hb,_,rfl⟩ := (memB X (by decide : (2:ℤ) ≠ 0)).mp h
    rw [show (↑k:ℤ)-2+1 = ↑k-1 by omega] at hb
    rw [map_add,(kills X S (k := k) (by omega) ha).1,read_boundary X S ht k hb,zero_add]

lemma pureZ (ht : PureTwist X) (k l : ℕ) (a : A.cycles) (ha : a.val ∈ A.grade k)
    (b : Lambda V) (hb : b ∈ lambdaGrade V l) :
    X.l a.val * X.r b ∈ Z X 2 k (↑k+↑l) ∧
    readH X S k (X.l a.val * X.r b) = cl a ⊗ₜ[ℚ] b := by
  have h := pure_mem X ha hb le_rfl rfl
  refine ⟨⟨h,?_⟩,by rw [read_pure,S.H_closed k a ha]⟩
  have g := (raises X ht h).1
  rw [pureD,show A.d a.val = 0 from a.property,map_zero,zero_mul,sub_zero] at g
  exact g

lemma image (ht : PureTwist X) (k l : ℕ) :
    (Z X 2 k (↑k+↑l)).map (readH X S k) = tensorH A V k l := by
  apply le_antisymm
  · apply le_trans (Submodule.map_mono (show Z X 2 k (↑k+↑l) ≤ F X k (↑k+↑l) from inf_le_left))
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,hi,hn,a,ha,b,hb,rfl⟩
    change readH X S k (X.l a * X.r b) ∈ tensorH A V k l
    rw [read_pure]
    by_cases e : k = i
    · subst i
      have : l = j := by omega
      subst j
      apply Submodule.subset_span
      exact ⟨S.H k a,⟨S.P k a,S.P_mem k a,rfl⟩,b,hb,rfl⟩
    rw [(S.off ha e).1,TensorProduct.zero_tmul]
    exact zero_mem _
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨a,ha,rfl⟩,b,hb,rfl⟩
  exact ⟨_,(pureZ X S ht k l a ha b hb).1,(pureZ X S ht k l a ha b hb).2⟩

lemma secondPage (ht : PureTwist X) : Second X := by
  obtain ⟨s⟩ := splitting A
  refine ⟨fun _ _ _ => raises X ht,readH X s,fun k l =>
    ⟨image X s ht k l,fun _ => kernel X s ht k⟩,pureZ X s ht,?_⟩
  intro p q i j a c ha hc b hb d hd
  rw [cross _ _ _ _ _ (T.comm (X.right _ _ hb) (X.left _ _ hc)),
    ← map_mul,← map_mul,map_smul,read_pure]
  have e : (a*c).val ∈ A.grade (p+i) := SetLike.mul_mem_graded ha hc
  rw [show s.H (p+i) (a.val*c.val) = cl (a*c) from s.H_closed _ _ e,cl,map_mul]

end JointTopology.BaseDegree

theorem JointTopology.baseDegreeSecondPage : Specs.JointTopology.baseDegreeSecondPage.{u,v,w} := by
  intro A V _ _ T X ht
  exact secondPage X ht
