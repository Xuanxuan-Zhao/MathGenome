import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HTwist
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFreeAlgebra
import Mathlib.Tactic.Abel

noncomputable section
open scoped TensorProduct
namespace JointTopology
open Homotopy Twist
universe u v w u' v' w'
set_option maxHeartbeats 800000

namespace Twist
variable {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y]
  {d : X →ₗ[ℚ] X} {e : Y →ₗ[ℚ] Y} {f : X →ₗ[ℚ] Y}
  {U L : Submodule ℚ X} {W M : Submodule ℚ Y}

/-- Lift the first coordinate by injectivity, then correct it by a cycle
using surjectivity on the class of the remaining second coordinate. -/
theorem liftPair (h : IsoH d e f U L W M)
    (chain : ∀ x, f (d x) = e (f x)) (hf : ∀ x ∈ U, f x ∈ W)
    (hl : ∀ x ∈ L, f x ∈ M)
    (x : X) (hx : x ∈ U) (y : Y) (hy : y ∈ W)
    (dx : d x ∈ L) (dy : f x - e y ∈ M) :
    ∃ a ∈ U, x - d a ∈ L ∧ ∃ b ∈ W, y - f a - e b ∈ M := by
  obtain ⟨a,ha,ra⟩ := h.1 x hx dx y hy dy
  have t : e (y - f a) ∈ M := by
    rw [map_sub, ← chain]
    have r := hl _ ra
    rw [map_sub] at r
    convert M.sub_mem r dy using 1
    abel
  obtain ⟨c,hc,dc,b,hb,r⟩ := h.2 _ (W.sub_mem hy (hf _ ha)) t
  exact ⟨a+c,U.add_mem ha hc,by rw [map_add,← sub_sub]; exact L.sub_mem ra dc,
    b,hb,by rw [map_add,← sub_sub]; exact r⟩

def ExactPair (d : X →ₗ[ℚ] X) (e : Y →ₗ[ℚ] Y) (f : X →ₗ[ℚ] Y)
    (U : Submodule ℚ X) (W : Submodule ℚ Y) : Prop :=
  ∀ x ∈ U, ∀ y ∈ W, d x = 0 → f x = e y →
    ∃ a ∈ U, x = d a ∧ ∃ b ∈ W, y = f a + e b

theorem pairIso (h : ExactPair d e f U W) :
    IsoH d e f U ⊥ W ⊥ := by
  simp only [IsoH, Submodule.mem_bot, sub_eq_zero]
  constructor
  · intro x hx dx y hy dy
    obtain ⟨a,ha,r,_⟩ := h x hx y hy dx dy
    exact ⟨a,ha,r⟩
  · intro y hy dy
    obtain ⟨a,ha,r,b,hb,t⟩ := h 0 U.zero_mem y hy (map_zero _) (by rw [map_zero,dy])
    exact ⟨a,ha,r.symm,b,hb,by rw [t]; abel⟩
end Twist

/-- Induct on the common filtration bound of a cycle and a chosen primitive
of its image. Each application of liftPair leaves a pair one stage lower. -/
theorem exhaustiveComparison : Specs.JointTopology.exhaustiveComparison.{u,v} := by
  intro X Y _ _ _ _ d e f U W F G dd ee h k m
  have stage : ∀ n, ExactPair d e f (F n) (G n) := by
    intro n
    induction n with
    | zero =>
      rw [h.1,k.1]
      simp [ExactPair]
    | succ n ih =>
      intro x hx y hy dx dy
      obtain ⟨a,ha,ra,b,hb,rb⟩ := liftPair (m.2.2 n) m.1 (m.2.1 _) (m.2.1 _) x hx y hy
        (by rw [dx]; exact (F n).zero_mem) (by rw [dy,sub_self]; exact (G n).zero_mem)
      obtain ⟨c,hc,rc,t,ht,rt⟩ := ih _ ra _ rb (by rw [map_sub,dx,dd,sub_zero])
        (by rw [map_sub,m.1,dy,map_sub e,map_sub e,ee,sub_zero])
      exact ⟨a+c,(F _).add_mem ha (h.2.1 (Nat.le_succ n) hc),
        by rw [map_add,← rc]; abel, b+t,(G _).add_mem hb (k.2.1 (Nat.le_succ n) ht),
        by rw [map_add,map_add]; rw [show y = f a + e b + (f c + e t) by rw [← rt]; abel]; abel⟩
  apply pairIso
  intro x hx y hy dx dy
  obtain ⟨i,hi⟩ := (h.2.2.2 x).mp hx
  obtain ⟨j,hj⟩ := (k.2.2.2 y).mp hy
  obtain ⟨a,ha,ra,b,hb,rb⟩ := stage (max i j) x (h.2.1 (le_max_left ..) hi)
    y (k.2.1 (le_max_right ..) hj) dx dy
  exact ⟨a,(h.2.2.2 _).mpr ⟨_,ha⟩,ra,b,(k.2.2.2 _).mpr ⟨_,hb⟩,rb⟩

namespace Twist.Ext
open HFreeAlgebra
variable {V : ℕ → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
  (E : Ext.{u,v,w} V) (B : Ext.{u,v',w'} V)
  {K : Submodule ℚ E.A} {i n : ℕ}

theorem induction (P : E.T → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (pure : ∀ i a, a ∈ E.A.grade i → ∀ j b, b ∈ lambdaGrade V j → P (E.term a b)) :
    ∀ z, P z := tensor_ind V E.T E.r E.A E.l.toAlgHom E.equiv E.pure P zero add pure

theorem mem {a b} (hi : i < n) (ha : a ∈ K) (hb : b ∈ lambdaGrade V i) :
    E.term a b ∈ E.stage K n :=
  Submodule.subset_span ⟨i,hi,a,ha,b,hb,rfl⟩

theorem mono {m : ℕ} (h : n ≤ m) : E.stage K n ≤ E.stage K m := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,a,ha,b,hb,rfl⟩
  exact E.mem (hi.trans_le h) ha hb

theorem stable (low : E.Lowers K) (dk : ∀ a ∈ K, E.A.d a ∈ K) :
    ∀ n x, x ∈ E.stage K n → E.T.d x ∈ E.stage K n := by
  intro n x hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem z hz =>
    obtain ⟨i,hi,a,ha,b,hb,rfl⟩ := hz
    exact (Submodule.sub_mem_iff_left _ (E.mem hi (dk a ha) hb)).mp
      (E.mono hi.le (low i a ha b hb))

theorem start : E.stage K 0 = ⊥ := by simp [stage]

theorem filtered (low : E.Lowers ⊤) : Filtered E.T.d ⊤ E.F := by
  refine ⟨E.start,fun _ _ h => E.mono h,E.stable low (by simp),?_⟩
  simp only [Submodule.mem_top,true_iff]
  apply E.induction
  · exact ⟨0,Submodule.zero_mem _⟩
  · rintro x y ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨max i j,Submodule.add_mem _ (E.mono (le_max_left ..) hi) (E.mono (le_max_right ..) hj)⟩
  · intro _ a _ i b hb
    exact ⟨i+1,E.mem (Nat.lt_succ_self _) trivial hb⟩

def proj (i : ℕ) : E.T →ₗ[ℚ] E.T :=
  E.equiv.toLinearMap.comp ((TensorProduct.map (LinearMap.id : E.A →ₗ[ℚ] E.A)
    (GradedAlgebra.proj (lambdaGrade V) i)).comp E.equiv.symm.toLinearMap)

theorem proj_term (a b) (hb : b ∈ lambdaGrade V i) :
    E.proj i (E.term a b) = E.term a b := by
  unfold term
  rw [← E.pure]
  simp [proj,GradedAlgebra.proj_apply,DirectSum.decompose_of_mem _ hb]

theorem proj_zero {x} (hx : x ∈ E.stage K n) : E.proj n x = 0 := by
  induction hx using Submodule.span_induction with
  | zero => exact map_zero _
  | add _ _ _ _ h k => rw [map_add,h,k,zero_add]
  | smul _ _ _ h => rw [map_smul,h,smul_zero]
  | mem z hz =>
    obtain ⟨i,hi,a,ha,b,hb,rfl⟩ := hz
    unfold term
    rw [← E.pure]
    simp [proj,GradedAlgebra.proj_apply,DirectSum.decompose_of_mem _ hb,
      DirectSum.of_eq_of_ne _ _ _ hi.ne']

theorem split (K : Submodule ℚ E.A) : E.Split K := by
  intro i
  constructor
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,a,ha,b,hb,rfl⟩
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|h
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨a,ha,b,hb,rfl⟩)
      · exact Submodule.mem_sup_left (E.mem h ha hb)
    · refine sup_le (E.mono (Nat.le_succ _)) (Submodule.span_le.mpr ?_)
      rintro _ ⟨a,ha,b,hb,rfl⟩
      exact E.mem (Nat.lt_succ_self _) ha hb
  · rw [Submodule.disjoint_def]
    intro x hx hy
    suffices E.proj i x = x from this.symm.trans (E.proj_zero hx)
    clear hx
    induction hy using Submodule.span_induction with
    | zero => exact map_zero _
    | add _ _ _ _ h k => rw [map_add,h,k]
    | smul _ _ _ h => rw [map_smul,h]
    | mem z hz =>
      obtain ⟨a,ha,b,hb,rfl⟩ := hz
      exact E.proj_term a b hb
end Twist.Ext

theorem generatorStages : Specs.JointTopology.generatorStages.{u,v,w} :=
  fun E low => ⟨E.filtered low,E.split ⊤⟩

theorem generatorFiltrationComparison :
    Specs.JointTopology.generatorFiltrationComparison.{u,v,w,u',v',w'} :=
  fun E B f l k _ h => exhaustiveComparison _ _ f _ _ _ _ E.T.square B.T.square
    (E.filtered l) (B.filtered k) h
namespace Twist.Ext
open HFreeAlgebra
variable {V : ℕ → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
  (E : Ext.{u,v,w} V) (B : Ext.{u,v',w'} V)

theorem rgrade (i b) (hb : b ∈ lambdaGrade V i) : E.r b ∈ E.T.grade i := by
  induction hb using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem z hz =>
    change Monomial V i z at hz
    induction hz with
    | unit => rw [map_one]; exact SetLike.one_mem_graded _
    | cons j x _ h => rw [map_mul]; exact SetLike.mul_mem_graded (E.rg j x) h

theorem ext_map {R : CDGA} (g h : E.T →ₐ[ℚ] R)
    (hl : ∀ a, g (E.l.toAlgHom a) = h (E.l.toAlgHom a))
    (hr : ∀ i x, g (E.gen i x) = h (E.gen i x)) : g = h := by
  have eq : g.comp E.r = h.comp E.r := gen_ext V hr
  apply AlgHom.ext
  refine E.induction (fun x => g x = h x) (by simp) (fun x y hx hy => by rw [map_add,map_add,hx,hy]) ?_
  intro i a _ j b _
  unfold term
  rw [map_mul,map_mul,hl,show g (E.r b) = h (E.r b) from DFunLike.congr_fun eq b]

theorem over_left {f : CDGA.Hom E.A B.A} {g : CDGA.Hom E.T B.T} (h : E.Over B f g)
    (a) : g.toAlgHom (E.l.toAlgHom a) = B.l.toAlgHom (f.toAlgHom a) := by
  simpa [term] using h a 1

theorem over_right {f : CDGA.Hom E.A B.A} {g : CDGA.Hom E.T B.T} (h : E.Over B f g)
    (b) : g.toAlgHom (E.r b) = B.r b := by simpa [term] using h 1 b

theorem extend (p : E.TwistData) (f : CDGA.Hom E.A B.A)
    (z : ∀ i, V i →ₗ[ℚ] B.T) (zg : ∀ i x, z i x ∈ B.T.grade i)
    (zd : ∀ i x, B.T.d (z i x) = B.l.toAlgHom (f.toAlgHom (p.omega i x))) :
    ∃ g : CDGA.Hom E.T B.T, (∀ a, g.toAlgHom (E.l.toAlgHom a) = B.l.toAlgHom (f.toAlgHom a)) ∧
      ∀ i x, g.toAlgHom (E.gen i x) = z i x := by
  obtain ⟨R,hR,_⟩ := universal V B.T z (fun i j x y => B.T.comm (zg i x) (zg j y))
  let L := B.l.toAlgHom.comp f.toAlgHom
  have lg {i a} (ha : a ∈ E.A.grade i) : L a ∈ B.T.grade i := B.l.graded (f.graded ha)
  have rg (i b) (hb : b ∈ lambdaGrade V i) : R b ∈ B.T.grade i := by
    induction hb using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
    | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
    | mem b hb =>
      change Monomial V i b at hb
      induction hb with
      | unit => rw [map_one]; exact SetLike.one_mem_graded _
      | cons j x _ h => rw [map_mul,hR]; exact SetLike.mul_mem_graded (zg j x) h
  let G := (LinearMap.mul' ℚ B.T).comp
    ((TensorProduct.map L.toLinearMap R.toLinearMap).comp E.equiv.symm.toLinearMap)
  have pure (a b) : G (E.l.toAlgHom a * E.r b) = L a * R b := by
    rw [← E.pure]
    simp [G]
  have left (a) : G (E.l.toAlgHom a) = L a := by simpa using pure a 1
  have right (b) : G (E.r b) = R b := by simpa using pure 1 b
  have mul : ∀ x y, G (x*y) = G x * G y := by
    apply E.induction
    · simp
    · intro x y hx hy t
      rw [add_mul,map_add,hx,hy,map_add,add_mul]
    intro i a ha j b hb
    apply E.induction
    · simp
    · intro x y hx hy
      rw [mul_add,map_add,hx,hy,map_add,mul_add]
    intro k c hc m t ht
    unfold term
    rw [cross _ _ _ _ _ (E.T.comm (E.rgrade j b hb) (E.l.graded hc)),map_smul,
      ← map_mul,← map_mul,pure,pure,pure,map_mul,map_mul,
      cross _ _ _ _ _ (B.T.comm (rg j b hb) (lg hc))]
  let g : E.T →ₐ[ℚ] B.T := AlgHom.ofLinearMap G (by simpa using left 1) mul
  have grade {n x} (hx : x ∈ E.T.grade n) : G x ∈ B.T.grade n := by
    refine tensor_hom_ind V E.T E.r E.A E.l.toAlgHom (fun _ _ => E.l.graded)
      E.equiv E.pure n (fun y => G y ∈ B.T.grade n) (by simp)
      (fun _ _ h k => by rw [map_add]; exact add_mem h k) E.rgrade ?_ x hx
    rintro i a ha j b hb rfl
    rw [pure]
    exact SetLike.mul_mem_graded (lg ha) (rg j b hb)
  have prod {i x y} (hx : x ∈ E.T.grade i) (dx : G (E.T.d x) = B.T.d (G x))
      (dy : G (E.T.d y) = B.T.d (G y)) : G (E.T.d (x*y)) = B.T.d (G (x*y)) := by
    rw [E.T.leibniz,E.T.parity_mem hx,map_add,mul,mul,map_smul,dx,dy,mul,
      B.T.leibniz,B.T.parity_mem (grade hx)]
  have chain : ∀ x, G (E.T.d x) = B.T.d (G x) := by
    refine E.induction (fun x => G (E.T.d x) = B.T.d (G x)) (by simp) (fun _ _ h k => by rw [map_add,map_add,h,k,map_add,map_add]) ?_
    intro i a ha j b hb
    apply prod (E.l.graded ha)
    · rw [← E.l.chain,left,left]
      simp only [L,AlgHom.comp_apply,f.chain,B.l.chain]
    induction hb using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => rw [map_add,map_add,map_add,h,k,map_add,map_add]
    | smul _ _ _ h => rw [map_smul,map_smul,map_smul,h,map_smul,map_smul]
    | mem b hb =>
      change Monomial V j b at hb
      induction hb with
      | unit => rw [map_one,E.T.d_one,map_zero,show G 1 = 1 by simpa using left 1,B.T.d_one]
      | cons j x _ h =>
        rw [map_mul]
        apply prod (E.rg j x) _ h
        rw [show E.T.d (E.r (generator V j x)) = _ from p.rule j x,left,right,hR,zd]
        rfl
  exact ⟨⟨g,fun hx => grade hx,chain⟩,left,fun i x => (right _).trans (hR i x)⟩

theorem base_mul {n x} (hx : x ∈ E.F n) (a) : E.l.toAlgHom a * x ∈ E.F n := by
  induction hx using Submodule.span_induction with
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ h k => rw [mul_add]; exact add_mem h k
  | smul _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨i,hi,c,_,b,hb,rfl⟩ := hx
    unfold term
    rw [← mul_assoc,← map_mul]
    exact E.mem hi trivial hb

theorem gen_mul {n x} (hx : x ∈ E.F n) (i) (v : V i) :
    E.gen i v * x ∈ E.F (i+n) := by
  induction hx using Submodule.span_induction with
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ h k => rw [mul_add]; exact add_mem h k
  | smul _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨j,hj,a,_,b,hb,rfl⟩ := hx
    unfold term
    induction a using DirectSum.Decomposition.inductionOn E.A.grade with
    | zero => simp
    | add a c h k => rw [map_add,add_mul,mul_add]; exact add_mem (h trivial) (k trivial)
    | @homogeneous m a =>
      change E.r (generator V i v) * _ ∈ _
      rw [← mul_assoc,E.T.comm (E.rg i v) (E.l.graded a.property),smul_mul_assoc,
        mul_assoc,← map_mul]
      exact Submodule.smul_mem _ _ (E.mem (Nat.add_lt_add_left hj i) trivial
        (SetLike.mul_mem_graded (gen_mem V i v) hb))

theorem lowers [Subsingleton (V 0)] (p : E.TwistData) : E.Lowers ⊤ := by
  have dr (i b) (hb : b ∈ lambdaGrade V i) : E.T.d (E.r b) ∈ E.F i := by
    induction hb using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => rw [map_add,map_add]; exact add_mem h k
    | smul _ _ _ h => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ h
    | mem b hb =>
      change Monomial V i b at hb
      induction hb with
      | unit => simp [E.T.d_one]
      | @cons n w j x hw ih =>
        by_cases hj : j = 0
        · subst j
          rw [Subsingleton.elim x 0]
          simp
        rw [map_mul,E.T.leibniz,E.T.parity_mem (E.rg j x),smul_mul_assoc,
          show E.T.d (E.r (generator V j x)) = _ from p.rule j x]
        exact add_mem (E.mem (show n < j+n by omega) trivial (Submodule.subset_span hw))
          (Submodule.smul_mem _ _ (E.gen_mul ih j x))
  intro i a _ b hb
  unfold term
  rw [E.T.leibniz,← E.l.chain,add_sub_cancel_left]
  induction a using DirectSum.Decomposition.inductionOn E.A.grade with
  | zero => simp
  | add a c h k => rw [map_add,map_add,add_mul]; exact add_mem (h trivial) (k trivial)
  | @homogeneous m a =>
    rw [E.T.parity_mem (E.l.graded a.property),smul_mul_assoc]
    exact Submodule.smul_mem _ _ (E.base_mul (dr i b hb) _)

theorem shifted (p : E.TwistData) (q : B.TwistData) (f : CDGA.Hom E.A B.A)
    (β : ∀ i, V i →ₗ[ℚ] B.A) (hg : ∀ i x, β i x ∈ B.A.grade i)
    (hd : ∀ i x, B.A.d (β i x) = f.toAlgHom (p.omega i x) - q.omega i x) :
    ∃ g, E.Shift B f β g := by
  let z := fun i => B.gen i + B.l.toAlgHom.toLinearMap.comp (β i)
  have zd (i x) : B.T.d (z i x) = B.l.toAlgHom (f.toAlgHom (p.omega i x)) := by
    change B.T.d (B.gen i x + B.l.toAlgHom (β i x)) = _
    rw [map_add,q.rule,← B.l.chain,hd,map_sub]
    abel
  obtain ⟨g,l,r⟩ := E.extend B p f z (fun i x => add_mem (B.rg i x) (B.l.graded (hg i x))) zd
  refine ⟨g,l,r,?_⟩
  have rr (i b) (hb : b ∈ lambdaGrade V i) : g.toAlgHom (E.r b) ∈ B.F (i+1) := by
    induction hb using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => rw [map_add,map_add]; exact add_mem h k
    | smul _ _ _ h => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ h
    | mem b hb =>
      change Monomial V i b at hb
      induction hb with
      | unit =>
        rw [map_one,map_one]; simpa [term] using B.mem (Nat.lt_succ_self 0) (show (1 : B.A) ∈ (⊤ : Submodule ℚ B.A) from trivial)
          (SetLike.one_mem_graded (lambdaGrade V))
      | @cons n w j x hw ih =>
        rw [map_mul,map_mul,show g.toAlgHom (E.r (generator V j x)) =
          B.gen j x + B.l.toAlgHom (β j x) from r j x,add_mul,Nat.add_assoc]
        exact add_mem (B.gen_mul ih j x) (B.mono (Nat.le_add_left ..) (B.base_mul ih _))
  intro n x hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨i,hi,a,_,b,hb,rfl⟩ := hx
    unfold term
    rw [map_mul,l]
    exact B.base_mul (B.mono hi (rr i b hb)) _

end Twist.Ext

namespace Twist
theorem inverse {A B : CDGA} (f : CDGA.Hom A B) (hf : Function.Bijective f.toAlgHom) :
    ∃ g : CDGA.Hom B A, (∀ x, g.toAlgHom (f.toAlgHom x) = x) ∧
      ∀ y, f.toAlgHom (g.toAlgHom y) = y := by
  let e := AlgEquiv.ofBijective f.toAlgHom hf
  have r (y) : f.toAlgHom (e.symm y) = y := e.apply_symm_apply y
  refine ⟨⟨e.symm.toAlgHom,?_,?_⟩,e.symm_apply_apply,r⟩
  · intro i y hy
    have proj (x) : f.toAlgHom (GradedAlgebra.proj A.grade i x) =
        GradedAlgebra.proj B.grade i (f.toAlgHom x) := by
      induction x using DirectSum.Decomposition.inductionOn A.grade with
      | zero => simp
      | add x y h k => rw [map_add,map_add,h,k,map_add,map_add]
      | @homogeneous j x =>
        rw [GradedAlgebra.proj_apply,GradedAlgebra.proj_apply,DirectSum.decompose_of_mem _ x.property,
          DirectSum.decompose_of_mem _ (f.graded x.property)]
        by_cases h : i = j
        · subst i; simp
        · simp [DirectSum.of_eq_of_ne _ _ _ h]
    have eq : e.symm y = GradedAlgebra.proj A.grade i (e.symm y) := by
      apply hf.1
      rw [proj,r,GradedAlgebra.proj_apply,DirectSum.decompose_of_mem _ hy,DirectSum.of_eq_same]
    change e.symm y ∈ _
    rw [eq]
    exact (DirectSum.decompose A.grade _ i).property
  · intro y
    apply hf.1
    change f.toAlgHom (e.symm (B.d y)) = f.toAlgHom (A.d (e.symm y))
    rw [f.chain,r,r]

theorem Ext.cancelShift {V : ℕ → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (E B : Ext V) (f : CDGA.Hom E.A B.A) (g : CDGA.Hom B.A E.A)
    (β : ∀ i, V i →ₗ[ℚ] B.A) (γ : ∀ i, V i →ₗ[ℚ] E.A)
    (F : CDGA.Hom E.T B.T) (G : CDGA.Hom B.T E.T)
    (h : E.Shift B f β F) (k : B.Shift E g γ G)
    (l : ∀ x, g.toAlgHom (f.toAlgHom x) = x)
    (r : ∀ i x, γ i x + g.toAlgHom (β i x) = 0) :
    ∀ x, G.toAlgHom (F.toAlgHom x) = x := by
  have eq : G.toAlgHom.comp F.toAlgHom = AlgHom.id ℚ E.T := by
    apply E.ext_map (R := E.T)
    · intro a
      simp only [AlgHom.comp_apply,h.1,k.1,l,AlgHom.id_apply]
    · intro i x
      simp only [AlgHom.comp_apply,h.2.1,map_add,k.2.1,k.1,AlgHom.id_apply]
      rw [add_assoc,← map_add,r,map_zero,add_zero]
  exact fun x => DFunLike.congr_fun eq x
end Twist

theorem twistSubstitution : Specs.JointTopology.twistSubstitution.{u,v,w,v',w'} := by
  intro V _ _ E B p q f β hg hd
  obtain ⟨F,h⟩ := E.shifted B p q f β hg hd
  refine ⟨F,⟨h,?_⟩,?_⟩
  · intro hf
    obtain ⟨g,l,r⟩ := inverse f hf
    let γ := fun i => -(g.toAlgHom.toLinearMap.comp (β i))
    have cg (i x) : γ i x ∈ E.A.grade i := neg_mem (g.graded (hg i x))
    have cd (i x) : E.A.d (γ i x) = g.toAlgHom (q.omega i x) - p.omega i x := by
      change E.A.d (-g.toAlgHom (β i x)) = _
      rw [map_neg,← g.chain,hd,map_sub,l,neg_sub]
    obtain ⟨G,k⟩ := B.shifted E q p g γ cg cd
    have a := E.cancelShift B f g β γ F G h k l (fun i x => neg_add_cancel _)
    have b := B.cancelShift E g f γ β G F k h r (fun i x => by
      change β i x + f.toAlgHom (-g.toAlgHom (β i x)) = 0
      rw [map_neg,r,add_neg_cancel])
    exact ⟨⟨Function.LeftInverse.injective a,Function.RightInverse.surjective b⟩,
      fun n x hx => by simpa only [a] using k.2.2 n _ hx⟩
  · rintro ⟨G,gG,cG⟩ ⟨k,_⟩
    have eq : G = F.toAlgHom := E.ext_map (R := B.T) _ _
      (fun a => (k.1 a).trans (h.1 a).symm) (fun i x => (k.2.1 i x).trans (h.2.1 i x).symm)
    cases F
    cases eq
    rfl

theorem twistNaturality : Specs.JointTopology.twistNaturality := by
  intro V _ _ E B C D a b f h β γ A B' F H ha hb hf hh l r
  have eq : B'.toAlgHom.comp F.toAlgHom = H.toAlgHom.comp A.toAlgHom := by
    apply E.ext_map (R := D.T)
    · intro x
      simp only [AlgHom.comp_apply,hf.1,E.over_left B ha,C.over_left D hb,hh.1,l]
    · intro i x
      have ra : A.toAlgHom (E.gen i x) = B.gen i x := E.over_right B ha _
      have rb : B'.toAlgHom (C.gen i x) = D.gen i x := C.over_right D hb _
      simp only [AlgHom.comp_apply,hf.2.1,map_add,rb,C.over_left D hb,r,ra,hh.2.1]
  exact fun x => DFunLike.congr_fun eq x

namespace Twist
variable {A B : CDGA} (f : CDGA.Hom A B)

theorem quasi_iff : f.IsQuasiIso ↔ IsoH A.d B.d f.toAlgHom.toLinearMap ⊤ ⊥ ⊤ ⊥ := by
  simp only [IsoH,Submodule.mem_top,Submodule.mem_bot,true_implies,true_and,
    sub_eq_zero,AlgHom.toLinearMap_apply]
  have eq (x : A.cycles) : f.onCohomology (Ideal.Quotient.mk A.boundaries x) =
      Ideal.Quotient.mk B.boundaries (f.onCycles x) := rfl
  constructor
  · intro hf
    constructor
    · intro x hx y hy
      let z : A.cycles := ⟨x,hx⟩
      have hz : Ideal.Quotient.mk A.boundaries z = 0 := hf.1 (by
        rw [map_zero,eq,Ideal.Quotient.eq_zero_iff_mem]
        exact ⟨y,hy.symm⟩)
      obtain ⟨a,ha⟩ := (Ideal.Quotient.eq_zero_iff_mem.mp hz : ∃ a, A.d a = x)
      exact ⟨a,ha.symm⟩
    · intro y hy
      let z : B.cycles := ⟨y,hy⟩
      obtain ⟨x,hx⟩ := hf.2 (Ideal.Quotient.mk B.boundaries z)
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [eq] at hx
      obtain ⟨b,hb⟩ := (Ideal.Quotient.eq.mp hx.symm : ∃ b, B.d b = y - f.toAlgHom a.val)
      exact ⟨a.val,a.property,b,hb.symm⟩
  · rintro ⟨inj,sur⟩
    constructor
    · intro x y h
      obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (x-y)
      have t : f.onCohomology (Ideal.Quotient.mk A.boundaries z) = 0 := by
        rw [hz,map_sub,h,sub_self]
      rw [eq,Ideal.Quotient.eq_zero_iff_mem] at t
      obtain ⟨b,hb⟩ := (t : ∃ b, B.d b = f.toAlgHom z.val)
      obtain ⟨a,ha⟩ := inj z.val z.property b hb.symm
      exact sub_eq_zero.mp (hz.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ⟨a,ha.symm⟩))
    · intro y
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a,ha,b,hb⟩ := sur z.val z.property
      exact ⟨Ideal.Quotient.mk A.boundaries ⟨a,ha⟩,by
        rw [eq]
        symm; apply Ideal.Quotient.eq.mpr; exact ⟨b,hb.symm⟩⟩

theorem exact_of_quasi (h : f.IsQuasiIso) :
    ExactPair A.d B.d f.toAlgHom.toLinearMap ⊤ ⊤ := by
  intro x hx y hy dx dy
  obtain ⟨a,ha,ra,b,hb,rb⟩ := liftPair ((quasi_iff f).mp h) f.chain (by simp)
    (by simp) x hx y hy (by simpa) (by rw [dy,sub_self]; exact zero_mem _)
  rw [Submodule.mem_bot,sub_eq_zero] at ra rb
  exact ⟨a,ha,ra,b,hb,by rw [← rb]; abel⟩
end Twist
namespace Twist.Ext
open HFreeAlgebra
variable {V : ℕ → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
  (E : Ext.{u,v,w} V) (B : Ext.{u,v',w'} V)

variable {n : ℕ} {I : Type*} (b : Module.Basis I ℚ (lambdaGrade V n))

def coord (j : I) : Lambda V →ₗ[ℚ] ℚ :=
  (b.coord j).comp ((GradedAlgebra.proj (lambdaGrade V) n).codRestrict _ (fun x =>
    (DirectSum.decompose (lambdaGrade V) x n).property))

def coeff (j : I) : E.T →ₗ[ℚ] E.A :=
  (TensorProduct.rid ℚ E.A).toLinearMap.comp ((TensorProduct.map LinearMap.id
    (coord b j)).comp E.equiv.symm.toLinearMap)

theorem coeff_term (j : I) (a t) :
    E.coeff b j (E.term a t) = coord b j t • a := by
  unfold term
  rw [← E.pure]
  simp [coeff]

theorem vanish (j : I) {x} (hx : x ∈ E.F n) : E.coeff b j x = 0 := by
  induction hx using Submodule.span_induction with
  | zero => exact map_zero _
  | add _ _ _ _ h k => rw [map_add,h,k,zero_add]
  | smul _ _ _ h => rw [map_smul,h,smul_zero]
  | mem x hx =>
    obtain ⟨i,hi,a,_,t,ht,rfl⟩ := hx
    rw [E.coeff_term]
    have z : GradedAlgebra.proj (lambdaGrade V) n t = 0 := by
      simp [GradedAlgebra.proj_apply,DirectSum.decompose_of_mem _ ht,
        DirectSum.of_eq_of_ne _ _ _ hi.ne']
    have h : coord b j t = 0 := by
      change b.coord j _ = 0
      rw [← map_zero (b.coord j)]
      apply congrArg (b.coord j)
      exact Subtype.ext z
    rw [h,zero_smul]

theorem coeff_d (low : E.Lowers ⊤) (j : I) {x} (hx : x ∈ E.F (n+1)) :
    E.coeff b j (E.T.d x) = E.A.d (E.coeff b j x) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | smul _ _ _ h => rw [map_smul,map_smul,h,map_smul,map_smul]
  | mem x hx =>
    obtain ⟨i,hi,a,ha,t,ht,rfl⟩ := hx
    have z := E.vanish b j (E.mono (Nat.le_of_lt_succ hi) (low i a ha t ht))
    rw [map_sub,sub_eq_zero] at z
    rw [z,E.coeff_term,E.coeff_term,map_smul]

theorem coeff_map {f : CDGA.Hom E.A B.A} {g : CDGA.Hom E.T B.T}
    (h : E.Over B f g) (j : I) : ∀ x,
    B.coeff b j (g.toAlgHom x) = f.toAlgHom (E.coeff b j x) := by
  apply E.induction
  · simp
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,map_add,map_add]
  intro i a _ k t _
  rw [h,B.coeff_term,E.coeff_term,map_smul]

/-- At the top generator degree only finitely many basis coordinates occur.
Allow enlarging the support so two representatives can use the same index set. -/
theorem expand {x} (hx : x ∈ E.F (n+1)) :
    ∃ S : Finset I, ∀ T : Finset I, S ⊆ T →
      x - ∑ j ∈ T, E.term (E.coeff b j x) (b j).val ∈ E.F n := by
  classical
  induction hx using Submodule.span_induction with
  | zero => exact ⟨∅,fun _ _ => by simp [term]⟩
  | add x y _ _ h k =>
    obtain ⟨S,h⟩ := h
    obtain ⟨R,k⟩ := k
    refine ⟨S ∪ R, fun T ht => ?_⟩
    have t := Submodule.add_mem (E.F n) (h T (Finset.union_subset_iff.mp ht).1)
      (k T (Finset.union_subset_iff.mp ht).2)
    simp only [map_add,term,add_mul,Finset.sum_add_distrib]
    unfold term at t
    convert t using 1
    abel
  | smul r x _ h =>
    obtain ⟨S,h⟩ := h
    refine ⟨S, fun T ht => ?_⟩
    simpa only [term,map_smul,smul_mul_assoc,← Finset.smul_sum,smul_sub] using
      (E.F n).smul_mem r (h T ht)
  | mem x hx =>
    obtain ⟨i,hi,a,ha,t,ht,rfl⟩ := hx
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · let v : lambdaGrade V i := ⟨t,ht⟩
      refine ⟨(b.repr v).support,fun T hT => ?_⟩
      have eq : (∑ j ∈ T, b.repr v j • b j) = v := by
        calc
          _ = ∑ j ∈ (b.repr v).support, b.repr v j • b j := (Finset.sum_subset hT (by
            intro j _ hj; rw [Finsupp.notMem_support_iff.mp hj,zero_smul])).symm
          _ = v := b.linearCombination_repr v
      have co (j : I) : coord b j t = b.repr v j := by
        change b.coord j _ = b.coord j v
        congr 1
        apply Subtype.ext
        change GradedAlgebra.proj (lambdaGrade V) i t = t
        simp [GradedAlgebra.proj_apply,DirectSum.decompose_of_mem _ ht]
      have te : (∑ j ∈ T, b.repr v j • (b j).val) = t := by
        simpa using congrArg (lambdaGrade V i).subtype eq
      simp only [E.coeff_term,co]
      unfold term
      simp only [map_smul,smul_mul_assoc,← mul_smul_comm,← Finset.mul_sum]
      simp only [← map_smul,← map_sum,te,sub_self,zero_mem]
    · have low := E.mem lt ha ht
      refine ⟨∅,fun _ _ => ?_⟩
      simp only [fun j => E.vanish b j low]
      simpa [term] using low

def assemble (S : Finset I) (a : I → E.A) := ∑ j ∈ S, E.term (a j) (b j).val

theorem assembled (S : Finset I) (a : I → E.A) : E.assemble b S a ∈ E.F (n+1) :=
  Submodule.sum_mem _ fun j _ => E.mem (Nat.lt_succ_self _) trivial (b j).property

theorem assembled_d (low : E.Lowers ⊤) (S : Finset I) (a : I → E.A) :
    E.T.d (E.assemble b S a) - E.assemble b S (fun j => E.A.d (a j)) ∈ E.F n := by
  unfold assemble
  rw [map_sum,← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun j _ => low n _ trivial _ (b j).property

theorem layer {f : CDGA.Hom E.A B.A} {g : CDGA.Hom E.T B.T}
    (h : E.Over B f g) (hf : f.IsQuasiIso) (low : E.Lowers ⊤) (low' : B.Lowers ⊤)
    (m : ℕ) : IsoH E.T.d B.T.d g.toAlgHom.toLinearMap (E.F (m+1)) (E.F m)
      (B.F (m+1)) (B.F m) := by
  classical
  let c := Module.Basis.ofVectorSpace ℚ ↥(lambdaGrade V m)
  have pair (x) (hx : x ∈ E.F (m+1)) (y) (hy : y ∈ B.F (m+1))
      (dx : E.T.d x ∈ E.F m) (dy : g.toAlgHom x - B.T.d y ∈ B.F m) :
      ∃ a ∈ E.F (m+1), x - E.T.d a ∈ E.F m ∧
        ∃ t ∈ B.F (m+1), y - g.toAlgHom a - B.T.d t ∈ B.F m := by
    have solve (j) := exact_of_quasi f hf (E.coeff c j x) trivial (B.coeff c j y) trivial
      ((E.coeff_d c low j hx).symm.trans (E.vanish c j dx)) (by
        have z := B.vanish c j dy
        rw [map_sub,E.coeff_map B c h,B.coeff_d c low' j hy,sub_eq_zero] at z
        exact z)
    simp only [Submodule.mem_top,true_and,AlgHom.toLinearMap_apply] at solve
    choose a ha t ht using solve
    obtain ⟨S,hS⟩ := E.expand c hx
    obtain ⟨R,hR⟩ := B.expand c hy
    let T := S ∪ R
    refine ⟨E.assemble c T a,E.assembled c T a,?_,B.assemble c T t,B.assembled c T t,?_⟩
    · have z := hS T Finset.subset_union_left
      simp only [ha] at z
      change x - E.assemble c T (fun j => E.A.d (a j)) ∈ E.F m at z
      convert (E.F m).sub_mem z (E.assembled_d c low T a) using 1
      abel
    · have z := hR T Finset.subset_union_right
      simp only [ht,term,map_add,add_mul,Finset.sum_add_distrib] at z
      have eq : g.toAlgHom (E.assemble c T a) = B.assemble c T (fun j => f.toAlgHom (a j)) := by
        simp only [assemble,map_sum]
        exact Finset.sum_congr rfl (fun j _ => h _ _)
      rw [eq]
      change y - (B.assemble c T (fun j => f.toAlgHom (a j)) +
        B.assemble c T (fun j => B.A.d (t j))) ∈ B.F m at z
      convert (B.F m).sub_mem z (B.assembled_d c low' T t) using 1
      abel
  constructor
  · intro x hx dx y hy dy
    obtain ⟨a,ha,ra,_⟩ := pair x hx y hy dx dy
    exact ⟨a,ha,ra⟩
  · intro y hy dy
    obtain ⟨a,ha,ra,t,ht,r⟩ := pair 0 (zero_mem _) y hy (by simp)
      (by rw [map_zero,zero_sub]; exact neg_mem dy)
    rw [zero_sub,neg_mem_iff] at ra
    exact ⟨a,ha,ra,t,ht,r⟩

variable {f : CDGA.Hom E.A B.A} {g : CDGA.Hom E.T B.T}

theorem maps (h : E.Over B f g) (n x) (hx : x ∈ E.F n) : g.toAlgHom x ∈ B.F n := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ u v => rw [map_add]; exact add_mem u v
  | smul _ _ _ u => rw [map_smul]; exact Submodule.smul_mem _ _ u
  | mem x hx =>
    obtain ⟨i,hi,a,_,t,ht,rfl⟩ := hx
    rw [h]
    exact B.mem hi trivial ht

theorem quasi (h : E.Over B f g) (hf : f.IsQuasiIso)
    (low : E.Lowers ⊤) (low' : B.Lowers ⊤) :
    Layers E.T.d B.T.d g.toAlgHom.toLinearMap E.F B.F ∧ g.IsQuasiIso := by
  have t : Layers E.T.d B.T.d g.toAlgHom.toLinearMap E.F B.F :=
    ⟨g.chain,E.maps B h,E.layer B h hf low low'⟩
  exact ⟨t,(quasi_iff g).mpr (generatorFiltrationComparison E B _ low low'
    (fun _ _ => g.graded) t)⟩

/-- A linear section suffices. Subtracting the section of the restriction
replaces each coefficient by an element of the base kernel. -/
theorem restriction (h : E.Over B f g) (hf : Function.Surjective f.toAlgHom)
    (low : E.Lowers ⊤) :
    Function.Surjective g.toAlgHom ∧
    let K := LinearMap.ker f.toAlgHom.toLinearMap
    let L := LinearMap.ker g.toAlgHom.toLinearMap
    Filtered E.T.d L (E.stage K) ∧ E.Split K ∧ E.Lowers K ∧
      ∀ n, E.stage K n = E.F n ⊓ L := by
  let K := LinearMap.ker f.toAlgHom.toLinearMap
  let L := LinearMap.ker g.toAlgHom.toLinearMap
  obtain ⟨s,hs⟩ := f.toAlgHom.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hf)
  have sec (x) : f.toAlgHom (s x) = x := DFunLike.congr_fun hs x
  let S := E.equiv.toLinearMap.comp ((TensorProduct.map s (LinearMap.id : Lambda V →ₗ[ℚ] Lambda V)).comp
    B.equiv.symm.toLinearMap)
  have pure (a t) : S (B.term a t) = E.term (s a) t := by
    unfold term
    rw [← B.pure,← E.pure]
    simp [S]
  have right : ∀ x, g.toAlgHom (S x) = x := by
    apply B.induction
    · simp
    · intro x y u v
      rw [map_add,map_add,u,v]
    intro i a _ j t _
    rw [pure,h,sec]
  have eq (n) : E.stage K n = E.F n ⊓ L := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,a,ha,t,ht,rfl⟩
      refine ⟨E.mem hi trivial ht,?_⟩
      change g.toAlgHom (E.term a t) = 0
      rw [h,show f.toAlgHom a = 0 from ha]
      simp [term]
    · rintro x ⟨hx,hg⟩
      suffices x - S (g.toAlgHom x) ∈ E.stage K n by
        simpa [show g.toAlgHom x = 0 from hg] using this
      clear hg
      induction hx using Submodule.span_induction with
      | zero => simp
      | add x y _ _ u v =>
        rw [map_add,map_add,add_sub_add_comm]
        exact add_mem u v
      | smul r x _ u =>
        rw [map_smul,map_smul,← smul_sub]
        exact Submodule.smul_mem _ _ u
      | mem x hx =>
        obtain ⟨i,hi,a,_,t,ht,rfl⟩ := hx
        rw [h,pure]
        have k : a - s (f.toAlgHom a) ∈ K := by
          change f.toAlgHom _ = 0
          rw [map_sub,sec,sub_self]
        simpa [term,sub_mul] using E.mem hi k ht
  have lower : E.Lowers K := by
    intro i a ha t ht
    rw [eq]
    refine ⟨low i a trivial t ht,?_⟩
    change g.toAlgHom _ = 0
    rw [map_sub,g.chain,h,h,f.chain,show f.toAlgHom a = 0 from ha]
    simp [term]
  refine ⟨Function.RightInverse.surjective right,
    ⟨E.start,fun _ _ k => E.mono k,E.stable lower ?_,?_⟩,E.split K,lower,eq⟩
  · intro a ha
    change f.toAlgHom _ = 0
    rw [f.chain,show f.toAlgHom a = 0 from ha,map_zero]
  · intro x
    obtain ⟨n,hn⟩ := ((E.filtered low).2.2.2 x).mp trivial
    change x ∈ L ↔ ∃ m, x ∈ E.stage K m
    simp only [eq,Submodule.mem_inf]
    exact ⟨fun hx => ⟨n,hn,hx⟩,fun ⟨_,_,hx⟩ => hx⟩
end Twist.Ext

theorem twistBaseChange : Specs.JointTopology.twistBaseChange.{u,v,w,v',w'} := by
  intro V _ _ _ E B p q f hf
  obtain ⟨g,l,r⟩ := E.extend B p f B.gen B.rg (fun i x => by rw [q.rule,hf])
  have eq : g.toAlgHom.comp E.r = B.r := HFreeAlgebra.gen_ext V r
  have h : E.Over B f g := by
    intro a t
    unfold Twist.Ext.term
    rw [map_mul,l,show g.toAlgHom (E.r t) = B.r t from DFunLike.congr_fun eq t]
  exact ⟨E.lowers p,g,h,fun k => E.quasi B h k (E.lowers p) (B.lowers q),
    fun k => E.restriction B h k (E.lowers p)⟩

theorem twistSquare : Specs.JointTopology.twistSquare := by
  intro V _ _ _ E B C D p q r s a b f h ha hb hf hh sa sb qf qh comm A B' F hA hB hF
  obtain ⟨_,H,hH,qH,_⟩ := twistBaseChange B D q s h hh
  have surA := (E.restriction B hA sa (E.lowers p)).1
  have surB := (C.restriction D hB sb (C.lowers r)).1
  have isoF := (E.quasi C hF qf (E.lowers p) (C.lowers r)).2
  have square : ∀ x, B'.toAlgHom (F.toAlgHom x) = H.toAlgHom (A.toAlgHom x) := by
    apply E.induction
    · simp
    · intro x y hx hy
      rw [map_add,map_add,hx,hy,map_add,map_add]
    intro i x _ j t _
    rw [hF,hB,hA,hH,comm]
  apply pairIso
  intro x hx y hy dx dy
  change A.toAlgHom x = 0 at hx
  change B'.toAlgHom y = 0 at hy
  obtain ⟨u,_,du,v,_,dv⟩ := exact_of_quasi F isoF x trivial y trivial dx dy
  change y = F.toAlgHom u + C.T.d v at dv
  rw [du,A.chain] at hx
  rw [dv,map_add,square,B'.chain] at hy
  obtain ⟨c,_,dc,t,_,dt⟩ := exact_of_quasi H (qH qh).2 (A.toAlgHom u) trivial
    (-B'.toAlgHom v) trivial hx (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hy)
  change -B'.toAlgHom v = H.toAlgHom c + D.T.d t at dt
  obtain ⟨i,rfl⟩ := surA c
  obtain ⟨j,rfl⟩ := surB t
  refine ⟨u - E.T.d i,?_,?_,v + F.toAlgHom i + C.T.d j,?_,?_⟩
  · change A.toAlgHom _ = 0
    rw [map_sub,A.chain,dc,sub_self]
  · rw [map_sub,E.T.square,sub_zero,du]
  · change B'.toAlgHom _ = 0
    rw [map_add,map_add,square,B'.chain,add_assoc,← dt,add_neg_cancel]
  · change y = F.toAlgHom _ + _
    rw [dv,map_sub,F.chain,map_add,map_add,C.T.square]
    abel

end JointTopology

namespace JointTopology
open Twist

theorem Twist.Filtered.inside_top {X : Type*} [AddCommGroup X] [Module ℚ X]
    {d : X →ₗ[ℚ] X} {U : Submodule ℚ X} {F : ℕ → Submodule ℚ X}
    (h : Filtered d U F) : Filtered h.diff ⊤ (inside U F) := by
  refine ⟨?_,fun _ _ le _ hx => h.2.1 le hx,
    fun n x hx => h.2.2.1 n x.val hx,fun x => ⟨fun _ => ?_,fun _ => trivial⟩⟩
  · apply eq_bot_iff.mpr
    intro x hx
    change x.val ∈ F 0 at hx
    rw [h.1,Submodule.mem_bot] at hx
    exact Subtype.ext hx
  · exact (h.2.2.2 x.val).mp x.property

theorem relativeComparison : Specs.JointTopology.relativeComparison := by
  intro X Y _ _ _ _ d e U W F G h k f dd ee m
  exact exhaustiveComparison _ _ f _ _ _ _ (fun x => Subtype.ext (dd x.val))
    (fun y => Subtype.ext (ee y.val)) h.inside_top k.inside_top m

end JointTopology
