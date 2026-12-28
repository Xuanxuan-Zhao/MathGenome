import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_15
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HBarRational
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HHirschDisk

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HEMInduct
noncomputable section
universe u
namespace JointTopology.Homotopy.C5_15
open P202.Cellular HUniversalPrimitive HUniversalPrimitive.Spec HUniversal.Spec PL PL.Integration
open HHirschDisk HHirschDisk.Bridge HEMInduct.Spec Twist
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000

variable {m : ℕ} {A : CDGA.{u}}
abbrev L (m : ℕ) := Lambda (V Unit m)
abbrev l (m : ℕ) := letterAt m ()

def poly (m : ℕ) : ℕ → L m → Prop
| 0, x => x = 0
| n+1, x => ∃ (q : ℚ) (y : L m), poly m n y ∧ x = q • (1 : L m) + l m * y

lemma longer {x : L m} {n : ℕ} (h : poly m n x) : poly m (n+1) x := by
  induction n generalizing x with
  | zero => exact ⟨0,0,rfl,by simp [show x = 0 from h]⟩
  | succ n ih =>
    obtain ⟨q,y,hy,rfl⟩ := h
    exact ⟨q,y,ih hy,rfl⟩

lemma plus {x y : L m} {n : ℕ} (h : poly m n x) (k : poly m n y) : poly m n (x+y) := by
  induction n generalizing x y with
  | zero => exact show x+y = 0 by rw [show x = 0 from h,show y = 0 from k,zero_add]
  | succ n ih =>
    obtain ⟨q,a,ha,rfl⟩ := h
    obtain ⟨r,b,hb,rfl⟩ := k
    exact ⟨q+r,a+b,ih ha hb,by rw [add_smul,mul_add,add_add_add_comm]⟩

lemma scale (q : ℚ) {x : L m} {n : ℕ} (h : poly m n x) : poly m n (q • x) := by
  induction n generalizing x with
  | zero => exact show q • x = 0 by rw [show x = 0 from h,smul_zero]
  | succ n ih =>
    obtain ⟨r,a,ha,rfl⟩ := h
    exact ⟨q*r,q • a,ih ha,by rw [smul_add,smul_smul,mul_smul_comm]⟩

lemma expand (x : L m) : ∃ n, poly m n x := by
  have add (a b : L m) (ha : ∃ n, poly m n a) (hb : ∃ n, poly m n b) :
      ∃ n, poly m n (a+b) := by
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    have up {z : L m} {r s : ℕ} (h : poly m r z) (e : r ≤ s) : poly m s z := by
      induction e with
      | refl => exact h
      | step _ ih => exact longer ih
    exact ⟨max i j,plus (up hi (le_max_left ..)) (up hj (le_max_right ..))⟩
  let := (HFreeAlgebra.grading (V Unit m)).1.some
  induction x using DirectSum.Decomposition.inductionOn (lambdaGrade (V Unit m)) with
  | zero => exact ⟨0,rfl⟩
  | add a b h k => exact add a b h k
  | @homogeneous i x =>
    have hx := x.property
    generalize (x : L m) = y at *
    clear x
    induction hx using Submodule.span_induction with
    | zero => exact ⟨0,rfl⟩
    | add a b _ _ h k => exact add a b h k
    | smul q _ _ h => exact ⟨_,scale q h.choose_spec⟩
    | mem y hy =>
      change Monomial _ _ _ at hy
      induction hy with
      | unit => exact ⟨1,1,0,rfl,by simp⟩
      | @cons n w j z _ ih =>
        obtain ⟨k,hk⟩ := ih
        induction z using Finsupp.induction_linear with
        | zero => rw [map_zero,zero_mul]; exact ⟨0,rfl⟩
        | add _ _ h k => rw [map_add,add_mul]; exact add _ _ h k
        | single i q =>
          obtain ⟨⟨⟩,rfl⟩ := i
          rw [show Finsupp.single (⟨(),rfl⟩ : {_i : Unit // j = j}) q =
            q • Finsupp.single ⟨(),rfl⟩ (1 : ℚ) by simp,map_smul,smul_mul_assoc]
          exact ⟨k+1,0,q • w,scale q hk,by rw [zero_smul,zero_add,mul_smul_comm]; rfl⟩

lemma scalarZero {E : Type*} [AddCommGroup E] [Module ℚ E] {q : ℚ} {v : E}
    (hv : v ≠ 0) (e : q • v = 0) : q = 0 := by
  by_contra h
  exact hv (by rw [← inv_smul_smul₀ h v,e,smul_zero])

lemma oddSq (h : Odd m) : l m * l m = 0 := by
  have e : l m * l m = ((-1 : ℚ)^(m*m)) • (l m * l m) := HFreeAlgebra.swap _ _ _ _ _
  by_contra hn
  apply (show (1 : ℚ) - (-1)^(m*m) ≠ 0 by rw [(h.mul h).neg_one_pow]; norm_num)
  apply scalarZero hn
  rw [sub_smul,one_smul,← e,sub_self]

lemma injCalc (f : L m →ₐ[ℚ] A.Cohomology) (hc : Calculation A m (f (l m))) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  obtain ⟨n,hn⟩ := expand x
  induction n generalizing x with
  | zero => exact hn
  | succ n ih =>
    obtain ⟨q,y,hy,rfl⟩ := hn
    rw [map_add,map_smul,map_one,map_mul] at hx
    have eq := hc.1 q (-f y) (by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hx)
    subst q
    rw [zero_smul,zero_add] at hx ⊢
    rcases Nat.even_or_odd m with he | ho
    · rw [ih y ((hc.2.1 he).2 (hx.trans (mul_zero _).symm)) hy,mul_zero]
    obtain ⟨r,z,_,rfl⟩ := longer hy
    have h (w : L m) : l m * (r • (1 : L m) + l m * w) = r • l m := by
      rw [mul_add,← mul_assoc,oddSq ho,zero_mul,add_zero,mul_smul_comm,mul_one]
    rw [h]
    rw [← map_mul,h,map_smul] at hx
    rw [scalarZero (hc.2.2 ho).2.1 hx,zero_smul]

lemma projMul (a : A.cycles) (ha : a.val ∈ A.grade m) (i : ℕ) (y : A.cycles) :
    part A i (a*y) = if m ≤ i then a * part A (i-m) y else 0 := by
  apply Subtype.ext
  split
  · next h =>
    change GradedAlgebra.proj A.grade i (a.val*y.val) =
      a.val * GradedAlgebra.proj A.grade (i-m) y.val
    generalize y.val = z
    induction z using DirectSum.Decomposition.inductionOn A.grade with
    | zero => simp
    | add _ _ h k => rw [mul_add,map_add,h,k,map_add,mul_add]
    | @homogeneous j x =>
      by_cases e : m+j = i
      · subst i
        rw [Nat.add_sub_cancel_left]
        simp only [GradedAlgebra.proj_apply,DirectSum.decompose_of_mem_same _
          (SetLike.mul_mem_graded ha x.property),DirectSum.decompose_of_mem_same _ x.property]
      · simp only [GradedAlgebra.proj_apply,DirectSum.decompose_of_mem_ne _
          (SetLike.mul_mem_graded ha x.property) e,
          DirectSum.decompose_of_mem_ne _ x.property (show j ≠ i-m by omega),mul_zero]
  · next h =>
    change GradedAlgebra.proj A.grade i (a.val*y.val) = 0
    generalize y.val = z
    induction z using DirectSum.Decomposition.inductionOn A.grade with
    | zero => simp
    | add _ _ h k => rw [mul_add,map_add,h,k,zero_add]
    | @homogeneous j x =>
      exact DirectSum.decompose_of_mem_ne _ (SetLike.mul_mem_graded ha x.property)
        (show m+j ≠ i by omega)

lemma surjCalc (hm : 0 < m) (a : A.cycles) (ha : a.val ∈ A.grade m)
    (f : L m →ₐ[ℚ] A.Cohomology) (hf : f (l m) = classes A a)
    (hc : Calculation A m (classes A a)) : Function.Surjective f := by
  intro x
  rcases Nat.even_or_odd m with he | ho
  · have aux (i : ℕ) (y : A.cycles) : ∃ t, f t = classes A (part A i y) := by
      induction i using Nat.strong_induction_on generalizing y with
      | h i ih =>
        obtain ⟨q,z,hz⟩ := (hc.2.1 he).1 (classes A y)
        obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
        have e : classes A (y - (q • 1 + a*w)) = 0 := by
          rw [map_sub,map_add,map_smul,map_one,map_mul,sub_eq_zero]; exact hz
        have p := part_exact A i _ e
        rw [map_sub,map_add,map_smul,projMul a ha,map_sub,sub_eq_zero] at p
        rw [p,map_add,map_smul]
        have c : ∃ t, f t = classes A (part A i 1) := by
          by_cases h : 0 = i
          · subst i
            rw [show part A 0 1 = 1 from Subtype.ext
              (DirectSum.decompose_of_mem_same _ (SetLike.one_mem_graded A.grade)),map_one]
            exact ⟨1,map_one f⟩
          · rw [show part A i 1 = 0 from Subtype.ext
              (DirectSum.decompose_of_mem_ne _ (SetLike.one_mem_graded A.grade) h),map_zero]
            exact ⟨0,map_zero f⟩
        obtain ⟨t,ht⟩ := c
        split
        · obtain ⟨u,hu⟩ := ih (i-m) (by omega) w
          exact ⟨q • t + l m*u,by rw [map_add,map_smul,ht,map_mul,hf,hu,map_mul]⟩
        · exact ⟨q • t,by rw [map_zero,add_zero,map_smul,ht]⟩
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    let Q (b : A) := ∃ hb : A.d b = 0, ∃ t, f t = classes A ⟨b,hb⟩
    suffices Q z.val by exact this.choose_spec
    refine cycle_induction A Q ⟨map_zero _,0,?_⟩ ?_ ?_ z.val z.property
    · exact (map_zero _).trans (map_zero (classes A)).symm
    · rintro b c ⟨hb,u,hu⟩ ⟨hc,v,hv⟩
      refine ⟨by rw [map_add,hb,hc,zero_add],u+v,?_⟩
      rw [map_add,hu,hv,← map_add]
      rfl
    · intro i b hb
      let y : A.cycles := ⟨b.val,hb⟩
      have e : part A i y = y := Subtype.ext (DirectSum.decompose_of_mem_same _ b.property)
      have hy := aux i y
      rw [e] at hy
      exact ⟨hb,hy⟩
  · obtain ⟨q,t,rfl⟩ := (hc.2.2 ho).2.2 x
    exact ⟨q • 1 + t • l m,by rw [map_add,map_smul,map_smul,map_one,hf]⟩

lemma freeOfCalc (hm : 0 < m) (a : A.cycles) (ha : a.val ∈ A.grade m)
    (hc : Calculation A m (classes A a)) (j : L m →ₐ[ℚ] A) (hj : j (l m) = a.val) :
    IsoH 0 A.d j.toLinearMap ⊤ ⊥ ⊤ ⊥ := by
  have closed (x : L m) : A.d (j x) = 0 := by
    obtain ⟨n,hn⟩ := expand x
    induction n generalizing x with
    | zero => rw [show x = 0 from hn,map_zero,map_zero]
    | succ n ih =>
      obtain ⟨q,y,hy,rfl⟩ := hn
      rw [map_add,map_smul,map_one,map_mul,hj,map_add,map_smul,A.d_one,A.leibniz,
        show A.d a.val = 0 from a.property,ih y hy,zero_mul,mul_zero,smul_zero,zero_add,zero_add]
  let f := (classes A).comp (j.codRestrict A.cycles closed)
  have hf : f (l m) = classes A a := congrArg (classes A)
    (show j.codRestrict A.cycles closed (l m) = a from Subtype.ext hj)
  have hi := injCalc (A := A) f (by rw [hf]; exact hc)
  have hs := surjCalc hm a ha f hf hc
  simp only [IsoH,Submodule.mem_top,true_implies,true_and,Submodule.mem_bot,sub_eq_zero,
    AlgHom.toLinearMap_apply,LinearMap.zero_apply]
  constructor
  · intro x y e
    refine ⟨0,hi ?_⟩
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨y,e.symm⟩
  · intro y hy
    obtain ⟨x,hx⟩ := hs (classes A ⟨y,hy⟩)
    obtain ⟨b,hb⟩ := (Ideal.Quotient.eq.mp hx.symm : ∃ b, A.d b = y - j x)
    exact ⟨x,b,hb.symm⟩

lemma lineSpan {E : Type*} [AddCommGroup E] [Module ℚ E]
    {F : Type*} [AddCommGroup F] [Module ℚ F] (g : E →ₗ[ℚ] F)
    (w : E) (hw : Function.Surjective (fun t : ℚ => t • w))
    (v : F) (hv : v ≠ 0) (e : ∃ x, g x = v) (y : E) : ∃ t : ℚ, g y = t • v := by
  obtain ⟨x,rfl⟩ := e
  obtain ⟨q,rfl⟩ := hw x
  obtain ⟨r,rfl⟩ := hw y
  have hq : q ≠ 0 := by intro h; simp [h] at hv
  exact ⟨r/q,by rw [map_smul,map_smul,smul_smul,div_mul_cancel₀ _ hq]⟩

variable {W : Type u} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  (b : Module.Basis Unit ℚ (W →ₗ[ℚ] ℚ))
  {X : Type u} [TopologicalSpace X] [CWStructure X] [PathConnectedSpace X]
  {S : SimplexSystem} (P : PolynomialForms.{u} S) (J : Integral S)
  (h : Hure.{u})

omit [PathConnectedSpace X] in
include b in
lemma singLine (M : HUniversal.Spec.Model W 0 X) :
    (∃ w : P202Specs.CupProduct.H ℚ (TopCat.of X) 0, Function.Surjective (fun t : ℚ => t • w)) ∧
    (∃ w : P202Specs.CupProduct.H ℚ (TopCat.of X) 1, Function.Surjective (fun t : ℚ => t • w)) ∧
    ∀ n : ℕ, Subsingleton (P202Specs.CupProduct.H ℚ (TopCat.of X) (n+2)) := by
  let e : W ≃ₗ[ℚ] ℚ := LinearEquiv.ofFinrankEq W ℚ (by
    rw [← Module.finrank_linearMap_self ℚ ℚ W,Module.finrank_eq_card_basis b]
    simp)
  let N : HUniversal.Spec.Model ℚ 0 X :=
    ⟨M.point,M.vertex,M.connected,M.label.trans (AddEquiv.toMultiplicative e.toAddEquiv),M.vanishes⟩
  obtain ⟨r,v,h0,h1,h2,_⟩ := Bar.Rational.exterior X N
  exact ⟨⟨_,h0.2⟩,⟨v,h1.2⟩,h2⟩

lemma dualOne (hJ : Laws S J) (hn : HUniversal.Spec.normalized h) (M : HUniversal.Spec.Model W 0 X) :
    ∃ a, dual P J b h M a := by
  obtain ⟨g,hg,hu,_⟩ := HUniversal.universal.{u,u}
  obtain ⟨c,hc,_⟩ := (hu W 0 X M).2
  have e (t : HPi.Spec.positivePi 0 X M.point) : h 0 X M.point t = g 0 X M.point t := by
    obtain ⟨v,hv⟩ := Quotient.exists_rep t.unop
    have he : P202Specs.Topology.cubeClass v = t := congrArg MulOpposite.op hv
    rw [← he]
    obtain ⟨_,h₁⟩ := hn.2.1 X M.point v
    obtain ⟨_,h₂⟩ := hg.2.1 X M.point v
    exact h₁.trans h₂.symm
  apply dual_exists P J b h hJ M c
  intro _ t
  rw [e]
  exact hc t

lemma nonzeroClass (hJ : Laws S J) (hn : HUniversal.Spec.normalized h)
    (M : HUniversal.Spec.Model W 0 X) (a : Unit → Form P X 1) (ha : dual P J b h M a) :
    classes (Alg P X) ⟨(a ()).val,(ha ()).1⟩ ≠ 0 := by
  intro he
  obtain ⟨y,hy⟩ := (Ideal.Quotient.eq_zero_iff_mem.mp he :
    ∃ y, (Alg P X).d y = (a ()).val)
  let z : Form P X 0 := DirectSum.decompose (Alg P X).grade y 0
  have hz : (Alg P X).d z.val = (a ()).val := by
    change (Alg P X).d (GradedAlgebra.proj (Alg P X).grade 0 y) = _
    rw [graded_d,hy]
    exact DirectSum.decompose_of_mem_same _ (a ()).property
  apply b.ne_zero ()
  apply LinearMap.ext
  intro w
  let t := M.label.symm (Multiplicative.ofAdd w)
  obtain ⟨c,hc⟩ := hure_cycle h hn M.point t
  have eq := (ha ()).2 t c hc
  obtain ⟨hb,_⟩ := hc
  rw [stokes_chain P J hJ z _ hz,hb,map_zero] at eq
  simpa [t] using eq.symm

lemma baseCalc (hJ : Laws S J) (hn : HUniversal.Spec.normalized h)
    (M : HUniversal.Spec.Model W 0 X) (a : Unit → Form P X 1) (ha : dual P J b h M a) :
    Calculation (Alg P X) 1 (classes (Alg P X) ⟨(a ()).val,(ha ()).1⟩) := by
  let R := Alg P X
  let v : R.Cohomology := classes R ⟨(a ()).val,(ha ()).1⟩
  have hv : v ≠ 0 := nonzeroClass b P J h hJ hn M a ha
  have h1 : (1 : R.Cohomology) ≠ 0 := fun e => hv (by rw [← one_mul v,e,zero_mul])
  obtain ⟨G,_,_,hc,hnat,_,_,_,_,hd⟩ := (DeRham.comparisonTheorem P).2 J hJ
  let d : IntegrationData P := ⟨G,hc,hnat,fun T => (hd T (Layers.absSub T)).1,
    fun T => (hd T (Layers.absSub T)).2⟩
  obtain ⟨⟨u,hu⟩,⟨w,hw⟩,hvan⟩ := singLine b M
  have rep (i : ℕ) (z : R.cycles) (hz : z.val ∈ R.grade i) :
      ∃ t, toPL d X i t = classes R z := by
    obtain ⟨x,hx⟩ := realize d (X := X) (n := i) ⟨z.val,hz⟩ (Subtype.ext z.property)
    exact ⟨x,eval_rep d hx⟩
  have van (n : ℕ) (z : R.cycles) (hz : z.val ∈ R.grade (n+2)) : classes R z = 0 := by
    obtain ⟨x,hx⟩ := rep _ z hz
    rw [← hx,(hvan n).elim x 0,map_zero]
  have sq : v*v = 0 := by
    let z : R.cycles := ⟨(a ()).val,(ha ()).1⟩
    change classes R z * classes R z = 0
    rw [← map_mul]
    have hm := SetLike.mul_mem_graded (a ()).property (a ()).property
    exact van 0 (z*z) hm
  refine ⟨?_,fun he => absurd he (by decide),fun _ => ⟨sq,hv,?_⟩⟩
  · intro q x e
    apply scalarZero hv
    have ex := congrArg (fun y => v*y) e
    change v * (q • 1) = v * (v*x) at ex
    rwa [mul_smul_comm,mul_one,← mul_assoc,sq,zero_mul] at ex
  intro x
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  let Q (y : R) := ∃ hy : R.d y = 0, ∃ q t : ℚ,
    classes R ⟨y,hy⟩ = q • (1 : R.Cohomology) + t • v
  suffices Q z.val by exact this.choose_spec
  refine cycle_induction R Q ⟨map_zero _,0,0,?_⟩ ?_ ?_ z.val z.property
  · change classes R 0 = _
    simp
  · rintro y z ⟨hy,q,t,ey⟩ ⟨hz,r,s,ez⟩
    refine ⟨by rw [map_add,hy,hz,zero_add],q+r,t+s,?_⟩
    change classes R (⟨y,hy⟩ + ⟨z,hz⟩) = _
    rw [map_add,ey,ez,add_smul,add_smul,add_add_add_comm]
  · intro i y hy
    let z : R.cycles := ⟨y.val,hy⟩
    refine ⟨hy,?_⟩
    obtain ⟨x,hx⟩ := rep i z y.property
    rcases i with _ | _ | n
    ·
      obtain ⟨q,hq⟩ := lineSpan (toPL d X 0) u hu 1 h1
        (by rw [← map_one (classes R)]; exact rep 0 1 (SetLike.one_mem_graded R.grade)) x
      exact ⟨q,0,by rw [zero_smul,add_zero]; exact hx.symm.trans hq⟩
    ·
      obtain ⟨t,ht⟩ := lineSpan (toPL d X 1) w hw v hv
        (rep 1 ⟨(a ()).val,(ha ()).1⟩ (a ()).property) x
      exact ⟨0,t,by rw [zero_smul,zero_add (t • v)]; exact hx.symm.trans ht⟩
    · exact ⟨0,0,by rw [zero_smul,zero_smul,zero_add]; exact van n z y.property⟩

lemma letters (R : CDGA.{u}) (a : Unit → ↥(R.grade m)) :
    ∃ j : L m →ₐ[ℚ] R, ∀ i, j (letterAt m i) = (a i).val := by
  let v := byLetters (R := R) m (fun i => (a i).val)
  have vg (i x) : v i x ∈ R.grade i :=
    letter_grade (R := R) (m := m) (fun i => (a i).val) 0 (fun i => (a i).property) i x
  obtain ⟨g,hg,_⟩ := HFreeAlgebra.universal (V Unit m) R v
    (fun i j x y => R.comm (vg i x) (vg j y))
  exact ⟨g,fun i => by simp [letterAt,hg,v,byLetters]⟩

theorem rationalEM_conditional : inductionStep.{u} → Spec.rationalEM.{u} := by
  intro step S P J hJ
  obtain ⟨h,hn,hs⟩ := step P J hJ
  refine ⟨h,hn,?_⟩
  intro W _ _ _ b r
  induction r with
  | zero =>
    constructor
    · intro X _ _ _ M a ha j hj
      exact freeOfCalc (A := Alg P X) (m := 1) (by decide)
        ⟨(a ()).val,(ha ()).1⟩ (a ()).property (baseCalc b P J h hJ hn M a ha) j (hj ())
    · intro X _ _ M
      let := HUniversal.paths M
      obtain ⟨a,ha⟩ := dualOne b P J h hJ hn M
      exact ⟨inferInstance,a,ha,letters (Alg P X) a⟩
  | succ r ih =>
    constructor
    · intro X _ _ _ M a ha j hj
      obtain ⟨_,_,calcH⟩ := hs W b r X M
      exact freeOfCalc (A := Alg P X) (m := r+2) (by omega)
        ⟨(a ()).val,(ha ()).1⟩ (a ()).property (calcH ih.1 a ha) j (hj ())
    · intro X _ _ M
      obtain ⟨pcX,⟨a,ha⟩,_⟩ := hs W b r X M
      exact ⟨pcX,a,ha,letters (Alg P X) a⟩

end JointTopology.Homotopy.C5_15

universe v8_closure_43715ca87868dd4f_u0
theorem _root_.«JointTopology».«Homotopy».«C5_15».«rationalEM» : _root_.«JointTopology».«Homotopy».«C5_15».«Spec».«rationalEM».{v8_closure_43715ca87868dd4f_u0} :=
  @_root_.«JointTopology».«Homotopy».«C5_15».«rationalEM_conditional».{v8_closure_43715ca87868dd4f_u0} (@_root_.«JointTopology».«Homotopy».«HEMInduct».«inductionStep».{v8_closure_43715ca87868dd4f_u0})
