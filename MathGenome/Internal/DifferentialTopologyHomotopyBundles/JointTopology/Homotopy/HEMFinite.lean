import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HEMFinite
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_14
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HEMInduct
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_15
noncomputable section
universe u
namespace JointTopology.Homotopy.HEMFinite
open P202.Cellular P202Specs.Topology HPi.Spec HUniversal.Spec HUniversalPrimitive
open HUniversalPrimitive.Spec PL PL.Integration HHirschDisk Twist Function
open CategoryTheory HomologicalComplex P202Specs.UniversalCoefficientsCohomology
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {S : SimplexSystem} {P : PolynomialForms.{u} S} {J : Integral S}
  {X Y Z W U : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [AddCommGroup W] [Module ℚ W] [AddCommGroup U] [Module ℚ U]
  {r m : ℕ} {h : Hure.{u}} {ι κ : Type}

open private distrib from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_6

section
variable [CWStructure X] [PathConnectedSpace X] [CWStructure Y] [PathConnectedSpace Y]

omit [Module ℚ W] in
lemma firstGroup (hn : normalized h) (M : Model W r X) : HUniversal.first h M := by
  obtain ⟨k,hk,first⟩ := HUniversal.comparison.{u,u}
  obtain ⟨hv,bij,add⟩ := first W r X M
  refine ⟨hv,C3_6.scaleBij hn hk r M.point bij,?_⟩
  obtain ⟨m,hm⟩ := C3_6.scale hn hk r M.point
  intro a b
  rw [hm,hm,hm,add]
  exact distrib m (k r X M.point a) (k r X M.point b)

/- Realize a coefficient map by changing coefficients in the universal class. -/
omit [PathConnectedSpace X] [PathConnectedSpace Y] in
lemma realizeMap (M : Model W r X) (N : Model U r Y) (l : W →ₗ[ℚ] U) :
    ∃ f : PointedMap X Y M.point N.point, ∀ t,
      (N.label (induced r f t)).toAdd = l (M.label t).toAdd := by
  obtain ⟨k,hk,H⟩ := C3_6.representability.{u}
  obtain ⟨_,⟨a,ha,_⟩,_⟩ := H W r X M
  obtain ⟨_,⟨b,hb,_,rb⟩,_⟩ := H U r Y N
  obtain ⟨f,hf⟩ := (rb.1 X M.point M.vertex).1.1
    (homologyMap (coefficientMap ℤ W U (red M.point) (l.restrictScalars ℤ)) ((r+1 : ℕ) : ℤ) a)
  refine ⟨f,fun t => ?_⟩
  have he := P202.UniversalCoefficientsCohomology.evaluation_natural ℤ U U
    (chain f) LinearMap.id ((r+1 : ℕ) : ℤ) b (k r X M.point t)
  rw [P202.UniversalCoefficientsCohomology.dualMap_id,LinearMap.id_apply,
    ← hk.1 r X Y M.point N.point f t,hb] at he
  change evaluation ℤ U _ _ (C3_6.Spec.pull f b) _ = _ at he
  dsimp only at hf
  rw [hf,HUniversal.coeffEval,ha] at he
  exact he.symm
end

lemma pushRep [PathConnectedSpace X] [PathConnectedSpace Y] (hn : normalized h)
    {x : X} {y : Y} (f : PointedMap X Y x y) (t : positivePi r X x)
    (c : Cn X (r+1)) (hc : representsCycle x c (h r X x t)) :
    representsCycle y (push f.map _ c) (h r Y y (induced r f t)) := by
  obtain ⟨hc,he⟩ := hc
  have hd : P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of Y) r (push f.map _ c) = 0 := by
    rw [push_boundary,hc,map_zero]
  let a : cyclesAt X r := ⟨c,hc⟩
  let b : cyclesAt Y r := ⟨push f.map _ c,hd⟩
  obtain ⟨w,hw,ew⟩ := cycle_bridge x a
  obtain ⟨v,hv,ev⟩ := cycle_bridge y b
  change redClass x r a = _ at he
  refine ⟨hd,?_⟩
  change redClass y r b = _
  rw [hn.1,← he,← ew,← ev,← HUniversal.projectNat]
  apply congrArg (project r y)
  symm
  apply map_cycle
  erw [hw,hv]
  exact raw_push f.map c

/- A closed form with zero periods is exact. Factor its integral through the
chain boundary and extend the resulting functional by divisibility of ℚ. -/
lemma exactPeriods (hJ : Laws S J) (a : Form P X (r+1))
    (ha : (Alg P X).d a.val = 0)
    (zero : ∀ c : cyclesAt X r, integrate P J a c.val = 0) :
    ∃ b, (Alg P X).d b = a.val := by
  let d := P202Specs.SingularChains.boundary ℤ ℤ (TopCat.of X) r
  have hk : LinearMap.ker d.rangeRestrict ≤ LinearMap.ker (integrate P J a) := by
    intro x hx
    exact zero ⟨x,congrArg Subtype.val (LinearMap.mem_ker.mp hx)⟩
  let l := d.rangeRestrict.liftOfSurjective (LinearMap.range_eq_top.mp d.range_rangeRestrict) ⟨integrate P J a,hk⟩
  obtain ⟨k,hk'⟩ := (Module.Baer.of_divisible ℚ).extension_property
    (LinearMap.range d).subtype (Submodule.subtype_injective _) l
  obtain ⟨b,hb⟩ := exact_cochain P J hJ a ha k fun c => by
    exact (LinearMap.equivOfSurjective_apply (LinearMap.range_eq_top.mp d.range_rangeRestrict) hk (m := c)).symm.trans
      (LinearMap.congr_fun hk' (d.rangeRestrict c)).symm
  exact ⟨b.val,hb⟩

open P202.Topology

def projectPi (n : ℕ) (x : X) (y : Y) (a : positivePi n (X × Y) (x,y)) :=
  (induced n (⟨ContinuousMap.fst,rfl⟩ : PointedMap (X × Y) X (x,y) x) a,
   induced n (⟨ContinuousMap.snd,rfl⟩ : PointedMap (X × Y) Y (x,y) y) a)

lemma prodPi (n : ℕ) (x : X) (y : Y) : Bijective (projectPi n x y) := by
  constructor
  · intro a b he
    obtain ⟨a,rfl⟩ := cubeClass_surjective a
    obtain ⟨b,rfl⟩ := cubeClass_surjective b
    let l : PointedMap (X × Y) X (x,y) x := ⟨ContinuousMap.fst,rfl⟩
    let s : PointedMap (X × Y) Y (x,y) y := ⟨ContinuousMap.snd,rfl⟩
    obtain ⟨f⟩ := (higherClassEquality _ X x (cubeMap l a) (cubeMap l b)).mp
      (congrArg Prod.fst he)
    obtain ⟨g⟩ := (higherClassEquality _ Y y (cubeMap s a) (cubeMap s b)).mp
      (congrArg Prod.snd he)
    exact (higherClassEquality _ _ _ a b).mpr
      ⟨⟨f.toHomotopy.prodMk g.toHomotopy,fun t z hz =>
        Prod.ext (f.eq_fst t hz) (g.eq_fst t hz)⟩⟩
  · rintro ⟨a,b⟩
    obtain ⟨a,rfl⟩ := cubeClass_surjective a
    obtain ⟨b,rfl⟩ := cubeClass_surjective b
    let c : CubeMap (n+1) (x,y) := ⟨a.val.prodMk b.val,fun z hz =>
      Prod.ext (GenLoop.boundary a z hz) (GenLoop.boundary b z hz)⟩
    exact ⟨cubeClass c,rfl⟩

def coordEquiv [Fintype ι] [FiniteDimensional ℚ W]
    (b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ)) : W ≃ₗ[ℚ] (ι → ℚ) := by
  classical
  exact (Module.evalEquiv ℚ W).trans b.dualBasis.equivFun

lemma coordApply [Fintype ι] [FiniteDimensional ℚ W]
    (b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ)) (w : W) (i : ι) :
    coordEquiv b w i = b i w := by
  classical
  exact b.dualBasis_equivFun (Module.evalEquiv ℚ W w) i

abbrev VectorQ (κ : Type) := κ → ULift.{u} ℚ

def std [Fintype κ] : Module.Basis κ ℚ (VectorQ.{u} κ →ₗ[ℚ] ℚ) := by
  classical
  exact (Module.Basis.ofEquivFun (LinearEquiv.piCongrRight
    (fun _ : κ => (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ)))).dualBasis

lemma splitCoord [Fintype ι] [Fintype κ] [FiniteDimensional ℚ W]
    (b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ)) (e : Option κ ≃ ι) :
    ∃ (l : W →ₗ[ℚ] VectorQ.{u} Unit) (s : W →ₗ[ℚ] VectorQ.{u} κ),
    Bijective (fun w => (l w,s w)) ∧
    (∀ w, std () (l w) = b (e none) w) ∧ ∀ i w, std i (s w) = b (e (some i)) w := by
  let l := (coordEquiv (std.{u} (κ := Unit))).symm.toLinearMap.comp
    (LinearMap.pi (fun _ : Unit => b (e none)))
  let s := (coordEquiv (std.{u} (κ := κ))).symm.toLinearMap.comp
    (LinearMap.pi (fun i => b (e (some i))))
  have hl (w : W) : coordEquiv std (l w) = fun _ => b (e none) w :=
    LinearEquiv.apply_symm_apply _ _
  have hs (w : W) : coordEquiv std (s w) = fun i => b (e (some i)) w :=
    LinearEquiv.apply_symm_apply _ _
  refine ⟨l,s,⟨?_,?_⟩,fun w => (coordApply _ _ _).symm.trans (congrFun (hl w) ()),
    fun i w => (coordApply _ _ _).symm.trans (congrFun (hs w) i)⟩
  · intro w z hw
    apply (coordEquiv b).injective
    funext i
    rw [coordApply,coordApply]
    obtain ⟨_|i,rfl⟩ := e.surjective i
    · exact congrFun ((hl w).symm.trans ((congrArg (coordEquiv std)
        (congrArg Prod.fst hw)).trans (hl z))) ()
    · exact congrFun ((hs w).symm.trans ((congrArg (coordEquiv std)
        (congrArg Prod.snd hw)).trans (hs z))) i
  · rintro ⟨x,y⟩
    let v (i : Option κ) := i.elim (coordEquiv std x ()) (coordEquiv std y)
    obtain ⟨w,hw⟩ := (coordEquiv b).surjective (v ∘ e.symm)
    have hv (i) : b (e i) w = v i := by rw [← coordApply,hw,comp_apply,e.symm_apply_apply]
    refine ⟨w,Prod.ext ((coordEquiv std).injective ?_) ((coordEquiv std).injective ?_)⟩
    · exact (hl w).trans (funext fun _ => hv none)
    · exact (hs w).trans (funext fun i => hv (some i))

open HFreeAlgebra hiding Extension

abbrev L (ι : Type) (m : ℕ) := Lambda (V ι m)

abbrev free (ι : Type) (m : ℕ) : CDGA.{0} where
  Carrier := L ι m
  grade := lambdaGrade (V ι m)
  grading := graded (V ι m)
  comm := gradedComm (V ι m)
  d := 0
  degree := by simp
  square := by simp
  leibniz := by simp

lemma letterGrade (i : ι) : letterAt m i ∈ lambdaGrade (V ι m) m :=
  gen_mem _ _ _

section
variable {R : Type*} [Ring R] [Algebra ℚ R]

lemma letters {f g : L ι m →ₐ[ℚ] R}
    (h : ∀ i, f (letterAt m i) = g (letterAt m i)) : f = g := by
  apply gen_ext
  intro j x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ l r => simp only [map_add,l,r]
  | single i q =>
    obtain ⟨i,rfl⟩ := i
    rw [show Finsupp.single (⟨i,rfl⟩ : {_i : ι // j = j}) q =
        q • Finsupp.single ⟨i,rfl⟩ (1 : ℚ) by simp, map_smul,map_smul,map_smul]
    exact congrArg (fun z : R => q • z) (h i)

lemma make (G : ℕ → Submodule ℚ R)
    (comm : ∀ {i j a b}, a ∈ G i → b ∈ G j → a*b = ((-1:ℚ)^(i*j)) • (b*a))
    (a : ι → R) (ha : ∀ i, a i ∈ G m) :
    ∃ f : L ι m →ₐ[ℚ] R, ∀ i, f (letterAt m i) = a i := by
  let g := fun i => Finsupp.linearCombination ℚ (fun z : {_j : ι // i = m} => a z.val)
  have hg (i) (x : V ι m i) : g i x ∈ G i := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => rw [map_add]; exact add_mem h k
    | single z q =>
      obtain ⟨z,rfl⟩ := z
      simpa [g] using Submodule.smul_mem _ q (ha z)
  obtain ⟨f,hf⟩ := (universal (V ι m) R g
    (fun i j x y => comm (hg i x) (hg j y))).exists
  exact ⟨f,fun i => by simp [letterAt,hf,g]⟩
end

lemma onLetters {A : CDGA} (f : L ι m →ₐ[ℚ] A)
    (hg : ∀ i, f (letterAt m i) ∈ A.grade m) (hc : ∀ i, A.d (f (letterAt m i)) = 0) :
    (∀ n v, v ∈ lambdaGrade (V ι m) n → f v ∈ A.grade n) ∧
    ∀ v, A.d (f v) = 0 := by
  have gen (j : ℕ) (x : V ι m j) :
      f (JointTopology.Homotopy.generator (V ι m) j x) ∈ A.grade j ∧ A.d (f (JointTopology.Homotopy.generator (V ι m) j x)) = 0 := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k =>
      rw [map_add,map_add,map_add,h.2,k.2,add_zero]
      exact ⟨add_mem h.1 k.1,rfl⟩
    | single i q =>
      obtain ⟨i,rfl⟩ := i
      rw [show Finsupp.single (⟨i,rfl⟩ : {_i : ι // j = j}) q =
        q • Finsupp.single ⟨i,rfl⟩ (1 : ℚ) by simp,map_smul,map_smul,map_smul]
      exact ⟨Submodule.smul_mem _ q (hg i),(congrArg (fun z : A => q • z) (hc i)).trans (smul_zero _)⟩
  have both (n) (v) (hv : v ∈ lambdaGrade (V ι m) n) :
      f v ∈ A.grade n ∧ A.d (f v) = 0 := by
    induction hv using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k =>
      rw [map_add,map_add,h.2,k.2,add_zero]; exact ⟨add_mem h.1 k.1,rfl⟩
    | smul q _ _ h =>
      rw [map_smul,map_smul,h.2,smul_zero]; exact ⟨Submodule.smul_mem _ q h.1,rfl⟩
    | mem w hw =>
      change Monomial _ _ _ at hw
      induction hw with
      | unit => rw [map_one]; exact ⟨SetLike.one_mem_graded _,A.d_one⟩
      | cons i x _ h =>
        rw [map_mul,A.leibniz,(gen i x).2,h.2,zero_mul,mul_zero,zero_add]
        exact ⟨SetLike.mul_mem_graded (gen i x).1 h.1,rfl⟩
  refine ⟨fun n v hv => (both n v hv).1,fun v => ?_⟩
  let := (grading (V ι m)).1.some
  induction v using DirectSum.Decomposition.inductionOn (lambdaGrade (V ι m)) with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,h,k,add_zero]
  | @homogeneous i v => exact (both i _ v.property).2

open HFreeAlgebra.Signed GradedTensorProduct

/- Multiplication identifies the tensor product of the two free algebras
with the free algebra on all letters. The inverse uses the graded tensor product. -/
lemma splitFree (e : Option κ ≃ ι) (m : ℕ) :
    ∃ (l : L κ m →ₐ[ℚ] L ι m) (s : L Unit m →ₐ[ℚ] L ι m)
      (t : L κ m ⊗[ℚ] L Unit m ≃ₗ[ℚ] L ι m),
      (∀ i, l (letterAt m i) = letterAt m (e (some i))) ∧
      s (letterAt m ()) = letterAt m (e none) ∧
      ∀ a b, t (a ⊗ₜ[ℚ] b) = l a * s b := by
  let A := free κ m
  let B := free Unit m
  let C := free ι m
  obtain ⟨l,hl⟩ := make C.grade C.comm (fun i => letterAt m (e (some i))) (fun _ => letterGrade _)
  obtain ⟨s,hs⟩ := make C.grade C.comm (fun _ : Unit => letterAt m (e none)) (fun _ => letterGrade _)
  have gl := (onLetters (A := C) l (fun i => by rw [hl]; exact letterGrade _) (fun _ => rfl)).1
  have gs := (onLetters (A := C) s (fun i => by rw [hs]; exact letterGrade _) (fun _ => rfl)).1
  let F := GradedTensorProduct.lift A.grade B.grade l s (by
    intro i j a b
    rw [Units.smul_def,← Int.cast_smul_eq_zsmul ℚ]
    simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
      Int.cast_neg, Int.cast_one,Nat.mul_comm j i] using C.comm (gl i _ a.property) (gs j _ b.property))
  let d := includeLeft (R := ℚ) A.grade B.grade
  let f := includeRight (R := ℚ) A.grade B.grade
  let g (i : Option κ) := i.elim (f (letterAt m ())) (fun k => d (letterAt m k))
  have hg (i) : g i ∈ total A B m := by
    cases i with
    | none => exact Submodule.subset_span ⟨0,m,zero_add m,1,SetLike.one_mem_graded _,_,
        letterGrade (),rfl⟩
    | some k => exact Submodule.subset_span ⟨m,0,rfl,_,letterGrade k,1,SetLike.one_mem_graded _,rfl⟩
  obtain ⟨G,hG⟩ := make (total A B) (totalComm A B) (g ∘ e.symm) (fun i => hg _)
  have inv (i) : G (letterAt m (e i)) = g i := by rw [hG,Function.comp_apply,e.symm_apply_apply]
  have gl' : G.comp l = d := letters fun i => by rw [AlgHom.comp_apply,hl,inv]; rfl
  have gs' : G.comp s = f := letters fun i => by rw [AlgHom.comp_apply,hs,inv]; rfl
  have ld : F.comp d = l := AlgHom.ext fun a => by
    change l a * s 1 = l a
    rw [map_one,mul_one]
  have sf : F.comp f = s := AlgHom.ext fun b => by
    change l 1 * s b = s b
    rw [map_one,one_mul]
  have left : G.comp F = AlgHom.id ℚ _ := GradedTensorProduct.algHom_ext _ _
    (show G.comp (F.comp d) = d by rw [ld,gl'])
    (show G.comp (F.comp f) = f by rw [sf,gs'])
  have right : F.comp G = AlgHom.id ℚ _ := by
    apply letters
    intro i
    obtain ⟨_|k,rfl⟩ := e.surjective i <;> rw [AlgHom.comp_apply,inv]
    · exact (DFunLike.congr_fun sf (letterAt m ())).trans (hs ())
    · exact (DFunLike.congr_fun ld (letterAt m k)).trans (hl k)
  let E := LinearEquiv.ofBijective F.toLinearMap
    (show Bijective F from ⟨LeftInverse.injective (g := G) (DFunLike.congr_fun left),
      RightInverse.surjective (g := G) (DFunLike.congr_fun right)⟩)
  exact ⟨l,s,(castTensor A B).trans E,hl,hs (),fun _ _ => rfl⟩

open private moveBij from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws

lemma weakPair [CWStructure X] [CWStructure Y] [CWStructure Z]
    [PathConnectedSpace X] [PathConnectedSpace Y] [PathConnectedSpace Z]
    {D : Type u} [AddCommGroup D] [Module ℚ D]
    (M : Model W r X) (N : Model U r Y) (O : Model D r Z)
    (f : PointedMap X Y M.point N.point) (g : PointedMap X Z M.point O.point)
    (l : W →ₗ[ℚ] U) (s : W →ₗ[ℚ] D)
    (bij : Bijective (fun w => (l w,s w)))
    (hf : ∀ t, (N.label (induced r f t)).toAdd = l (M.label t).toAdd)
    (hg : ∀ t, (O.label (induced r g t)).toAdd = s (M.label t).toAdd) :
    weakEquivalence (f.map.prodMk g.map) := by
  let p : PointedMap X (Y × Z) M.point (N.point,O.point) :=
    ⟨f.map.prodMk g.map,Prod.ext f.point g.point⟩
  refine ⟨bijective_of_subsingleton' _,?_⟩
  intro n x
  obtain ⟨q⟩ := PathConnectedSpace.joined M.point x
  apply moveBij p.map n q
  apply C3_6.forgetPoint p
  apply (Bijective.of_comp_iff' (prodPi n N.point O.point) (induced n p)).mp
  have eq : projectPi n N.point O.point ∘ induced n p =
      fun t => (induced n f t,induced n g t) := by
    funext t
    obtain ⟨a,rfl⟩ := cubeClass_surjective t
    rfl
  rw [eq]
  by_cases hn : n = r
  · subst n
    let E := (N.label.toEquiv.trans Multiplicative.toAdd).prodCongr
      (O.label.toEquiv.trans Multiplicative.toAdd)
    apply (Bijective.of_comp_iff' E.bijective _).mp
    have he : E ∘ (fun t => (induced r f t,induced r g t)) =
        (fun w => (l w,s w)) ∘ (M.label.toEquiv.trans Multiplicative.toAdd) :=
      funext fun t => Prod.ext (hf t) (hg t)
    rw [he]
    exact bij.comp (M.label.toEquiv.trans Multiplicative.toAdd).bijective
  have := M.vanishes n hn
  have := N.vanishes n hn
  have := O.vanishes n hn
  exact bijective_of_subsingleton' _

lemma isoOfCycle {A : CDGA.{u}} (j : L ι m →ₐ[ℚ] A)
    (hc : ∀ v, A.d (j v) = 0) (bij : Bijective (cycleMap (A := A) j hc)) :
    IsoH 0 A.d j.toLinearMap ⊤ ⊥ ⊤ ⊥ := by
  simp only [IsoH,Submodule.mem_top,true_implies,true_and,Submodule.mem_bot,sub_eq_zero,
    AlgHom.toLinearMap_apply,LinearMap.zero_apply]
  constructor
  · intro v y hy
    refine ⟨0,bij.1 ?_⟩
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨y,hy.symm⟩
  · intro a ha
    obtain ⟨v,hv⟩ := bij.2 (classes A ⟨a,ha⟩)
    obtain ⟨y,hy⟩ := Ideal.Quotient.eq.mp hv.symm
    exact ⟨v,y,hy.symm⟩

lemma zeroCase [IsEmpty ι] (x : X)
    (contr : ContinuousMap.Homotopic (ContinuousMap.id X) (ContinuousMap.const X x))
    (j : L ι m →ₐ[ℚ] Alg P X) :
    IsoH 0 (Alg P X).d j.toLinearMap ⊤ ⊥ ⊤ ⊥ := by
  obtain ⟨ε,ed,_⟩ := HEMInduct.aug P C5_12.contraction x
  let s := (Algebra.ofId ℚ (L ι m)).comp (ε.comp j)
  have es : s = AlgHom.id ℚ _ := letters fun i => isEmptyElim i
  simp only [IsoH,Submodule.mem_top,true_implies,true_and,Submodule.mem_bot,sub_eq_zero,
    AlgHom.toLinearMap_apply,LinearMap.zero_apply]
  constructor
  · intro v y hy
    refine ⟨0,?_⟩
    calc
      v = s v := (DFunLike.congr_fun es v).symm
      _ = 0 := by simp [s,hy,ed]
  · intro a ha
    obtain ⟨q,z,hz⟩ := HEMInduct.contract_simple P x contr a ha
    exact ⟨q • (1 : L ι m),z,by rw [map_smul,map_one,hz,add_sub_cancel_left]⟩

lemma getMaps (hJ : Laws S J) (hn : normalized h)
    [CWStructure X] [PathConnectedSpace X] (M : Model W r X)
    (b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ)) :
    ∃ a, dual P J b h M a ∧ ∃ j : L ι (r+1) →ₐ[ℚ] Alg P X,
      ∀ i, j (letterAt (r+1) i) = (a i).val := by
  obtain ⟨v,hv,_⟩ := HUniversal.uniqueClass M (firstGroup hn M)
  obtain ⟨a,ha⟩ := dual_exists P J b h hJ M v hv
  exact ⟨a,ha,make (Alg P X).grade (Alg P X).comm (fun i => (a i).val) (fun i => (a i).property)⟩

lemma mapsProps {A : CDGA.{u}} {a : ι → ↥(A.grade m)}
    (ha : ∀ i, A.d (a i).val = 0) (j : L ι m →ₐ[ℚ] A)
    (hj : ∀ i, j (letterAt m i) = (a i).val) :
    (∀ n v, v ∈ lambdaGrade (V ι m) n → j v ∈ A.grade n) ∧
    ∀ v, A.d (j v) = 0 :=
  onLetters (A := A) j (fun i => by rw [hj]; exact (a i).property)
    (fun i => by rw [hj]; exact ha i)

/- Compare arbitrary representatives by evaluating on Hurewicz cycles. -/
lemma pullLetter (hJ : Laws S J) (hn : normalized h)
    [CWStructure X] [CWStructure Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    {M : Model W r X} {N : Model U r Y}
    {b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ)} {d : Module.Basis κ ℚ (U →ₗ[ℚ] ℚ)}
    {a : ι → Form P X (r+1)} {c : κ → Form P Y (r+1)}
    (ha : dual P J b h M a) (hc : dual P J d h N c)
    (j : L ι (r+1) →ₐ[ℚ] Alg P X) (k : L κ (r+1) →ₐ[ℚ] Alg P Y)
    (hj : ∀ i, j (letterAt (r+1) i) = (a i).val)
    (hk : ∀ i, k (letterAt (r+1) i) = (c i).val)
    (cj : ∀ v, (Alg P X).d (j v) = 0) (ck : ∀ v, (Alg P Y).d (k v) = 0)
    (f : PointedMap X Y M.point N.point) (i : ι) (z : κ)
    (coord : ∀ t, d z (N.label (induced r f t)).toAdd = b i (M.label t).toAdd) :
    cycleMap (A := Alg P X) j cj (letterAt (r+1) i) =
      (pull P f.map).onCohomology (cycleMap (A := Alg P Y) k ck (letterAt (r+1) z)) := by
  let w := a i - res P f.map _ (c z)
  have closed : (Alg P X).d w.val = 0 := by
    change (Alg P X).d ((a i).val - (pull P f.map).toAlgHom (c z).val) = 0
    rw [map_sub,← (pull P f.map).chain,(ha i).1,(hc z).1,map_zero,sub_self]
  obtain ⟨v,hv⟩ := exactPeriods hJ w closed fun p => by
    obtain ⟨t,ht⟩ := (firstGroup hn M).2.1.2 (redClass M.point r p)
    have hp : representsCycle M.point p.val (h r X M.point t) := ⟨p.property,ht.symm⟩
    unfold w
    rw [integrate_sub,integrate_pull,(ha i).2 t _ hp,
      (hc z).2 _ _ (pushRep hn f t _ hp),coord,sub_self]
  apply Ideal.Quotient.eq.mpr
  refine ⟨v,?_⟩
  change (Alg P X).d v = j (letterAt (r+1) i) -
    (pull P f.map).toAlgHom (k (letterAt (r+1) z))
  rw [hj,hk]
  exact hv

/- Compare the multiplication map with the Künneth cross product,
keeping the remaining coordinates on the left and the line on the right. -/
lemma assemble [CWStructure X] (e : Option κ ≃ ι)
    (f : C(X,Y)) (g : C(X,Z)) (weak : weakEquivalence (f.prodMk g))
    (j : L ι (r+1) →ₐ[ℚ] (Alg P X).Cohomology)
    (k : L Unit (r+1) →ₐ[ℚ] (Alg P Y).Cohomology)
    (p : L κ (r+1) →ₐ[ℚ] (Alg P Z).Cohomology)
    (hk : Bijective k) (hp : Bijective p)
    (ku : Bijective (HHirschDisk.cross (pull P (second Y Z)).onCohomology
      (pull P (HHirschDisk.first Y Z)).onCohomology))
    (a : j (letterAt (r+1) (e none)) = (pull P f).onCohomology (k (letterAt (r+1) ())))
    (b : ∀ i, j (letterAt (r+1) (e (some i))) =
      (pull P g).onCohomology (p (letterAt (r+1) i))) : Bijective j := by
  let := C1_6.cwGenerated X
  let t := f.prodMk g
  obtain ⟨l,s,E,hl,hs,pure⟩ := splitFree e (r+1)
  have gl : j.comp l = (pull P g).onCohomology.comp p :=
    letters fun i => by rw [AlgHom.comp_apply,hl,b]; rfl
  have fs : j.comp s = (pull P f).onCohomology.comp k :=
    letters fun i => by cases i; rw [AlgHom.comp_apply,hs,a]; rfl
  let T := TensorProduct.congr (LinearEquiv.ofBijective p.toLinearMap hp)
    (LinearEquiv.ofBijective k.toLinearMap hk)
  let D := HHirschDisk.cross (pull P (second Y Z)).onCohomology
    (pull P (HHirschDisk.first Y Z)).onCohomology
  have eq : j.toLinearMap.comp E.toLinearMap =
      (pull P t).onCohomology.toLinearMap.comp (D.comp T.toLinearMap) := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add _ _ h k => rw [map_add,map_add,h,k]
    | tmul x y =>
      change j (E (x ⊗ₜ[ℚ] y)) = (pull P t).onCohomology
        ((pull P (second Y Z)).onCohomology (p x) *
          (pull P (HHirschDisk.first Y Z)).onCohomology (k y))
      rw [pure,map_mul,map_mul,HHirschDisk.Bridge.pullH,HHirschDisk.Bridge.pullH]
      exact congrArg₂ (· * ·) (DFunLike.congr_fun gl x) (DFunLike.congr_fun fs y)
  apply (Bijective.of_comp_iff j E.bijective).mp
  change Bijective (j.toLinearMap.comp E.toLinearMap)
  rw [eq]
  change Bijective ((pull P t).onCohomology ∘ (D ∘ T))
  exact Bijective.comp (show Bijective (pull P t).onCohomology from C5_14.weakPL P t weak)
    (ku.comp T.bijective)

/- When the dual basis is empty, the identity and the constant map
classify the same cohomology class. -/
lemma emptyContract [CWStructure X] [PathConnectedSpace X] [FiniteDimensional ℚ W]
    [Fintype ι] [IsEmpty ι] (b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ))
    (M : Model W r X) :
    ContinuousMap.Homotopic (ContinuousMap.id X) (ContinuousMap.const X M.point) := by
  have : Subsingleton W := (coordEquiv b).injective.subsingleton
  obtain ⟨k,hk,H⟩ := C3_6.representability.{u}
  obtain ⟨_,⟨v,_,uniq,rep⟩,_⟩ := H W r X M
  let i : PointedMap X X M.point M.point := ⟨ContinuousMap.id X,rfl⟩
  let c : PointedMap X X M.point M.point := ⟨ContinuousMap.const X M.point,rfl⟩
  have same (f : PointedMap X X M.point M.point) : C3_6.Spec.pull f v = v :=
    uniq _ (fun _ => Subsingleton.elim _ _)
  obtain ⟨q⟩ := ((rep.1 X M.point M.vertex).1.2 i c).mp ((same i).trans (same c).symm)
  exact ⟨q.toHomotopy⟩

lemma combine (hJ : Laws S J) (hn : normalized h)
    [FiniteDimensional ℚ W] [Fintype ι] [Fintype κ]
    (b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ)) (e : Option κ ≃ ι)
    (one : C5_14.Spec.FreeEM P J h (std.{u} (κ := Unit)) r)
    (rest : C5_14.Spec.FreeEM P J h (std.{u} (κ := κ)) r) :
    C5_14.Spec.FreeEM P J h b r := by
  intro X _ _ _ M a ha j hj
  obtain ⟨l,s,bij,hl,hs⟩ := splitCoord b e
  obtain ⟨Y,_,_,N,_⟩ := C3_5.existence.1 (VectorQ.{u} Unit) r
  obtain ⟨Z,_,_,O,_⟩ := C3_5.existence.1 (VectorQ.{u} κ) r
  have := HUniversal.paths N
  have := HUniversal.paths O
  obtain ⟨f,hf⟩ := realizeMap M N l
  obtain ⟨g,hg⟩ := realizeMap M O s
  have weak := weakPair M N O f g l s bij hf hg
  obtain ⟨c,hc,k,hk⟩ := getMaps hJ hn N std
  obtain ⟨d,hd,p,hp⟩ := getMaps hJ hn O std
  obtain ⟨_,cj⟩ := mapsProps (A := Alg P X) (a := a) (fun i => (ha i).1) j hj
  obtain ⟨gk,ck⟩ := mapsProps (A := Alg P Y) (a := c) (fun i => (hc i).1) k hk
  obtain ⟨_,cp⟩ := mapsProps (A := Alg P Z) (a := d) (fun i => (hd i).1) p hp
  have bk := cycleMap_bijective (A := Alg P Y) k ck (one Y N c hc k hk)
  have bp := cycleMap_bijective (A := Alg P Z) p cp (rest Z O d hd p hp)
  have ku := polynomialKunneth P (X := Y) (Y := Z) Unit r k ck gk bk
  apply isoOfCycle (A := Alg P X) j cj
  refine assemble (P := P) e f.map g.map weak _ _ _ bk bp ku ?_ ?_
  · apply pullLetter hJ hn ha hc j k hj hk cj ck f
    intro t
    rw [hf,hl]
  · intro i
    apply pullLetter hJ hn ha hd j p hj hp cj cp g
    intro t
    rw [hg,hs]

lemma allRanks (hJ : Laws S J) (hn : normalized h)
    (one : C5_14.Spec.FreeEM P J h (std.{u} (κ := Unit)) r)
    (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n →
    ∀ (W : Type u) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (b : Module.Basis ι ℚ (W →ₗ[ℚ] ℚ)), C5_14.Spec.FreeEM P J h b r := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι _ card W _ _ _ b
    cases isEmpty_or_nonempty ι with
    | inl empty =>
      intro X _ _ _ M a ha j hj
      exact zeroCase M.point (emptyContract b M) j
    | inr ne =>
      let i := ne.some
      let κ := {j : ι // j ≠ i}
      have lt : Fintype.card κ < n := card ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
      exact combine hJ hn b (Equiv.optionSubtypeNe i) one
        (ih _ lt κ rfl (VectorQ.{u} κ) std)

/-- Deduce the finite-dimensional calculation from the rational line case. -/
theorem finiteEM_conditional : C5_15.Spec.rationalEM.{u} → Spec.finiteEM.{u} := by
  intro line S P J hJ
  obtain ⟨h,hn,H⟩ := line P J hJ
  refine ⟨h,hn,?_⟩
  intro W _ _ _ ι _ b r
  have one := (H (VectorQ.{u} Unit) std r).1
  have all := allRanks hJ hn one _ ι rfl W b
  refine ⟨all,?_⟩
  intro X _ _ M
  have pc := HUniversal.paths M
  obtain ⟨a,ha,j,hj⟩ := getMaps hJ hn M b
  obtain ⟨gj,cj⟩ := mapsProps (A := Alg P X) (a := a) (fun i => (ha i).1) j hj
  have bj := cycleMap_bijective (A := Alg P X) j cj (all X M a ha j hj)
  exact ⟨pc,finite_cohomology (A := Alg P X) j cj gj bj,a,ha,j,hj⟩

theorem finiteEM : Spec.finiteEM.{u} :=
  finiteEM_conditional.{u} C5_15.rationalEM.{u}

end JointTopology.Homotopy.HEMFinite
