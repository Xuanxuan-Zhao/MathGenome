import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BEvenRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSphereRank
noncomputable section
open CategoryTheory P202Specs P202Specs.CupProduct P202Specs.CohomologyPairs
namespace JointTopology.EvenRing
open SphereRank SphereGysinSpec EulerSpec BundleOrientationSpec Characteristic ProjectiveFormula
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false
attribute [-instance] AddCommGroup.toIntModule
variable {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y] {n : ℕ}
open P202.CupProduct P202Specs.SingularChains

local notation "TY" => TopCat.of Y
local notation "LL" => constLine R Y
local notation "RC" => LocalSystems.RelativeCochain (base Y) LL

private def readC (a : Cochain R TY n) : RC n :=
  ⟨fun s => a (Finsupp.single s 1), fun _ h => False.elim (h (Top03Specs.LocalSingular.initial _))⟩

private lemma readD (a : Cochain R TY n) :
    LocalSystems.relativeCoboundary (base Y) LL n (readC a) = readC (delta R TY n a) := by
  apply Subtype.ext
  funext s
  change LocalSystems.coboundary LL n (readC a).val s =
    a (P202Specs.SingularChains.boundary R R TY n (Finsupp.single s 1))
  rw [P202.SingularChains.boundary_single,map_sum,LocalSystems.coboundary,
    LinearMap.pi_apply,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  rfl

private lemma readSurj (x : RC n) : ∃ a : Cochain R TY n, readC a = x := by
  refine ⟨Finsupp.llift R R R _ (fun s => x.val s),Subtype.ext ?_⟩
  funext s
  change Finsupp.llift R R R _ (fun t => (x.val t : R)) (Finsupp.single s 1) = (x.val s : R)
  simp [Finsupp.llift_apply,Finsupp.lift_apply]

private lemma readZero (a : Cochain R TY n) : readC a = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R TY n)).ext
    intro s
    rw [Finsupp.coe_basisSingleOne]
    exact congrFun (congrArg Subtype.val h) s
  · rintro rfl
    rfl

private lemma ordinaryRep (a : Z LL n) : ∃ x : H R TY n, Rep x a.val.val := by
  obtain ⟨b,hb⟩ := readSurj a.val
  have hc : delta R TY n b = 0 := (readZero _).mp (by
    rw [← readD,hb]; exact a.property)
  refine ⟨_, cycleOfCochain R TY n b hc, rfl, fun s => ?_⟩
  rw [cocycleValue_cycleOfCochain]
  exact congrFun (congrArg Subtype.val hb) s

private lemma localRep (x : H R TY n) : ∃ a : Z LL n, Rep x a.val.val := by
  obtain ⟨b,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((ordinaryCochains R R TY).homologyπ (n : ℤ))).mp inferInstance x
  refine ⟨⟨readC (cocycleValue R TY n b),LinearMap.mem_ker.mpr ?_⟩, b,rfl,fun _ => rfl⟩
  rw [readD,cocycleValue_delta]
  rfl

private lemma same {x y : H R TY n} {a b : Z LL n}
    (ha : Rep x a.val.val) (hb : Rep y b.val.val) : x = y ↔ cl a = cl b := by
  obtain ⟨v,rfl,hv⟩ := ha
  obtain ⟨w,rfl,hw⟩ := hb
  have h : readC (cocycleValue R TY n (v-w)) = a.val - b.val := by
    rw [cocycleValue_sub]
    apply Subtype.ext
    funext s
    exact congrArg₂ (fun x y : R => x-y) (hv s) (hw s)
  rw [← sub_eq_zero,← map_sub,cl,cl,Submodule.Quotient.eq]
  change _ ↔ a.val - b.val ∈ ThomSpec.boundaries R (base Y) LL n
  rw [← h]
  cases n with
  | zero =>
    rw [ThomSpec.boundaries,Submodule.mem_bot,readZero]
    refine (homologyπ_eq_zero_iff_zero R TY (v-w)).trans ?_
    exact ⟨fun e => by rw [e,cocycleValue_zero],fun e =>
      cocycleValue_injective R TY 0 (e.trans (cocycleValue_zero R TY 0).symm)⟩
  | succ n =>
    rw [homologyπ_eq_zero_iff_positive,ThomSpec.boundaries,LinearMap.mem_range]
    constructor
    · rintro ⟨c,hc⟩
      exact ⟨readC c,by rw [readD,hc]⟩
    · rintro ⟨c,hc⟩
      obtain ⟨d,rfl⟩ := readSurj c
      rw [readD] at hc
      refine ⟨d,?_⟩
      apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R TY (n+1))).ext
      intro s
      rw [Finsupp.coe_basisSingleOne]
      exact congrFun (congrArg Subtype.val hc) s

private lemma compareOrd (R : Type) [CommRing R] (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    ∃ E : ordinary R Y n ≃ H R (TopCat.of Y) n, E 0 = 0 ∧
      ∀ a : Z (constLine R Y) n, Rep (E (cl a)) a.val.val := by
  let A := Z (constLine R Y) n
  choose f hf using (fun a : A => ordinaryRep a)
  have he (a b : A) := same (hf a) (hf b)
  choose g hg using (fun x : ordinary R Y n => Submodule.Quotient.mk_surjective _ x)
  let F := fun x => f (g x)
  have hF (a : A) : F (cl a) = f a := (he _ _).mpr (hg _)
  have hbij : Function.Bijective F := by
    constructor
    · intro x y e
      exact (hg x).symm.trans (((he _ _).mp e).trans (hg y))
    · intro y
      obtain ⟨a,ha⟩ := localRep y
      exact ⟨cl a,(hF a).trans ((same (hf a) ha).mpr rfl)⟩
  refine ⟨Equiv.ofBijective F hbij,?_,fun a => ?_⟩
  · have h0 : Rep (0 : H R (TopCat.of Y) n) (0 : A).val.val :=
      ⟨0,map_zero _,fun s => by rw [cocycleValue_zero]; rfl⟩
    exact (hF 0).trans ((same (hf 0) h0).mpr rfl)
  · change Rep (F (cl a)) _
    rw [hF]
    exact hf a

private lemma prodRep (D : CohomologyRing R TY) {k : ℕ}
    {x : H R TY n} {y : H R TY k} {a : Z LL n} {b : Z LL k}
    (ha : Rep x a.val.val) (hb : Rep y b.val.val) :
    Rep (D.product _ _ x y) (left (L := LL) a.val.val b.val.val) := by
  obtain ⟨v,rfl,hv⟩ := ha
  obtain ⟨w,rfl,hw⟩ := hb
  obtain ⟨z,hz,he⟩ := D.represents _ _ v w
  refine ⟨z,he.symm,fun s => ?_⟩
  rw [hz,P202.CupProduct.cup_single,one_mul,hv,hw]
  rfl

private lemma pullRep {X : Type} [TopologicalSpace X] (g : TopCat.of X ⟶ TY)
    {x : H R TY n} {a : Z LL n} (ha : Rep x a.val.val) :
    Rep (hPullback R g n x) (LocalSystems.pull g (K := LL) (𝟙 _) n a.val.val) := by
  obtain ⟨v,rfl,hv⟩ := ha
  rw [hPullback_homologyπ]
  refine ⟨_,rfl,fun s => ?_⟩
  rw [cocycleValue_pullback]
  change cocycleValue R TY n v (((chainMap R R g).f n).hom (Finsupp.single s 1)) = _
  rw [P202.SingularChains.chainMap_single,hv]
  rfl

private lemma gysinOrd (hg : gysinType) (U : Plane Y) (h : 0 < U.V.rank)
    (D : CohomologyRing R TY)
    (hs : ∀ k, Function.Surjective (hPullback R (piS U.V U.g) k)) :
    ∃ e : H R TY U.V.rank,
      (∀ c : Z LL U.V.rank, cl c = orientedEuler U.V U.O R h U.t → Rep e c.val.val) ∧
      (∀ q, Function.Injective (fun a => D.product q _ a e)) ∧
      (∀ q, Function.Exact (fun a => D.product q _ a e)
        (hPullback R (piS U.V U.g) (q+U.V.rank))) ∧
      ∀ k, k < U.V.rank → Function.Injective (hPullback R (piS U.V U.g) k) := by
  obtain ⟨G,E,law,c,hc,hm⟩ := hg U h R
  choose A za ha using compareOrd R Y
  choose B zb hb using compareOrd R (Sph U)
  let e := A _ (cl c)
  have res (k) (x : ordinary R Y k) :
      B k (G.res k x) = hPullback R (piS U.V U.g) k (A k x) := by
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b,hb',he⟩ := law.2.2.1 k a
    rw [show Submodule.Quotient.mk a = cl a from rfl,he]
    exact (same (hb k b) (show Rep _ b.val.val from by
      rw [hb']; exact pullRep _ (ha k a))).mpr rfl
  have mul (q) (x : ordinary R Y q) :
      A _ (G.mul q (E q x)) = D.product q _ (A q x) e := by
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨d,hd,he⟩ := hm q a
    rw [show Submodule.Quotient.mk a = cl a from rfl,he]
    exact (same (ha _ d) (show Rep _ d.val.val from by
      rw [hd]; exact prodRep D (ha q a) (ha _ c))).mpr rfl
  have sur (k) : Function.Surjective (G.res k) := by
    intro y
    obtain ⟨v,hv⟩ := hs k (B k y)
    obtain ⟨x,rfl⟩ := (A k).surjective v
    exact ⟨x,(B k).injective ((res k x).trans hv)⟩
  obtain ⟨ex,lo,_,push⟩ := law.1
  refine ⟨e,fun d hd => by rw [← hc] at hd; simpa only [hd,e] using ha _ d,?_,?_,?_⟩
  · intro q
    have inj : Function.Injective (G.mul q) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨he,hp⟩ := push (q+U.V.rank-1) q (by omega)
      obtain ⟨y,rfl⟩ := (hp x).mp hx
      exact (he y).mpr (sur _ y)
    intro a b hab
    obtain ⟨x,rfl⟩ := (A q).surjective a
    obtain ⟨y,rfl⟩ := (A q).surjective b
    dsimp only at hab
    rw [← mul,← mul] at hab
    exact congrArg (A q) ((E q).injective (inj ((A _).injective hab)))
  · intro q y
    obtain ⟨x,rfl⟩ := (A _).surjective y
    rw [← res,← zb _,(B _).injective.eq_iff,ex]
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := (E q).surjective u
      exact ⟨_,(mul q v).symm⟩
    · rintro ⟨u,hu⟩
      obtain ⟨v,rfl⟩ := (A q).surjective u
      exact ⟨_,(A _).injective ((mul q v).trans hu)⟩
  · intro k hk a b hab
    obtain ⟨x,rfl⟩ := (A k).surjective a
    obtain ⟨y,rfl⟩ := (A k).surjective b
    rw [← res,← res] at hab
    exact congrArg (A k) (lo k hk ((B k).injective hab))


private def castRC (R : Type) [CommRing R] (a :
    LocalSystems.RelativeCochain (base Y) (constLine ℤ Y) n) :
    LocalSystems.RelativeCochain (base Y) (constLine R Y) n :=
  ⟨fun s => Int.castRingHom R (a.val s),fun _ h => False.elim (h (Top03Specs.LocalSingular.initial _))⟩

private lemma castD (a : LocalSystems.RelativeCochain (base Y) (constLine ℤ Y) n) :
    LocalSystems.relativeCoboundary (base Y) LL n (castRC R a) =
    castRC R (LocalSystems.relativeCoboundary (base Y) (constLine ℤ Y) n a) := by
  apply Subtype.ext
  funext s
  change LocalSystems.coboundary LL n (castRC R a).val s =
    Int.castRingHom R (LocalSystems.coboundary (constLine ℤ Y) n a.val s)
  simp only [LocalSystems.coboundary,LinearMap.pi_apply,LinearMap.sum_apply]
  change (∑ i : Fin (n+2), (-1 : ℤ)^i.val • Int.castRingHom R (a.val (face i s))) =
    Int.castRingHom R (∑ i : Fin (n+2), (-1 : ℤ)^i.val • (a.val (face i s) : ℤ))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).symm

private def castZ (R : Type) [CommRing R] (a : Z (constLine ℤ Y) n) :
    Z (constLine R Y) n :=
  ⟨castRC R a.val,LinearMap.mem_ker.mpr (by
    rw [castD,LinearMap.mem_ker.mp a.property]
    exact Subtype.ext (funext fun _ => map_zero (Int.castRingHom R)) )⟩

private lemma castEq {a b : Z (constLine ℤ Y) n} (h : cl a = cl b) :
    cl (castZ R a) = cl (castZ R b) := by
  apply (Submodule.Quotient.eq _).mpr
  have t := (Submodule.Quotient.eq _).mp h
  change a.val - b.val ∈ ThomSpec.boundaries ℤ (base Y) (constLine ℤ Y) n at t
  change castRC R a.val - castRC R b.val ∈ ThomSpec.boundaries R (base Y) LL n
  have eq : castRC R a.val - castRC R b.val = castRC R (a.val-b.val) :=
    Subtype.ext (funext fun s => (map_sub (Int.castRingHom R) (a.val.val s) (b.val.val s)).symm)
  rw [eq]
  cases n with
  | zero =>
    rw [ThomSpec.boundaries,Submodule.mem_bot] at t ⊢
    rw [t]
    exact Subtype.ext (funext fun _ => map_zero (Int.castRingHom R))
  | succ n =>
    obtain ⟨d,hd⟩ := t
    exact ⟨castRC R d,by rw [castD,hd]⟩

private lemma identifyRep {x : H R TY n} {f} (hx : Rep x f) :
    ∃ a : Z LL n, Rep x a.val.val ∧ a.val.val = f := by
  obtain ⟨b,rfl,hb⟩ := hx
  refine ⟨⟨readC (cocycleValue R TY n b),LinearMap.mem_ker.mpr ?_⟩, ⟨b,rfl,fun _ => rfl⟩,funext hb⟩
  rw [readD,cocycleValue_delta]
  rfl

private lemma reduceClass (R : Type) [CommRing R] (x : H ℤ TY n) :
    ∃ y : H R TY n, ∀ f, Rep x f → Rep y (fun s => (f s : R)) := by
  obtain ⟨a,ha⟩ := localRep x
  obtain ⟨y,hy⟩ := ordinaryRep (castZ R a)
  refine ⟨y,fun f hf => ?_⟩
  obtain ⟨b,hb,rfl⟩ := identifyRep hf
  obtain ⟨z,hz⟩ := ordinaryRep (castZ R b)
  rw [(same hy hz).mpr (castEq ((same ha hb).mp rfl))]
  exact hz

private lemma liftClass (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    (g : TopCat.of X ⟶ TY) (x : H ℤ TY n) (b : H R (TopCat.of X) n)
    (hb : ∀ f, Rep (hPullback ℤ g n x) f → Rep b (fun s => (f s : R))) :
    ∃ y : H R TY n, (∀ f, Rep x f → Rep y (fun s => (f s : R))) ∧
      hPullback R g n y = b := by
  obtain ⟨y,hy⟩ := reduceClass R x
  obtain ⟨a,ha⟩ := localRep x
  have h₁ := pullRep g (a := castZ R a) (x := y) (hy _ ha)
  have h₂ := hb _ (pullRep g ha)
  obtain ⟨c,hc,he⟩ := identifyRep h₁
  exact ⟨y,hy,(same hc (show Rep b c.val.val by rw [he]; exact h₂)).mpr rfl⟩
section PolynomialArgument
open Polynomial
variable {A B D : Type} [CommRing A] [Ring B] [Ring D]
    [Algebra R A] [Algebra R B] [Algebra R D]

private lemma independence (f : A[X] →ₐ[R] B) (j : B →ₐ[R] D)
    (hc : Function.Injective (fun a => j (f (C a)))) (hz : j (f X) = 0)
    (hinj : Function.Injective (fun x => x * f X)) : Function.Injective f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p
  induction p using WellFounded.induction (InvImage.wf (fun p : A[X] => p.degree) wellFounded_lt) with
  | h p ih =>
    intro hp
    by_cases h : p = 0
    · exact h
    have eq := congrArg f (divX_mul_X_add p)
    rw [map_add,map_mul,hp] at eq
    have c : p.coeff 0 = 0 := by
      apply hc
      have t := congrArg j eq
      rw [map_add,map_mul,hz,mul_zero,zero_add,map_zero j] at t
      simpa only [map_zero] using t
    rw [c,map_zero,map_zero,add_zero] at eq
    have he := ih p.divX (Polynomial.degree_divX_lt h) (hinj (eq.trans (zero_mul _).symm))
    simpa only [he,c,zero_mul,map_zero,add_zero] using (divX_mul_X_add p).symm

private lemma kernel (f : A[X] →ₐ[R] B) (j : B →ₐ[R] D)
    (hc : Function.Injective (fun a => j (f (C a)))) (hz : j (f X) = 0)
    (hf : Function.Surjective f) (x : B) : j x = 0 ↔ ∃ y, x = y * f X := by
  constructor
  · obtain ⟨p,rfl⟩ := hf x
    intro hp
    have eq := congrArg f (divX_mul_X_add p)
    rw [map_add,map_mul] at eq
    have c : p.coeff 0 = 0 := by
      apply hc
      have t := congrArg j eq
      rw [map_add,map_mul,hz,mul_zero,zero_add,hp] at t
      simpa only [map_zero] using t
    rw [c,map_zero,map_zero,add_zero] at eq
    exact ⟨_,eq.symm⟩
  · rintro ⟨y,rfl⟩
    rw [map_mul,hz,mul_zero]
end PolynomialArgument

section Grading
variable {X W : TopCat.{0}} (D : CohomologyRing R X)
local notation "ι" => DirectSum.of (H R X)
local notation "A" => HStar R X
private lemma degreeMul (k : ℕ) (x : A) (e : H R X n) :
    letI := D.gradedRing
    (x * ι n e) (k+n) = D.product _ _ (x k) e := by
  letI := D.gradedRing
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [add_mul,DFinsupp.add_apply,hx,hy,DFinsupp.add_apply,map_add,LinearMap.add_apply]
  | of i a =>
    rw [DirectSum.of_mul_of,D.product_eq]
    by_cases h : k = i
    · subst i
      rw [DirectSum.of_eq_same,DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h,DirectSum.of_eq_of_ne _ _ _ (by omega),
        map_zero,LinearMap.zero_apply]

private lemma lowMul (k : ℕ) (h : k < n) (x : A) (e : H R X n) :
    letI := D.gradedRing
    (x * ι n e) k = 0 := by
  letI := D.gradedRing
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [add_mul,DFinsupp.add_apply,hx,hy,add_zero]
  | of i a =>
    rw [DirectSum.of_mul_of,DirectSum.of_eq_of_ne _ _ _ (by omega)]

private lemma degreePull (ν : NaturalCohomologyRing.{0,0} R) (g : W ⟶ X) (x : A) (k : ℕ) :
    (ν.pullback g x) k = hPullback R g k (x k) := by
  letI := (ν.ring X).gradedRing
  letI := (ν.ring X).algebra
  letI := (ν.ring W).gradedRing
  letI := (ν.ring W).algebra
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,DFinsupp.add_apply,hx,hy,DFinsupp.add_apply,map_add]
  | of i a =>
    rw [ν.pullback_homogeneous]
    by_cases h : k = i
    · subst i
      rw [DirectSum.of_eq_same,DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h,DirectSum.of_eq_of_ne _ _ _ h,map_zero]

private lemma gradedLift {m : ℕ} :
    letI := D.gradedRing
    letI := D.algebra
    ∀ (f : Poly R m →ₐ[R] A)
      (hf : ∀ i, ∃ d, ∃ a : H R X d, f (MvPolynomial.X i) = ι d a)
      (p : Poly R m) (k : ℕ), ∃ q, f q = ι k (f p k) := by
  letI := D.gradedRing
  letI := D.algebra
  intro f hf p
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro k
    change ∃ q, f q = ι k (f (algebraMap R (Poly R m) c) k)
    rw [f.commutes,DirectSum.algebraMap_apply]
    by_cases h : k = 0
    · subst k
      exact ⟨algebraMap R _ c,by rw [f.commutes,DirectSum.algebraMap_apply,DirectSum.of_eq_same]⟩
    · exact ⟨0,by rw [map_zero,DirectSum.of_eq_of_ne _ _ _ h,map_zero]⟩
  | add p q hp hq =>
    intro k
    obtain ⟨a,ha⟩ := hp k
    obtain ⟨b,hb⟩ := hq k
    exact ⟨a+b,by rw [map_add,ha,hb,map_add,DFinsupp.add_apply,map_add]⟩
  | mul_X p i hp =>
    intro k
    obtain ⟨d,a,ha⟩ := hf i
    rw [map_mul,ha]
    by_cases h : k < d
    · exact ⟨0,by rw [map_zero,lowMul D k h,map_zero]⟩
    obtain ⟨l,rfl⟩ : ∃ l, k = l+d := ⟨k-d,by omega⟩
    obtain ⟨q,hq⟩ := hp l
    exact ⟨q * MvPolynomial.X i,by
      rw [map_mul,ha,hq,DirectSum.of_mul_of,D.product_eq,degreeMul D]⟩

private lemma centralEven (e : H R X n) (he : Even n) :
    letI := D.gradedRing
    e |> (fun t => ∀ b : A, Commute b (ι n t)) := by
  letI := D.gradedRing
  intro b
  induction b using DirectSum.induction_on with
  | zero => exact Commute.zero_left _
  | add _ _ ha hb => exact ha.add_left hb
  | of i a =>
    have h := D.graded_commutative i n a e
    rw [(he.mul_left i).neg_one_pow,one_smul] at h
    change _ * _ = _ * _
    simp only [DirectSum.of_mul_of,D.product_eq]
    exact DirectSum.of_eq_of_gradedMonoid_eq h

private lemma generation {m : ℕ} (ν : NaturalCohomologyRing.{0,0} R) (g : W ⟶ X)
    (pos : 0 < n) (e : H R X n)
    (ex : ∀ q, Function.Exact (fun a => (ν.ring X).product q _ a e) (hPullback R g (q+n)))
    (lo : ∀ k, k < n → Function.Injective (hPullback R g k)) :
    letI := (ν.ring X).gradedRing
    letI := (ν.ring X).algebra
    ∀ (f : Poly R m →ₐ[R] A)
      (hf : ∀ i, ∃ d, ∃ a : H R X d, f (MvPolynomial.X i) = ι d a)
      (hs : Function.Surjective (fun p => ν.pullback g (f p)))
      (F : Polynomial (Poly R m) →ₐ[R] A)
      (_ : ∀ p, F (Polynomial.C p) = f p) (_ : F Polynomial.X = ι n e),
      Function.Surjective F := by
  letI := (ν.ring X).gradedRing
  letI := (ν.ring X).algebra
  intro f hf hs F fc fx
  have aux (k : ℕ) (x : H R X k) : ∃ p, F p = ι k x := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      obtain ⟨p,hp⟩ := hs (DirectSum.of _ k (hPullback R g k x))
      dsimp only at hp
      obtain ⟨q,hq⟩ := gradedLift (ν.ring X) f hf p k
      have h : hPullback R g k (f p k) = hPullback R g k x := by
        rw [← degreePull ν,hp,DirectSum.of_eq_same]
      by_cases hk : k < n
      · exact ⟨Polynomial.C q,by rw [fc,hq,lo _ hk h]⟩
      obtain ⟨l,rfl⟩ : ∃ l, k = l+n := ⟨k-n,by omega⟩
      obtain ⟨y,hy⟩ := (ex l (x - f p (l+n))).mp (by rw [map_sub,h,sub_self])
      obtain ⟨r,hr⟩ := ih l (by omega) y
      refine ⟨r * Polynomial.X + Polynomial.C q,?_⟩
      dsimp only at hy
      rw [map_add,map_mul,hr,fx,fc,hq,DirectSum.of_mul_of,(ν.ring X).product_eq,hy,
        ← map_add,sub_add_cancel]
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0,map_zero _⟩
  | of i a => exact aux i a
  | add x y hx hy =>
    obtain ⟨p,rfl⟩ := hx
    obtain ⟨q,rfl⟩ := hy
    exact ⟨_,map_add F p q⟩
end Grading

theorem presentation_conditional (stable : stableType) (gysin : gysinType) :
    presentationType := by
  intro Y _ m hm U rank pos W split C B R _ μ ν
  letI := (ν.ring (TopCat.of Y)).gradedRing
  letI := (ν.ring (TopCat.of Y)).algebra
  letI := (ν.ring (TopCat.of (Sph U))).gradedRing
  letI := (ν.ring (TopCat.of (Sph U))).algebra
  rintro ⟨b,hb⟩
  let g := piS U.V U.g
  let jstar := ν.pullback g
  have liftP (i : Fin (m-1)) :
      ∃ y : H R (TopCat.of Y) (4*(i.val+1)),
        Pontryagin (U := U) μ C (i.val+1) (DirectSum.of (H R (TopCat.of Y)) _ y) ∧
        jstar (DirectSum.of _ _ y) = b (MvPolynomial.X i) := by
    obtain ⟨z,hz,hrep⟩ := hb i
    rw [← (stable U W split μ C B _).1] at hrep
    obtain ⟨y,hy,he⟩ := liftClass R g (pontryaginValue μ C _) z hrep
    refine ⟨y,⟨y,rfl,hy⟩,?_⟩
    rw [hz,show jstar = ν.pullback g from rfl,ν.pullback_homogeneous,he]
  choose p hp jp using liftP
  let S := Subalgebra.center R (HStar R (TopCat.of Y))
  let z : Fin (m-1) → S := fun i =>
    ⟨DirectSum.of _ _ (p i),Subalgebra.mem_center_iff.mpr
      (centralEven (ν.ring _) (p i) (by exact (show Even 4 from by decide).mul_right _))⟩
  let f : Poly R m →ₐ[R] HStar R (TopCat.of Y) := S.val.comp (MvPolynomial.aeval z)
  have fx (i) : f (MvPolynomial.X i) = DirectSum.of _ _ (p i) := by
    dsimp only [f,AlgHom.comp_apply]
    rw [MvPolynomial.aeval_X]
    rfl
  have jf : jstar.comp f = b.toAlgHom := MvPolynomial.algHom_ext (fun i => by
    rw [AlgHom.comp_apply,fx]; exact jp i)
  have comp (a) : jstar (f a) = b a := DFunLike.congr_fun jf a
  have sur : Function.Surjective jstar := fun x =>
    ⟨f (b.symm x),(comp _).trans (b.apply_symm_apply x)⟩
  have surH (k) : Function.Surjective (hPullback R g k) := by
    intro x
    obtain ⟨v,hv⟩ := sur (DirectSum.of _ k x)
    exact ⟨v k,(degreePull ν g v k).symm.trans
      ((congrArg (fun w : HStar R (TopCat.of (Sph U)) => w k) hv).trans
        (DirectSum.of_eq_same _ _))⟩
  obtain ⟨e,he,inj,ex,lo⟩ := gysinOrd gysin U pos (ν.ring _) surH
  let u := DirectSum.of (H R (TopCat.of Y)) _ e
  let F := Polynomial.eval₂AlgHom f u (fun a =>
    centralEven (ν.ring _) e (by rw [rank]; exact even_two_mul _) (f a))
  have fc (a) : F (Polynomial.C a) = f a := Polynomial.eval₂_C f.toRingHom u
  have fe : F Polynomial.X = u := Polynomial.eval₂_X f.toRingHom u
  have hc : Function.Injective (fun a => jstar (F (Polynomial.C a))) := by
    simpa only [fc,comp] using (show Function.Injective (fun a => b a) from b.injective)
  have hinj : Function.Injective (fun x => x * F Polynomial.X) := by
    rw [fe]
    intro x y hxy
    apply DFinsupp.ext
    intro k
    apply inj k
    exact (degreeMul (ν.ring _) k x e).symm.trans
      ((congrArg (fun w : HStar R (TopCat.of Y) => w (k+U.V.rank)) hxy).trans
        (degreeMul (ν.ring _) k y e))
  have hz : jstar (F Polynomial.X) = 0 := by
    have aux (k) (a : H R (TopCat.of Y) k) :
        jstar (DirectSum.of _ _ a * u) = 0 := by
      rw [show jstar = ν.pullback g from rfl,show u = DirectSum.of _ _ e from rfl,
        DirectSum.of_mul_of,(ν.ring _).product_eq,ν.pullback_homogeneous,
        (ex k _).mpr ⟨a,rfl⟩,map_zero]
    rw [fe,← one_mul u]
    exact aux 0 GradedMonoid.GOne.one
  have hs : Function.Surjective F :=
    generation ν g pos e ex lo f (fun i => ⟨_,p i,fx i⟩)
      (fun x => ⟨b.symm x,(comp _).trans (b.apply_symm_apply x)⟩) F fc fe
  refine ⟨sur,AlgEquiv.ofBijective F ⟨independence F jstar hc hz hinj,hs⟩,
    e,he,fe,?_,hinj,kernel F jstar hc hz hs⟩
  intro i
  change Pontryagin (U := U) μ C _ (F (Polynomial.C (MvPolynomial.X i)))
  rw [fc,fx]
  exact hp i

end JointTopology.EvenRing

theorem _root_.«JointTopology».«EvenRing».«presentation» : _root_.«JointTopology».«EvenRing».«presentationType» :=
  @_root_.«JointTopology».«EvenRing».«presentation_conditional» (@_root_.«JointTopology».«SphereRank».«stable») (@_root_.«JointTopology».«SphereRank».«gysin»)
