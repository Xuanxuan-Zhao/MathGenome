import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_11
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMAssembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMRepresent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_9

noncomputable section
open JointGeometry.StableModels
open CategoryTheory JointGeometry.Spectra.Specs JointGeometry.StableModels.Specs
open JointGeometry.CWReplacement.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
open HomologicalComplex (homologyMap)
namespace IndexGeometry.TOP05
universe u
namespace OrdinarySpectrum
open OrdinarySpectrumSpec IndexGeometry.TOP05.Sequential TheoriesSpec Cohomology ExactSpec EMRepresentSpec
open EMNormalization (coeffMap)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

abbrev HA (A : Type u) [AddCommGroup A] :=
  OrthogonalSpec.restrict ⟨LinearizeSpec.HB A,Linearize.spectrum A⟩
abbrev M (E : SequentialSpectrum.{u}) (j : ℤ) (X : CW.{u}) :=
  localizeSpectrum.obj (suspensionSpectrumOf (space X)) ⟶ localizeSpectrum.obj (levelShift j E)

lemma adj (X : CW.{u}) (n : ℕ) (E : SequentialSpectrum.{u}) (h : isOmegaSpectrum E) :
    ∃ a : Spaces.Classes X.val (E.obj.stage n) ≃ M E n X,
      ∀ f, a (CofiberSpec.cls f) = extend X n E f := by
  induction n generalizing E with
  | zero =>
    obtain ⟨_,ha⟩ := Triangles.adjunction X.val X.property.2.some
    exact ha E h
  | succ n ih => exact ih (forwardLevelShift E) (fun m => h (m+1))

lemma pre {X Y : CW.{u}} (f : BasedMap X.val Y.val) (n : ℕ) (E : SequentialSpectrum.{u})
    (g : BasedMap Y.val (E.obj.stage n)) :
    induced f ≫ extend Y n E g = extend X n E (g.comp f) := by
  induction n generalizing E with
  | zero =>
    unfold induced extend Sequential.localizeSpectrum
    erw [← Functor.map_comp]
    apply congrArg stableLocalization.map
    apply ObjectProperty.hom_ext
    exact (suspensionSpectrumStrictAdjunction X.val E.obj).injective rfl
  | succ n ih => exact ih (forwardLevelShift E) g

lemma post (X : CW.{u}) (n : ℕ) {E F : SequentialSpectrum.{u}} (g : E ⟶ F) :
    ∃ b : localizeSpectrum.obj (levelShift n E) ⟶ localizeSpectrum.obj (levelShift n F),
      ∀ f, extend X n E f ≫ b = extend X n F ((g.hom.level n).comp f) := by
  induction n generalizing E F with
  | zero =>
    refine ⟨stableLocalization.map g, fun f => ?_⟩
    unfold extend
    erw [← Functor.map_comp]
    apply congrArg stableLocalization.map
    apply ObjectProperty.hom_ext
    exact (suspensionSpectrumStrictAdjunction X.val F.obj).injective rfl
  | succ n ih => exact ih (forwardShiftFunctor.map g)

lemma back (E : Spectrum.{u}) (h : IsOmegaSpectrum E) (d : Subsingleton (loops (E.stage 0))) :
    IsOmegaSpectrum (backwardShift E) := by
  intro i
  cases i with
  | succ i => exact h i
  | zero =>
    let f := adjoint ((backwardShift E).structureMap 0)
    let e : zeroSpace.{u} ≃ₜ loops (E.stage 0) :=
      { toFun := f
        invFun := fun _ => zeroSpace.point
        left_inv := fun _ => Subsingleton.elim (α := PUnit) _ _
        right_inv := fun _ => d.elim _ _
        continuous_toFun := f.hom.continuous
        continuous_invFun := continuous_const }
    exact P202.Topology.homeomorph_weakHomotopyEquivalence e

variable (A : Type u) [AddCommGroup A]

/-- The first backward shift is already an Omega spectrum since the based
loop space of the discrete zeroth stage is a singleton. -/
lemma neg (X : CW.{u}) (n : ℕ) : Subsingleton (M (HA A) (.negSucc n) X) := by
  have h : IsOmegaSpectrum (backwardShift^[n+1] (HA A).obj) := by
    induction n with
    | zero =>
      refine back _ (Linearize.stable A (Linearize.spectrum A)).1 ?_
      let : DiscreteTopology ((HA A).obj.stage 0) := (Linearize.levelZero A).1
      refine ⟨fun x y => loop_ext fun t => ?_⟩
      have c (p : loops ((HA A).obj.stage 0)) : asPath p t = ((HA A).obj.stage 0).point :=
        (PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
          (asPath p).continuous).trans (asPath p).source
      exact (c x).trans (c y).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine back _ ih ?_
      rw [Function.iterate_succ_apply']
      exact ⟨fun x y => loop_ext fun _ => Subsingleton.elim (α := PUnit) _ _⟩
  obtain ⟨e,_⟩ := Exactness.atZero Triangles.adjunction (levelShift (.negSucc n) (HA A)) h
  refine @Function.Surjective.subsingleton _ _ _ ?_ (e X).surjective
  change Subsingleton (Spaces.Classes X.val ((backwardShift^[n+1] (HA A).obj).stage 0))
  rw [Function.iterate_succ_apply']
  constructor
  rintro ⟨f⟩ ⟨g⟩
  exact congrArg (Quotient.mk _) (BasedMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)

lemma negOrd (X : CW.{u}) (j : ℤ) (hj : j < 0) : Subsingleton (ordinary A j X) := by
  let D := Chains.relativeCochains (SmashSpec.pt X.val) A
  have := ModuleCat.subsingleton_of_isZero
    (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (SmashSpec.pt X.val) j hj).1
  apply ModuleCat.subsingleton_of_isZero
  apply (D.sc j).isZero_homology_of_isZero_X₂
  refine @ModuleCat.isZero_of_subsingleton _ _ _ ?_
  change Subsingleton ((OrdinarySpec.red X.val).X j →ₗ[ℤ] A)
  exact ⟨fun a b => LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

variable {A} {B : Type u} [AddCommGroup B]

open LinearizeSpec in
def coeff (m : A →ₗ[ℤ] B) : HA A ⟶ HA B :=
  OrthogonalSpec.restriction.map (show OrthogonalSpec.Map
    ⟨HB A,Linearize.spectrum A⟩ ⟨HB B,Linearize.spectrum B⟩ from {
    level := coeffMap m
    natural := by
      intro i j k x
      let g : S.{u} i → S.{u} j := fun v => ULift.up (OrthogonalSpec.compose k v.down)
      change Finsupp.mapRange m (map_zero m) (push A (S i).point (S j).point g x) =
        push B (S i).point (S j).point g (Finsupp.mapRange m (map_zero m) x)
      generalize (show SumAt A (S i).point from x) = v
      induction v using Finsupp.induction with
      | zero => simp
      | single_add z a v _ _ ih =>
        rw [map_add,Finsupp.mapRange_add',Finsupp.mapRange_add',map_add,ih]
        simp only [push,Finsupp.liftAddHom_apply_single,Finsupp.mapRange_single,
          EMNormalization.map_symbol] })

lemma onto (A : Type u) [AddCommGroup A] (X : CW.{u}) (n : ℕ) :
    Function.Surjective (extend X n (HA A)) := by
  obtain ⟨e,he⟩ := adj X n (HA A) (Linearize.stable A (Linearize.spectrum A)).1
  intro a
  obtain ⟨⟨f⟩,rfl⟩ := e.surjective a
  exact ⟨f,(he f).symm⟩

variable [Preadditive StableHomotopyCategory.{u}]

abbrev V (A : Type u) [AddCommGroup A] (X : CW.{u}) (n : ℕ) := M (HA A) n X

lemma action (X : CW.{u}) (n : ℕ) (m : A →ₗ[ℤ] B) :
    ∃ d : V A X n →+ V B X n, ∀ f,
      d (extend X n (HA A) f) = extend X n (HA B) ((coeffMap m n).comp f) := by
  obtain ⟨b,h⟩ := post X n (coeff m)
  exact ⟨⟨⟨fun a => a ≫ b, Limits.zero_comp⟩,fun _ _ => Preadditive.add_comp _ _ _ _ _ _⟩,h⟩

omit [Preadditive StableHomotopyCategory.{u}] in
lemma actComp {C : Type u} [AddCommGroup C] (X : CW.{u}) (n : ℕ)
    (i : A →ₗ[ℤ] B) (p : B →ₗ[ℤ] C) (q : A →ₗ[ℤ] C) (h : ∀ a, p (i a) = q a)
    (f : BasedMap X.val (K A n)) :
    (coeffMap p n).comp ((coeffMap i n).comp f) = (coeffMap q n).comp f := by
  apply BasedMap.ext
  intro x
  apply Finsupp.ext
  intro z
  exact h _

/-- Lift two classes to coefficients A × A by the two inclusions and add them
there. Postcomposition is additive in the stable category. The projections
recover the classes, and the fold computes pointwise addition. -/
lemma add (X : CW.{u}) (n : ℕ) (ι : Family.{u}) (hr : Represents ι)
    (e : V A X n ≃ H X.val A n)
    (he : ∀ f, e (extend X n (HA A) f) = ev ι f) (x y : V A X n) :
    e (x+y) = e x + e y := by
  let i := LinearMap.inl ℤ A A
  let k := LinearMap.inr ℤ A A
  let p := LinearMap.fst ℤ A A
  let q := LinearMap.snd ℤ A A
  obtain ⟨l,hl⟩ := action X n i
  obtain ⟨r,hr'⟩ := action X n k
  obtain ⟨s,hs⟩ := action X n p
  obtain ⟨t,ht⟩ := action X n q
  obtain ⟨b,hb⟩ := action X n (p+q)
  obtain ⟨z,hz⟩ := action X n (0 : A →ₗ[ℤ] A)
  have zero (a : V A X n) : z a = 0 := by
    obtain ⟨f,rfl⟩ := onto A X n a
    obtain ⟨g,hg⟩ := onto A X n (0 : V A X n)
    refine Eq.trans ?_ (map_zero z)
    rw [← hg, hz, hz]
    exact congrArg (extend X n (HA A)) (BasedMap.ext fun _ => Finsupp.ext fun _ => rfl)
  have ident (f : BasedMap X.val (K A n)) :
      (coeffMap (LinearMap.id : A →ₗ[ℤ] A) n).comp f = f :=
    BasedMap.ext fun _ => Finsupp.ext fun _ => rfl
  have pair (a : V (A × A) X n) : e (b a) = e (s a) + e (t a) := by
    obtain ⟨f,rfl⟩ := onto (A × A) X n a
    rw [hb,hs,ht,he,he,he]
    obtain ⟨_,_,ha,_⟩ := hr A n X.val X.property.2
    exact ha _ _ _ (fun _ => Finsupp.ext fun _ => rfl)
  have w := pair (l x + r y)
  obtain ⟨f,rfl⟩ := onto A X n x
  obtain ⟨g,rfl⟩ := onto A X n y
  rw [map_add,map_add s,map_add t,hl,hr',hb,hb,hs,hs,ht,ht,
    actComp X n i (p+q) LinearMap.id (fun a => add_zero a),
    actComp X n k (p+q) LinearMap.id (fun a => zero_add a),
    actComp X n i p LinearMap.id (fun _ => rfl),
    actComp X n k p 0 (fun _ => rfl),
    actComp X n i q 0 (fun _ => rfl),
    actComp X n k q LinearMap.id (fun _ => rfl),
    ident,ident,← hz,← hz,zero,zero,add_zero,zero_add] at w
  exact w

lemma nonneg (ι : Family.{u}) (hr : Represents ι) (A : Type u) [AddCommGroup A]
    (n : ℕ) (X : CW.{u}) :
    ∃ e : V A X n ≃+ ordinary A n X, ∀ f, e (extend X n (HA A) f) = ev ι f := by
  obtain ⟨a,ha⟩ := adj X n (HA A) (Linearize.stable A (Linearize.spectrum A)).1
  obtain ⟨b,hb,_⟩ := hr A n X.val X.property.2
  let e := a.symm.trans b
  have he (f) : e (extend X n (HA A) f) = ev ι f := by
    rw [← ha,Equiv.trans_apply,a.symm_apply_apply]
    exact hb f
  exact ⟨⟨e,add X n ι hr e he⟩,he⟩

omit [Preadditive StableHomotopyCategory.{u}] in
lemma cohom (ι : Family.{u}) (hr : Represents ι) (hs : SuspensionLaw ι)
    (A : Type u) [AddCommGroup A] :
    OrdinarySpectrumSpec.cohomological A ι (Linearize.spectrum A) := by
  intro P
  let E := HA A
  choose a ha using nonneg ι hr A
  have nz (j : ℤ) (hj : j < 0) (X : CW.{u}) : Subsingleton (M E j X) := by
    cases j with
    | ofNat n => exact False.elim ((Int.natCast_nonneg n).not_gt hj)
    | negSucc n => exact neg A X n
  let e : ∀ j X, M E j X ≃+ ordinary A j X :=
    fun j X => match j with
    | .ofNat n => a n X
    | .negSucc n =>
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun _ => (neg A X n).elim _ _
        right_inv := fun _ => (negOrd A X _ (by omega)).elim _ _
        map_add' := fun _ _ => (zero_add _).symm }
  have nat (j : ℤ) {X Y : CW.{u}} (f : BasedMap X.val Y.val) (x : M E j Y) :
      e j X (induced f ≫ x) =
        homologyMap ((OrdinarySpec.contra A).map (OrdinarySpec.push f).op) j (e j Y x) := by
    cases j with
    | negSucc n => exact (negOrd A X (.negSucc n) (by omega)).elim _ _
    | ofNat n =>
      obtain ⟨g,rfl⟩ := onto A Y n x
      change a n X (induced f ≫ extend Y n (HA A) g) =
        pullH f A n (a n Y (extend Y n (HA A) g))
      rw [pre,ha,ha]
      exact EMNormalization.pull_comp f g (ι A n)
  refine ⟨e,fun j _ _ f => nat j f,nz,ha,?_,?_⟩
  · -- This includes the suspension from degree -1 to degree zero.
    intro j hj X s
    obtain ⟨p,hp⟩ := Exactness.cohomological.{u}
    obtain ⟨T,r,_⟩ := hp E
    let : Subsingleton (M E j X) := nz j hj X
    let : Subsingleton (T.H j X) := (r j X).injective.subsingleton
    let : Subsingleton (T.H (j+1) (Susp X s)) := (T.shift j X s).symm.injective.subsingleton
    exact (r (j+1) (Susp X s)).symm.injective.subsingleton
  · intro n X s
    obtain ⟨d,hd⟩ := EMNormalization.susp_exists X.property.2 A n
    let S := ((a n X).trans d).trans (a (n+1) (Susp X s)).symm
    have eq (x) : a (n+1) (Susp X s) (S x) = d (a n X x) :=
      (a (n+1) (Susp X s)).apply_symm_apply _
    refine ⟨S,?_,fun x => ⟨?_,fun {_ _ g} D =>
      nat (n+1 : ℕ) ((collapse g).comp D.toCone) (S x)⟩⟩
    · intro f
      apply (a (n+1) (Susp X s)).injective
      rw [eq,ha,ha]
      exact EMNormalization.suspended_unique (hd _) ((hs A _ n).2 X.val X.property.2 f)
    · change Suspended (a n X x) (a (n+1) (Susp X s) (S x))
      rw [eq]
      exact hd _

omit [Preadditive StableHomotopyCategory.{u}] in
lemma comparison_boundary {T U : Homology.Theory.{u}} (η : Homology.Comparison T U)
    (j : ℤ) {X Y C : CW.{u}} {f : BasedMap X.val Y.val} (D : ConeModel f C) s a :
    η.app j X (Homology.boundary T.toGradedFunctor j D s a) =
      Homology.boundary U.toGradedFunctor j D s (η.app (j+1) C a) := by
  apply (U.shift j X s).injective
  rw [← η.suspension_comm]
  let p := (collapse f).comp D.toCone
  change η.app _ _ (T.shift j X s ((T.shift j X s).symm
    (T.push (j+1) (X := C) (Y := Susp X s) p a))) =
    U.shift j X s ((U.shift j X s).symm
    (U.push (j+1) (X := C) (Y := Susp X s) p (η.app _ _ a)))
  rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,η.natural]

omit [Preadditive StableHomotopyCategory.{u}] in
theorem homologicalWithSuspension : OrdinarySpectrumSpec.homologicalWithSuspension.{u} := by
  intro A inst h P
  let := P.model
  let := P.strict
  obtain ⟨c,Q,q,_,_,_,_,_,T,U,η,r,e,d,w,hu,_,hs,hn,_,_,hb⟩ :=
    EMAssembly.comparisonSuspension A P
  exact ⟨T,U,η,r,e,hu,hs,hn,fun j X => (hb j X).1,fun j _ _ _ _ => comparison_boundary η j⟩

omit [Preadditive StableHomotopyCategory.{u}] in
lemma homol (A : Type u) [AddCommGroup A] :
    OrdinarySpectrumSpec.homological A (Linearize.spectrum A) := by
  intro P
  obtain ⟨T,U,η,r,e,hu,_,hn,hb,hd⟩ := homologicalWithSuspension A (Linearize.spectrum A) P
  exact ⟨T,U,η,r,e,hu,hn,hb,hd⟩

end OrdinarySpectrum


theorem ordinaryCoefficients : OrdinarySpectrumSpec.result.{u} := by
  obtain ⟨P,_⟩ := Exactness.cohomological.{u}
  obtain ⟨ι,h0,hr,_,hs,hb,_⟩ := EMRepresent.classification.{u}
  refine ⟨⟨P⟩,Exactness.homological.1,ι,h0,hr,hs,hb,?_⟩
  intro A _
  obtain ⟨ho,hz,hv⟩ := Linearize.stable A (Linearize.spectrum A)
  exact ⟨Linearize.spectrum A,ho,hz,hv,OrdinarySpectrum.cohom ι hr hs A,
    OrdinarySpectrum.homologicalWithSuspension A (Linearize.spectrum A)⟩

end IndexGeometry.TOP05
