import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveRing
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeObstructionStages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_7
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Character
import Mathlib.Algebra.FiveLemma
import Mathlib.RingTheory.Flat.Basic

/-!
# Rational comparison for the finite-pair Chern character

The proof uses the reduced ordinary direct sum in CharacterSpec. First we
prove the rank computation and the two five-lemma steps after flat base
change. The cellular induction removes a single cell of maximal dimension.
The lemma `assemble` isolates the two ordinary cohomology facts needed by
that induction. Both are proved below, before the final theorem.

For suspension we split the quotient of the product by its axes into two
collapses, each with a retract as subspace. For exactness we use based
representability in positive degree and locally constant point values in
degree zero. The coefficient comparison uses the same simplex values on
integral and rational chains.
-/

noncomputable section
open JointGeometry.Spectra.Specs
open scoped TensorProduct
namespace IndexGeometry.TOP05.RationalCharacter
open CharacterSpec ChernSpec PeriodicTheory PeriodicSpec Character
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Algebra
variable {M N L V W : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

def extendQ (i : M →+ V) : ℚ ⊗[ℤ] M →+ V :=
  (i.toIntLinearMap.liftBaseChange ℚ).toAddMonoidHom

def base (f : M →+ N) : ℚ ⊗[ℤ] M →+ ℚ ⊗[ℤ] N :=
  (f.toIntLinearMap.lTensor ℚ).toAddMonoidHom

lemma extendQ_tmul (i : M →+ V) (r : ℚ) (x : M) :
    extendQ i (r ⊗ₜ[ℤ] x) = r • i x := rfl

lemma base_exact {f : M →+ N} {g : N →+ L} (e : Function.Exact f g) :
    Function.Exact (base f) (base g) :=
  Module.Flat.lTensor_exact ℚ (f := f.toIntLinearMap) (g := g.toIntLinearMap) e

lemma square {i : M →+ V} {j : N →+ W} {f : M →+ N} {g : V →+ W}
    (h : ∀ x, g (i x) = j (f x)) : g.comp (extendQ i) = (extendQ j).comp (base f) := by
  ext z
  induction z using TensorProduct.inductionOn with
  | add _ _ a b => rw [map_add,map_add,a,b]
  | tmul r x =>
    change g (r • i x) = r • j (f x)
    rw [map_rat_smul,h]

lemma left_base {A D : Type*} [AddCommGroup A] [AddCommGroup D] (e : A ≃+ D) :
      Function.LeftInverse (base e.symm.toAddMonoidHom) (base e.toAddMonoidHom) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add,map_add,a,b]
    | tmul r x =>
      change r ⊗ₜ[ℤ] e.symm (e x) = _
      rw [e.symm_apply_apply]
lemma base_equiv (f : M ≃+ N) : Function.Bijective (base f.toAddMonoidHom) := by
  exact ⟨(left_base f).injective,(left_base f.symm).surjective⟩
end Algebra

def target (X : B) (q : ℤ) : Submodule ℚ (Q X) where
  carrier := {x | Range rationalCup X q x}
  zero_mem' := ⟨map_zero (rationalCup.pullback _),fun _ _ => rfl⟩
  add_mem' := by
    intro x y hx hy
    change Range _ _ _ _ at hx hy
    refine ⟨(map_add (rationalCup.pullback _) x y).trans ?_,fun n hn => ?_⟩
    · exact congrArg₂ (· + ·) hx.1 hy.1 |>.trans (zero_add _)
    · change x n + y n = 0
      rw [hx.2 n hn,hy.2 n hn,zero_add]
  smul_mem' := by
    intro r x hx
    change Range _ _ _ _ at hx
    refine ⟨?_,fun n hn => ?_⟩
    · unfold pb
      rw [map_rat_smul (rationalCup.pullback _),show rationalCup.pullback _ x = 0 from hx.1,
        smul_zero]
    · change r • x n = 0
      rw [hx.2 n hn,smul_zero]

variable {a : Absolute} {u : Q Loop} {c : Chart} {p : Pulls} {s : Shift} {ch : Family}
  (st : Stable rationalCup a u c p s ch)

def restricted (st : Stable rationalCup a u c p s ch)
    (q : ℤ) (X : B) (h : Nice X) (k : FiniteBased X) : H q X →+ target X q :=
  (ch q X h k).codRestrict (target X q).toAddSubmonoid (st.range q X h k)

def Good (st : Stable rationalCup a u c p s ch) (X : B) : Prop :=
  ∀ q h k, Function.Bijective (extendQ (restricted st q X h k))

include st in
lemma comparison_of_good (g : ∀ X, Good st X) : RationalCharacterSpec.Comparison rationalCup ch := by
  intro q X h k
  let i := extendQ (restricted st q X h k)
  refine ⟨(target X q).subtype.toAddMonoidHom.comp i,?_,
    Subtype.val_injective.comp (g X q h k).1,?_⟩
  · intro z
    change (i (1 ⊗ₜ[ℤ] z)).val = _
    unfold i
    rw [extendQ_tmul,one_smul]
    rfl
  · intro y
    constructor
    · rintro ⟨x,rfl⟩
      exact (i x).property
    · intro hy
      obtain ⟨x,e⟩ := (g X q h k).2 ⟨y,hy⟩
      exact ⟨x,congrArg Subtype.val e⟩

section Coefficients
open P202Specs.CupProduct P202Specs.SingularChains P202Specs.CohomologyPairs
open JointTopology.ProjectiveFormula

lemma discrete_above (T : Type) [TopologicalSpace T] [DiscreteTopology T] (n : ℕ) (hn : n ≠ 0) :
    Subsingleton (P202Specs.CupProduct.H ℚ (TopCat.of T) n) := by
  have hz : Subsingleton (homology ℚ ℚ (TopCat.of T) (n : ℤ)) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (P202.SingularDegreeZero.totallyDisconnectedHomology ℚ ℚ (TopCat.of T) n (by omega))
  exact (P202.UniversalCoefficients.evaluation_bijective ℚ
      (ordinaryComplex ℚ ℚ (TopCat.of T)) n).injective.subsingleton

local instance unitRing : DirectSum.GRing (P202Specs.CupProduct.H ℚ (TopCat.of Unit)) :=
  (rationalCup.ring (TopCat.of Unit)).gradedRing

lemma point_basis : (1 : Q Unit) ≠ 0 ∧ ∀ x : Q Unit, ∃ r : ℚ, x = r • (1 : Q Unit) := by
  let T := TopCat.of Unit
  let w : Simplex T 0 := (simplexEquiv T 0).symm (ContinuousMap.const _ ())
  have hs : Subsingleton (Simplex T 0) := (simplexEquiv T 0).injective.subsingleton
  obtain ⟨a,ha,ea⟩ := (rationalCup.ring T).unit_represents
  rw [DirectSum.one_def,ea]
  constructor
  · intro h
    rw [← map_zero (DirectSum.of (P202Specs.CupProduct.H ℚ T) 0)] at h
    have e := (P202.CupProduct.homologyπ_eq_zero_iff_zero ℚ T a).mp
      (DirectSum.of_injective (β := P202Specs.CupProduct.H ℚ T) 0 h)
    rw [e,P202.CupProduct.cocycleValue_zero] at ha
    have t := LinearMap.congr_fun ha (Finsupp.single w 1)
    simp [oneCochain,P202.SingularChains.augmentationLinear_single] at t
  intro x
  obtain ⟨b,hb⟩ := (ModuleCat.epi_iff_surjective
    ((ordinaryCochains ℚ ℚ T).homologyπ 0)).mp inferInstance (x 0)
  let r := cocycleValue ℚ T 0 b (Finsupp.single w 1)
  have e : b = r • a := by
    apply P202.CupProduct.cocycleValue_injective ℚ T 0
    apply (Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ T 0)).ext
    intro s
    rw [Subsingleton.elim s w,Finsupp.coe_basisSingleOne,P202.CupProduct.cocycleValue_smul,ha]
    simp [oneCochain,P202.SingularChains.augmentationLinear_single,r]
  refine ⟨r,?_⟩
  have hh : x = DirectSum.of _ 0 (x 0) := by
    ext n
    by_cases hn : n = 0
    · subst n
      rw [DirectSum.of_eq_same]
    · exact @Subsingleton.elim _ (discrete_above Unit n hn) _ _
  rw [hh,← hb,e,map_smul,map_rat_smul]

lemma pb_component {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (x : Q Y) (n : ℕ) :
    pb rationalCup f x n = hPullback ℚ (TopCat.ofHom f) n (x n) := by
  have e := part_pull rationalCup f x n
  change pb _ _ (DirectSum.of _ n (x n)) = DirectSum.of _ n _ at e
  unfold pb at e
  rw [rationalCup.pullback_homogeneous] at e
  exact DirectSum.of_injective _ e.symm

lemma s0_detect (x y : Q S0)
    (h : ∀ z : S0, pb rationalCup (ContinuousMap.const Unit z) x =
      pb rationalCup (ContinuousMap.const Unit z) y) : x = y := by
  let : DiscreteTopology S0 := inferInstanceAs (DiscreteTopology (Unit ⊕ PUnit))
  let t : C(S0,ℕ) := ⟨Sum.elim (fun _ => 0) (fun _ => 1),continuous_of_discreteTopology⟩
  ext n
  apply (Chern.strata t ℚ n).injective
  funext j
  let z : S0 := if j = 0 then Sum.inl () else S0.point
  have he : ChernSpec.inclusion t j =
      (ContinuousMap.const Unit z).comp (ContinuousMap.const _ ()) := by
    apply ContinuousMap.ext
    rintro ⟨x,hx⟩
    change x = z
    subst j
    cases x with
    | inl x => rfl
    | inr x => rfl
  have a := congrArg (pb rationalCup (ContinuousMap.const (Level t j) ())) (h z)
  rw [CharacterProducts.composite,CharacterProducts.composite,← he] at a
  exact (pb_component _ _ n).symm.trans ((congrArg (fun b : Q (Level t j) => b n) a).trans
    (pb_component _ _ n))
end Coefficients

lemma cyclic {M V : Type*} [AddCommGroup M] [AddCommGroup V] [Module ℚ V]
    (e : ℤ ≃+ M) (i : M →+ V) (hne : i (e 1) ≠ 0)
    (h : ∀ y, ∃ r : ℚ, y = r • i (e 1)) : Function.Bijective (extendQ i) := by
  have all (x : ℚ ⊗[ℤ] M) : ∃ r : ℚ, x = r ⊗ₜ[ℤ] e 1 := by
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy =>
      obtain ⟨r,rfl⟩ := hx
      obtain ⟨t,rfl⟩ := hy
      exact ⟨r+t,(TensorProduct.add_tmul _ _ _).symm⟩
    | tmul r x =>
      obtain ⟨z,rfl⟩ := e.surjective x
      refine ⟨z • r,?_⟩
      rw [TensorProduct.smul_tmul,← map_zsmul,zsmul_eq_mul,mul_one,Int.cast_id]
  constructor
  · intro x y eq
    obtain ⟨r,rfl⟩ := all x
    obtain ⟨t,rfl⟩ := all y
    rw [extendQ_tmul,extendQ_tmul] at eq
    rw [smul_left_injective ℚ hne eq]
  · intro y
    obtain ⟨r,rfl⟩ := h y
    exact ⟨r ⊗ₜ[ℤ] e 1,rfl⟩

section
local instance unitRing' : DirectSum.GRing (P202Specs.CupProduct.H ℚ (TopCat.of Unit)) :=
  (rationalCup.ring (TopCat.of Unit)).gradedRing

lemma good_zero {μ : ZRing} {t : Products.Binary.{0}} {b : Raise}
    (ex : Extension t b c p s) (sp : Spheres b)
    (hs : Stable rationalCup (absolute μ rationalCup) u c p s ch) : Good hs S0 := by
  intro q h k
  let : DiscreteTopology S0 := inferInstanceAs (DiscreteTopology (Unit ⊕ PUnit))
  let := h.1
  let := h.2
  obtain ⟨_,e,rank,_,odd⟩ := sp
  by_cases v : Valid q 0
  · let d := (e 0).trans (c S0 h q 0 v)
    let i := restricted hs q S0 h k
    let x : S0 := Sum.inl ()
    let f := ContinuousMap.const Unit x
    have read : pb rationalCup f (i (d 1)).val = 1 := by
      change pb rationalCup f (ch q S0 h k (c S0 h q 0 v (e 0 1))) = _
      rw [CharacterProducts.periodic hs S0 h k 0 (e 0 1) q 0 v (by unfold Valid; decide),show c S0 h 0 0 (by unfold Valid; decide) = AddEquiv.refl _ from ex.norm S0 h 0 _]
      change pb rationalCup f (ch 0 S0 h k (e 0 1)) = _
      rw [hs.zero _ _ _ (k.2.map Subtype.val)]
      unfold f x
      rw [absolute_at]
      exact (congrArg (fun n : ℤ => (n : Q Unit)) (rank 1)).trans Int.cast_one
    apply cyclic d i
    · intro he
      rw [he] at read
      exact point_basis.1 (read.symm.trans (map_zero (rationalCup.pullback _)))
    intro y
    obtain ⟨r,hr⟩ := point_basis.2 (pb rationalCup f y.val)
    refine ⟨r,Subtype.ext (s0_detect _ _ ?_)⟩
    rintro (z | z)
    · change pb rationalCup f y.val = pb rationalCup f (r • (i (d 1)).val)
      rw [hr,← read]
      exact (map_rat_smul (rationalCup.pullback _) _ _).symm
    · exact y.property.1.trans (r • i (d 1)).property.1.symm
  · have v' : Valid q 1 := by unfold Valid at *; omega
    have : Subsingleton (G 1 S0) := odd 0
    have : Subsingleton (H q S0) := (c S0 h q 1 v').symm.injective.subsingleton
    have hz (y : target S0 q) : y = 0 := by
      apply Subtype.ext
      ext n
      by_cases hn : n = 0
      · subst n
        exact y.property.2 _ v
      · exact @Subsingleton.elim _ (discrete_above S0 n hn) _ _
    have ht (z : ℚ ⊗[ℤ] H q S0) : z = 0 := by
      induction z using TensorProduct.inductionOn with
      | tmul r x => rw [Subsingleton.elim x 0,TensorProduct.tmul_zero]
      | add _ _ a b => rw [a,b,zero_add]
    exact ⟨fun x y _ => (ht x).trans (ht y).symm,fun y => ⟨0,(map_zero _).trans (hz y).symm⟩⟩
end

section Puppe
variable {X Y Z : B}

def pullQ (q : ℤ) (f : BasedMap X Y) : target Y q →+ target X q where
  toFun y := ⟨pb rationalCup f.hom y.val,by
    change Range rationalCup X q _
    constructor
    · rw [CharacterProducts.composite,show f.hom.comp (ContinuousMap.const Unit X.point) =
        ContinuousMap.const Unit Y.point from ContinuousMap.ext fun _ => f.point_eq]
      exact y.property.1
    intro n hn
    rw [pb_component,y.property.2 n hn,map_zero]⟩
  map_zero' := Subtype.ext (map_zero (rationalCup.pullback _))
  map_add' x y := Subtype.ext (map_add (rationalCup.pullback _) x.val y.val)

include st in
lemma naturalQ (q : ℤ) (f : BasedMap X Y) (h : Nice X) (l : Nice Y)
    (k : FiniteBased X) (m : FiniteBased Y) :
    (pullQ q f).comp (extendQ (restricted st q Y l m)) =
      (extendQ (restricted st q X h k)).comp (base (p q h l f)) :=
  square fun z => Subtype.ext (st.natural q h l k m f z).symm

/-- All arrows are actual pullbacks. Two of the spaces can be suspensions,
so no choice of sign for an abstract ordinary connecting map is needed. -/
lemma five {U V : B} (q : ℤ) (i : BasedMap X Y) (j : BasedMap Y Z)
    (d : BasedMap Z U) (l : BasedMap U V)
    (hx : Nice X) (hy : Nice Y) (hz : Nice Z) (hu : Nice U) (hv : Nice V)
    (kx : FiniteBased X) (ky : FiniteBased Y) (kz : FiniteBased Z)
    (ku : FiniteBased U) (kv : FiniteBased V)
    (kl : Exact (p q hu hv l) (p q hz hu d))
    (kd : Exact (p q hz hu d) (p q hy hz j))
    (kj : Exact (p q hy hz j) (p q hx hy i))
    (ol : Function.Exact (pullQ q l) (pullQ q d))
    (od : Function.Exact (pullQ q d) (pullQ q j))
    (oj : Function.Exact (pullQ q j) (pullQ q i))
    (gv : Good st V) (gu : Good st U) (gy : Good st Y) (gx : Good st X) :
    Function.Bijective (extendQ (restricted st q Z hz kz)) :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (naturalQ st q l hu hv ku kv) (naturalQ st q d hz hu kz ku)
    (naturalQ st q j hy hz ky kz) (naturalQ st q i hx hy kx ky)
    (base_exact kl) (base_exact kd) (base_exact kj) ol od oj
    (gv q hv kv).2 (gu q hu ku) (gy q hy ky) (gx q hx kx).1

/-- Exactness on three successive arrows, with no suspension encoded
in the group indices. -/
def Row (i : BasedMap X Y) (j : BasedMap Y Z) (d : BasedMap Z (suspension X)) : Prop :=
  ∀ q, Function.Exact (pullQ q j) (pullQ q i) ∧
    Function.Exact (pullQ q d) (pullQ q j) ∧
    Function.Exact (pullQ q (suspMap i)) (pullQ q d)

lemma good_quotient {t : Products.Binary.{0}} {b : Raise}
    (ex : Extension t b c p s) (per : Periodic c p s)
    (i : BasedMap X Y) (j : BasedMap Y Z) (d : BasedMap Z (suspension X))
    (hx : Nice X) (hy : Nice Y) (hz : Nice Z)
    (kx : FiniteBased X) (ky : FiniteBased Y)
    (krow : ∀ q,
        let δ := (p (q+1) hz (ex.susp X hx) d).comp (s q X hx).toAddMonoidHom
        Exact (p q hy hz j) (p q hx hy i) ∧ Exact (p q hx hy i) δ ∧ Exact δ (p (q+1) hy hz j))
    (o : Row i j d) (gx : Good st X) (gy : Good st Y)
    (gsx : Good st (suspension X)) (gsy : Good st (suspension Y)) : Good st Z := by
  intro q _ kz
  obtain ⟨r,rfl⟩ : ∃ r : ℤ, q = r + 1 := ⟨q-1,by omega⟩
  obtain ⟨_,_,_,nat⟩ := per
  refine five st (r+1) i j d (suspMap i) hx hy hz (ex.susp X hx) (ex.susp Y hy)
    kx ky kz (GradedComparison.fs kx) (GradedComparison.fs ky) ?_ ?_ (krow _).1
    (o _).2.2 (o _).2.1 (o _).1 gsy gsx gy gx
  · exact transportExact (s r Y hy) (s r X hx) (AddEquiv.refl _)
      (fun z => (nat r hx hy _ _ i z).symm) (fun _ => rfl) (krow r).2.1
  · exact transportExact (s r X hx) (AddEquiv.refl _) (AddEquiv.refl _)
      (fun _ => rfl) (fun _ => rfl) (krow r).2.2
end Puppe

section Suspension
variable {X Y : B}

lemma des_exists (hu : Positive u) (X : B) (h : Nice X) (k : FiniteBased X) (q : ℤ) :
    ∃ D : target (suspension X) (q+1) →+ target X q,
      ∀ y, Suspends rationalCup u X (D y).val y.val := by
  let := h.1
  let := h.2
  let cw := k.2.map Subtype.val
  obtain ⟨d,hd,_⟩ := desuspend_hom hu cw (target (suspension X) (q+1)).subtype.toAddMonoidHom
    (fun y => desuspension_exists hu cw y.property.1)
  exact ⟨d.codRestrict (target X q).toAddSubmonoid
    (fun y => desuspension_range hu cw (hd y) y.property),hd⟩

def des (hu : Positive u) (X : B) (h : Nice X) (k : FiniteBased X) (q : ℤ) :=
  (des_exists hu X h k q).choose

lemma des_natural (hu : Positive u) (f : BasedMap X Y) (hx : Nice X) (hy : Nice Y)
    (kx : FiniteBased X) (ky : FiniteBased Y) (q : ℤ) (y : target (suspension Y) (q+1)) :
    des hu X hx kx q (pullQ (q+1) (suspMap f) y) = pullQ q f (des hu Y hy ky q y) := by
  let := hx.1
  let := hx.2
  exact Subtype.ext (desuspension_unique hu (kx.2.map Subtype.val)
    ((des_exists hu X hx kx q).choose_spec _)
    (suspends_natural rationalCup f ((des_exists hu Y hy ky q).choose_spec y)))

include st in
lemma des_ch (q : ℤ) (hx : Nice X) (kx : FiniteBased X)
    (h : Nice (suspension X)) (k : FiniteBased (suspension X)) (z : H q X) :
    des st.positive X hx kx q (restricted st (q+1) _ h k (s q X hx z)) =
      restricted st q X hx kx z := by
  let := hx.1
  obtain ⟨_,_,hs,_⟩ := st.boundary q X hx kx z
  exact Subtype.ext (desuspension_unique st.positive (kx.2.map Subtype.val)
    ((des_exists st.positive X hx kx q).choose_spec _) hs)

/-- Injectivity of desuspension is sufficient. Surjectivity on a space
already satisfying comparison follows from the KU suspension equivalence. -/
lemma good_suspension (hx : Nice X) (kx : FiniteBased X) (g : Good st X)
    (inj : ∀ q, Function.Injective (des st.positive X hx kx q)) :
    Good st (suspension X) := by
  intro q h k
  obtain ⟨r,rfl⟩ : ∃ r : ℤ, q = r + 1 := ⟨q-1,by omega⟩
  let F := extendQ (restricted st (r+1) _ h k)
  let D := des st.positive X hx kx r
  let G := extendQ (restricted st r X hx kx)
  let E := base (s r X hx).symm.toAddMonoidHom
  have eq : D.comp F = G.comp E := by
    apply square
    intro z
    obtain ⟨x,rfl⟩ := (s r X hx).surjective z
    change D _ = restricted st _ _ _ _ ((s r X hx).symm (s r X hx x))
    rw [AddEquiv.symm_apply_apply]
    exact des_ch st _ _ _ _ _ _
  have bij : Function.Bijective (D.comp F) := by
    rw [eq]
    exact (g r hx kx).comp (base_equiv _)
  constructor
  · exact fun _ _ e => bij.1 (congrArg D e)
  · intro y
    obtain ⟨x,hx⟩ := bij.2 (D y)
    exact ⟨x,inj r hx⟩
end Suspension

section Cells
open P202.Cellular KTheoryFoundations.RelativeObstructionStages Set
open private closedCell_subset_cell_union_skeleton from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology

/-- Induction on the number of cells, deleting one cell in the highest
occupied skeleton. The step records the open complement explicitly. -/
lemma cell_induction (P : ∀ T : Type, [TopologicalSpace T] → Prop)
    (empty : ∀ T : Type, ∀ [TopologicalSpace T] [IsEmpty T], P T)
    (step : ∀ T : Type, ∀ [TopologicalSpace T] [CompactSpace T] [CWStructure T]
      (A : Subcomplex T) (n : ℕ) (c : Cell T n),
      A.carrierᶜ = openCell T n c → P A.carrier → P T)
    (T : Type) [TopologicalSpace T] [CompactSpace T] [CWStructure T] : P T := by
  classical
  suffices ∀ k : ℕ, ∀ Y : Type, ∀ [TopologicalSpace Y] [CompactSpace Y] [CWStructure Y],
      Nat.card (Σ n, Cell Y n) ≤ k → P Y from this _ T le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Y _ _ C hk
    cases isEmpty_or_nonempty Y with
    | inl e => exact empty Y
    | inr hy =>
      let D := Σ n, Cell Y n
      let : Finite D := CharacterProducts.finiteIndex Y
      let : Fintype D := Fintype.ofFinite _
      have ne : (Finset.univ : Finset D).Nonempty := by
        obtain ⟨x⟩ := hy
        obtain ⟨n,c,_⟩ := mem_iUnion₂.mp (C.cover.ge (mem_univ x))
        exact ⟨⟨n,c⟩,Finset.mem_univ _⟩
      obtain ⟨d,_,hd⟩ := Finset.exists_max_image Finset.univ (fun d : D => d.1) ne
      let A : Subcomplex Y := {
        cells := fun n => {c | (⟨n,c⟩ : D) ≠ d}
        contains_closures := by
          intro n c hc x hx
          rw [P202.Topology.closureOpenCell] at hx
          rcases closedCell_subset_cell_union_skeleton n c hx with h|h
          · exact mem_iUnion₂.mpr ⟨n,⟨c,hc⟩,h⟩
          simp only [skeletonLT,mem_iUnion] at h
          obtain ⟨m,hm,b,hb⟩ := h
          have lt := lt_of_lt_of_le hm (hd ⟨n,c⟩ (Finset.mem_univ _))
          exact mem_iUnion₂.mpr ⟨m,⟨b,fun e => lt.ne (congrArg Sigma.fst e)⟩,hb⟩ }
      have compl : A.carrierᶜ = openCell Y d.1 d.2 := by
        ext x
        constructor
        · intro hx
          obtain ⟨m,c,hc⟩ := mem_iUnion₂.mp (C.cover.ge (mem_univ x))
          by_cases e : (⟨m,c⟩ : D) = d
          · rw [← e]; exact hc
          exact (hx (mem_iUnion₂.mpr ⟨m,⟨c,e⟩,hc⟩)).elim
        · intro hx ha
          obtain ⟨m,c,hc⟩ := mem_iUnion₂.mp ha
          exact Set.disjoint_left.mp (C.disjoint_interiors (mem_univ (⟨m,c.val⟩ : D))
            (mem_univ d) c.property) hc hx
      apply step Y A d.1 d.2 compl
      let := isCompact_iff_compactSpace.mp (P202.Topology.subcomplexClosed A).isCompact
      let := subcomplexCWStructure A
      let E := Σ n, A.cells n
      let f : E → D := fun c => ⟨c.1,c.2.val⟩
      have fi : Function.Injective f :=
        Function.Injective.sigma_map Function.injective_id (fun _ => Subtype.val_injective)
      have fs : ¬ Function.Surjective f := by
        intro h
        obtain ⟨c,hc⟩ := h d
        exact c.2.property hc
      let : Finite E := Finite.of_injective _ fi
      let : Fintype E := Fintype.ofFinite _
      have lt : Nat.card E < Nat.card D := by
        rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_injective_not_surjective f fi fs
      exact ih _ (lt_of_lt_of_le lt hk) A.carrier le_rfl
end Cells

section Middle
variable {X Y Z : B}

lemma good_middle {t : Products.Binary.{0}} {b : Raise}
    (ex : Extension t b c p s)
    (i : BasedMap X Y) (j : BasedMap Y Z) (d : BasedMap Z (suspension X))
    (hx : Nice X) (hy : Nice Y) (hz : Nice Z)
    (kx : FiniteBased X) (kz : FiniteBased Z)
    (krow : ∀ q,
        let δ := (p (q+1) hz (ex.susp X hx) d).comp (s q X hx).toAddMonoidHom
        Exact (p q hy hz j) (p q hx hy i) ∧ Exact (p q hx hy i) δ ∧ Exact δ (p (q+1) hy hz j))
    (o : Row i j d) (gx : Good st X) (gz : Good st Z)
    (gsx : Good st (suspension X))
    (dx : ∀ q, Function.Bijective (des st.positive X hx kx q))
    (dy : ∀ ky q, Function.Surjective (des st.positive Y hy ky q)) : Good st Y := by
  intro q _ ky
  let h := ex.susp X hx
  let k := GradedComparison.fs kx
  let D := AddEquiv.ofBijective _ (dx q)
  let δ := (pullQ (q+1) d).comp D.symm.toAddMonoidHom
  let deltaK := (p (q+1) hz h d).comp (s q X hx).toAddMonoidHom
  have comm : δ.comp (extendQ (restricted st q X hx kx)) =
      (extendQ (restricted st (q+1) Z hz kz)).comp (base deltaK) := by
    apply square
    intro z
    have e : D.symm (restricted st q X hx kx z) =
        restricted st (q+1) _ h k (s q X hx z) :=
      D.symm_apply_eq.mpr (des_ch st q hx kx h k z).symm
    change pullQ (q+1) d (D.symm _) = _
    rw [e]
    exact Subtype.ext (st.natural (q+1) hz h kz k d _).symm
  have od : Function.Exact (pullQ q i) δ := by
    intro x
    change pullQ (q+1) d (D.symm x) = 0 ↔ _
    rw [(o (q+1)).2.2]
    constructor
    · rintro ⟨y,ey⟩
      refine ⟨des st.positive Y hy ky q y,?_⟩
      rw [← des_natural st.positive i hx hy kx ky,ey]
      exact D.apply_symm_apply x
    · rintro ⟨y,rfl⟩
      obtain ⟨w,rfl⟩ := dy ky q y
      refine ⟨w,?_⟩
      rw [← des_natural st.positive i hx hy kx ky]
      exact (D.symm_apply_apply _).symm
  have ed : Exact (p q hz h d) (p q hy hz j) := by
    obtain ⟨r,rfl⟩ : ∃ r : ℤ, q = r + 1 := ⟨q-1,by omega⟩
    exact transportExact (s r X hx) (AddEquiv.refl _) (AddEquiv.refl _)
      (fun _ => rfl) (fun _ => rfl) (krow r).2.2
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (naturalQ st q d hz h kz k) (naturalQ st q j hy hz ky kz)
    (naturalQ st q i hx hy kx ky) comm
    (base_exact ed) (base_exact (krow q).1) (base_exact (krow q).2.1)
    (o q).2.1 (o q).1 od (gsx q h k).2 (gz q hz kz) (gx q hx kx) (gz (q+1) hz kz).1
end Middle

section Retracts
variable {X Y : B}

lemma good_retract {t : Products.Binary.{0}} {b : Raise} (ex : Extension t b c p s)
    (f : BasedMap X Y) (g : BasedMap Y X) (r : g.comp f = .id X)
    (ky : FiniteBased Y) (gy : Good st Y) : Good st X := by
  intro q hx kx
  let hy := niceF ky
  let F := base (p q hx hy f)
  let G := base (p q hy hx g)
  let I := extendQ (restricted st q X hx kx)
  let J := extendQ (restricted st q Y hy ky)
  have kleft (x) : F (G x) = x := by
    induction x using TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add,map_add,a,b]
    | tmul a x =>
      change a ⊗ₜ[ℤ] p q hx hy f (p q hy hx g x) = _
      rw [← ex.comp _ hx hy hx,r,ex.identity]
  have qleft (y) : pullQ q f (pullQ q g y) = y := by
    apply Subtype.ext
    change pb rationalCup f.hom (pb rationalCup g.hom y.val) = _
    rw [CharacterProducts.composite,show g.hom.comp f.hom = ContinuousMap.id X from
      congrArg BasedMap.hom r,CharacterProducts.ident]
  have hG (x) : pullQ q g (I x) = J (G x) :=
    DFunLike.congr_fun (naturalQ st q g hy hx ky kx) x
  have hF (x) : pullQ q f (J x) = I (F x) :=
    DFunLike.congr_fun (naturalQ st q f hx hy kx ky) x
  constructor
  · intro x y e
    have hxy := (gy q hy ky).1 ((hG x).symm.trans ((congrArg (pullQ q g) e).trans (hG y)))
    exact (kleft x).symm.trans ((congrArg F hxy).trans (kleft y))
  · intro y
    obtain ⟨x,e⟩ := (gy q hy ky).2 (pullQ q g y)
    exact ⟨F x,(hF x).symm.trans ((congrArg (pullQ q f) e).trans (qleft y))⟩
end Retracts

section CellQuotient
open Products ProductSpec P202.Cellular Set JointTopology.Homotopy

lemma characteristic_pair {T : Type} [TopologicalSpace T] [CWStructure T]
    (A : Subcomplex T) (n : ℕ) (c : Cell T n)
    (he : A.carrierᶜ = openCell T n c) :
    let P := cube (Products.absolute Unit) n
    ∃ f : C(P.space,T), MapsTo f P.sub A.carrier ∧ BijOn f P.subᶜ A.carrierᶜ := by
  let P := cube (Products.absolute Unit) n
  obtain ⟨d,hd⟩ := HCubeSphere.disk n
  let f : C(P.space,T) := (characteristic T n c).comp
    ⟨fun x => d x.1,d.continuous.comp continuous_fst⟩
  have interior (x : P.space) (hx : x ∈ P.subᶜ) :
      ∃ y : OpenDisk n, interiorInclusion n y = d x.1 := by
    have hn : (d x.1).val ∉ P202.Cellular.Sphere n :=
      fun h => hx (Or.inl ((hd _).mp h))
    refine ⟨⟨(d x.1).val,Metric.mem_ball.mpr ?_⟩,rfl⟩
    exact lt_of_le_of_ne (Metric.mem_closedBall.mp (d x.1).property)
      (fun e => hn (Metric.mem_sphere.mpr e))
  refine ⟨f,?_,?_,?_,?_⟩
  · rintro x (hx|hx)
    · have h := CWStructure.boundary_lands (X := T) n c (mem_univ ⟨(d x.1).val,(hd _).mpr hx⟩)
      change f x ∈ skeletonLT T n at h
      simp only [skeletonLT,mem_iUnion] at h
      obtain ⟨m,hm,b,hb⟩ := h
      by_contra hn
      have ha : f x ∈ openCell T n c := he ▸ (show f x ∈ A.carrierᶜ from hn)
      exact Set.disjoint_left.mp (CWStructure.disjoint_interiors
        (mem_univ (⟨m,b⟩ : Σ i, Cell T i)) (mem_univ ⟨n,c⟩)
        (fun e => hm.ne (congrArg Sigma.fst e))) hb ha
    · exact False.elim hx
  · intro x hx
    obtain ⟨y,hy⟩ := interior x hx
    rw [he]
    exact ⟨y,congrArg (characteristic T n c) hy⟩
  · intro x hx y hy e
    obtain ⟨a,ha⟩ := interior x hx
    obtain ⟨b,hb⟩ := interior y hy
    have eq : a = b := (CWStructure.interior_embedding n c).injective
      ((congrArg (characteristic T n c) ha).trans (e.trans
        (congrArg (characteristic T n c) hb).symm))
    exact Prod.ext (d.injective (ha.symm.trans ((congrArg (interiorInclusion n) eq).trans hb))) (Subsingleton.elim (α := Unit) _ _)
  · rw [he]
    rintro _ ⟨y,rfl⟩
    let x := d.symm (interiorInclusion n y)
    have e : d x = interiorInclusion n y := d.apply_symm_apply _
    refine ⟨(x,()),?_,congrArg (characteristic T n c) e⟩
    rintro (hx|hx)
    · have hz := (hd x).mpr hx
      rw [e] at hz
      exact (Metric.mem_ball.mp y.property).ne (Metric.mem_sphere.mp hz)
    · exact hx
end CellQuotient

lemma good_homeo {t : Products.Binary.{0}} {b : Raise} (ex : Extension t b c p s)
    {X Y : B} (e : X ≃ₜ Y) (he : e X.point = Y.point)
    (ky : FiniteBased Y) (gy : Good st Y) : Good st X :=
  good_retract st ex ⟨⟨e,e.continuous⟩,he⟩
    ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr he.symm⟩
    (BasedMap.ext fun x => e.symm_apply_apply x) ky gy

lemma good_small {t : Products.Binary.{0}} {b : Raise} (ex : Extension t b c p s)
    (g : Good st S0) (X : B) [Subsingleton X] : Good st X := by
  let : DiscreteTopology S0 := inferInstanceAs (DiscreteTopology (Unit ⊕ PUnit))
  exact good_retract st ex (.const X S0) (.const S0 X)
    (BasedMap.ext fun _ => Subsingleton.elim _ _) ⟨niceZero.1,discrete_cells _⟩ g

open P202.Cellular
open RelativeSequence (pointed incl extend)
open BundleKSpec (pairSpace suspended)
open KTheoryFoundations.RelativeObstructionStages (subcomplexCWStructure)

lemma plus_finite (T : Type) [TopologicalSpace T] [CompactSpace T] [CWStructure T] :
    FiniteBased (pointed T) := by
  let A : Subcomplex T := ⟨fun _ => ∅,fun _ _ h => False.elim h⟩
  have e : A.carrier = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨_,c,_⟩ := Set.mem_iUnion₂.mp hx
    exact c.property
  have a := PeriodicK.pairs T A (P202.Topology.subcomplexClosed A)
  simpa [pairSpace,pointed,e] using a

def ExactOrdinary : Prop :=
  ∀ {X Y Z : B} (i : BasedMap X Y) (j : BasedMap Y Z),
    FiniteBased X → FiniteBased Y → FiniteBased Z → CofiberSpec.Exact i j →
    ∀ q, Function.Exact (pullQ q j) (pullQ q i)

def SuspensionLaw (u : Q Loop) (hu : Positive u) : Prop :=
  ∀ X h k q, Function.Bijective (des hu X h k q)

section
variable {t : Products.Binary.{0}} {b : Raise}
  (ex : Extension t b c p s) (pairs : Pairs p s) (ord : ExactOrdinary)
  (susp : SuspensionLaw u st.positive)

include ex pairs ord in
lemma triangle (T : Type) [TopologicalSpace T] [CompactSpace T] [CWStructure T]
    (A : Subcomplex T) (l : IsClosed A.carrier) :
    let X := pointed A.carrier
    let Y := pointed T
    let Z := pairSpace A.carrier l
    let i := incl A.carrier
    let j := extend (GluingSpec.collapse A.carrier l)
    ∃ (d : BasedMap Z (suspension X)) (hx : Nice X) (hy : Nice Y) (hz : Nice Z),
      Row i j d ∧ ∀ q,
        let δ := (p (q+1) hz (ex.susp X hx) d).comp (s q X hx).toAddMonoidHom
        Exact (p q hy hz j) (p q hx hy i) ∧ Exact (p q hx hy i) δ ∧ Exact δ (p (q+1) hy hz j) := by
  let := isCompact_iff_compactSpace.mp l.isCompact
  let := subcomplexCWStructure A
  let kx := plus_finite A.carrier
  let ky := plus_finite T
  let kz := PeriodicK.pairs T A l
  obtain ⟨r,e,d,he,_,er,re,hd,hx,hy,hz,_,seq⟩ := pairs T A l
  have eq : d = Cofiber.boundary (incl A.carrier) := by
    apply BasedMap.ext
    exact Cofiber.coneInd _ hd.1 hd.2
  subst d
  obtain ⟨a,b,c⟩ := RelativeSequence.transfer (incl A.carrier) e r er re
  rw [he] at a b
  exact ⟨_,hx,hy,hz,fun q => ⟨ord _ _ kx ky kz a q,
    ord _ _ ky kz (GradedComparison.fs kx) b q,
    ord _ _ kz (GradedComparison.fs kx) (GradedComparison.fs ky) c q⟩,seq⟩

include susp in
lemma good_iterated (g : Good st S0) (n : ℕ) :
    FiniteBased (suspended n S0) ∧ Good st (suspended n S0) := by
  induction n with
  | zero =>
    let : DiscreteTopology S0 := inferInstanceAs (DiscreteTopology (Unit ⊕ PUnit))
    exact ⟨⟨niceZero.1,discrete_cells S0⟩,g⟩
  | succ n ih =>
    rw [suspended,Function.iterate_succ_apply']
    exact ⟨GradedComparison.fs ih.1,good_suspension st (niceF ih.1) ih.1 ih.2
      (fun q => (susp _ _ _ q).1)⟩

open Products ProductSpec in
include ex susp in
lemma good_cell {h : PairNice} {e : Compare.{0}} {r : ProductSpec.Pull.{0}}
    (maps : PairMaps p h e r) (g : Good st S0)
    {T : Type} [TopologicalSpace T] [CompactSpace T] [CWStructure T]
    (A : Subcomplex T) (l : IsClosed A.carrier) (n : ℕ) (c : Cell T n)
    (he : A.carrierᶜ = openCell T n c) : Good st (pairSpace A.carrier l) := by
  let P := cube (Products.absolute Unit) n
  let R : Pair.{0} := ⟨T,A.carrier,l⟩
  obtain ⟨f,hf,bf⟩ := characteristic_pair A n c he
  obtain ⟨j,_,_,hj⟩ := maps P R f hf
  let E := (hj bf).1.homeomorph
  obtain ⟨a,ha,_⟩ := modelEquiv (cubeModel (Products.absolute Unit) n)
  have eq : space (Products.absolute Unit) = S0 := by
    change pairSpace (∅ : Set Unit) isClosed_empty = _
    simp [pairSpace,S0,pointed]
  have hs : FiniteBased (suspended n (space (Products.absolute Unit))) ∧
      Good st (suspended n (space (Products.absolute Unit))) := by
    rw [eq]
    exact good_iterated st susp g n
  exact good_homeo st ex (E.symm.trans a)
    ((congrArg a (E.symm_apply_eq.mpr j.point_eq.symm)).trans ha) hs.1 hs.2

include ex pairs ord susp in
lemma cellular_comparison {h : PairNice} {e : Products.Compare.{0}} {r : ProductSpec.Pull.{0}}
    (per : Periodic c p s) (maps : PairMaps p h e r) (g : Good st S0) (X : B) :
    Good st X := by
  have abs (T : Type) [TopologicalSpace T] [CompactSpace T] [CWStructure T] :
      Good st (pointed T) := by
    apply cell_induction (fun T _ => Good st (pointed T)) _ _ T
    · intro Y _ _
      let : Subsingleton (pointed Y) := by
        constructor
        rintro (x|x) (y|y)
        · exact isEmptyElim x
        · exact isEmptyElim x
        · exact isEmptyElim y
        · rfl
      exact good_small st ex g _
    intro Y _ _ _ A n c he ih
    let l := P202.Topology.subcomplexClosed A
    let := isCompact_iff_compactSpace.mp l.isCompact
    let := subcomplexCWStructure A
    let kx := plus_finite A.carrier
    obtain ⟨d,hx,hy,hz,o,row⟩ := triangle ex pairs ord Y A l
    exact good_middle st ex _ _ d hx hy hz kx (PeriodicK.pairs Y A l) row o ih
      (good_cell st ex susp maps g A l n c he)
      (good_suspension st hx kx ih (fun q => (susp _ _ _ q).1))
      (susp _ _ _) (fun ky q => (susp _ _ ky q).2)
  suffices ∀ k : FiniteBased X, Good st X from fun q h k => this k q h k
  intro k
  let := k.1
  let C := k.2.some
  let := C.val
  obtain ⟨A,hA⟩ := JointTopology.Homotopy.C2_3.vertexPair X.point (Cellular.point_mem_zero X C)
  let l := P202.Topology.subcomplexClosed A
  let := isCompact_iff_compactSpace.mp l.isCompact
  let := subcomplexCWStructure A
  let kx := plus_finite A.carrier
  let ky := plus_finite X
  obtain ⟨d,hx,hy,hz,o,row⟩ := triangle ex pairs ord X A l
  have gz : Good st (pairSpace A.carrier l) :=
    good_quotient st ex per _ _ d hx hy hz kx ky row o (abs _) (abs _)
      (good_suspension st hx kx (abs _) (fun q => (susp _ _ _ q).1))
      (good_suspension st hy ky (abs _) (fun q => (susp _ _ _ q).1))
  let f : BasedMap X (pairSpace A.carrier l) :=
    ⟨GluingSpec.collapse A.carrier l,Gluing.collapse_on l ⟨_,hA.ge rfl⟩⟩
  let R : ProductSpec.Pair.{0} := ⟨X,A.carrier,l⟩
  obtain ⟨v,hv,hp⟩ := (Products.spaceModel R).lift (ContinuousMap.id X) X.point
    (fun _ hx => hA.le hx)
  exact good_retract st ex f ⟨v,hp⟩ (BasedMap.ext hv) (PeriodicK.pairs X A l) gz
end

lemma assemble (ord : ExactOrdinary) (sus : ∀ u hu, SuspensionLaw u hu) :
    RationalCharacterSpec.result := by
  obtain ⟨fin,t,b,c,p,s,ht,ex,pairs,spheres,real,per,h,e,r,m,d,w,laws,gr,maps,coeff,stage,
    out,inside⟩ := CharacterStages.stages
  obtain ⟨u,hu⟩ := oriented (Top03Specs.AbsoluteProductAlgebra.cupRing ℤ) rationalCup
  obtain ⟨μ,ch,hs⟩ := stable_character hu ht ex
  have ab := absolute_laws μ rationalCup t ht
  have g := cellular_comparison hs ex pairs ord (sus u hu) per maps (good_zero ex spheres hs)
  exact ⟨μ,rationalCup,t,b,c,p,s,absolute μ rationalCup,u,ch,ht,ex,pairs,spheres,real,per,
    ab,hs,comparison_of_good hs g,h,e,r,m,d,w,laws,gr,maps,coeff,
    CharacterProducts.multiplicative t b c p s h e r m d w ex maps stage fin out inside
      μ rationalCup _ u ch ab hs (cancel_loop hu),out,inside⟩

section Split
open ProductSpec Products CofiberSpec
variable {X Y Z W : B}

lemma pull_comp (q : ℤ) (f : BasedMap X Y) (g : BasedMap Y Z) (x : target Z q) :
    pullQ q f (pullQ q g x) = pullQ q (g.comp f) x :=
  Subtype.ext (CharacterProducts.composite rationalCup _ _ _)

lemma pull_const (q : ℤ) (x : target Y q) :
    pullQ q (.const X Y) x = 0 := by
  apply Subtype.ext
  change pb rationalCup ((ContinuousMap.const Unit Y.point).comp (ContinuousMap.const X ())) x.val = 0
  rw [← CharacterProducts.composite,x.property.1]
  exact map_zero (rationalCup.pullback _)

lemma split_inj (ord : ExactOrdinary)
    {j : BasedMap Y Z} {d : BasedMap Z W} {i : BasedMap W X}
    (ky : FiniteBased Y) (kz : FiniteBased Z) (kw : FiniteBased W) (kx : FiniteBased X)
    (e : CofiberSpec.Exact j d) (f : CofiberSpec.Exact d i)
    (r : BasedMap X W) (hr : r.comp i = .id W) (q : ℤ) :
    Function.Injective (pullQ q j) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x,rfl⟩ := (ord j d ky kz kw e q y).mp hy
  exact (ord _ _ kz kw kx f q x).mpr ⟨pullQ q r x,by
    rw [pull_comp,hr]
    exact Subtype.ext (CharacterProducts.ident rationalCup _)⟩

lemma susp_retract {f : BasedMap X Y} {g : BasedMap Y X} (h : g.comp f = .id X) :
    (suspMap g).comp (suspMap f) = .id (suspension X) := by
  apply BasedMap.ext
  apply Cofiber.susInd
  intro t x
  exact congrArg (suspMk X t) (congrArg (fun k : BasedMap X X => k x) h)

lemma model_sequence {T : Type} [TopologicalSpace T] [CompactSpace T] [CWStructure T]
    (A : Subcomplex T) (l : IsClosed A.carrier) (v : C(T,Z))
    (m : Model (⟨T,A.carrier,l⟩ : Pair.{0}) Z v) :
    ∃ d : BasedMap Z (suspension (pointed A.carrier)),
      CofiberSpec.Exact (incl A.carrier) (extend v) ∧ CofiberSpec.Exact (extend v) d ∧
      CofiberSpec.Exact d (suspMap (incl A.carrier)) := by
  obtain ⟨e,he,hv⟩ := modelEquiv m
  let g : BasedMap (pairSpace A.carrier l) Z := ⟨⟨e,e.continuous⟩,he⟩
  let b : BasedMap Z (pairSpace A.carrier l) := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr he.symm⟩
  obtain ⟨a,r,eq,_,ar,ra⟩ := RelativeSequence.compareCone A l
  have r1 : cls ((g.comp a).comp (r.comp b)) = cls (.id _) := by
    change cls ((g.comp (a.comp r)).comp b) = _
    have H := RelativeSequence.undo ar (cls g)
    exact (congrArg (CofiberSpec.pull b Z) H).trans
      (congrArg cls (show g.comp b = .id Z from BasedMap.ext fun _ => e.apply_symm_apply _))
  have r2 : cls ((r.comp b).comp (g.comp a)) = cls (.id _) := by
    change cls (r.comp ((b.comp g).comp a)) = _
    rw [show b.comp g = .id _ from BasedMap.ext fun _ => e.symm_apply_apply _]
    exact ra
  have ev : (g.comp a).comp (coneInclusion (incl A.carrier)) = extend v := by
    change g.comp (a.comp _) = _
    rw [eq]
    apply BasedMap.ext
    rintro (x|x)
    · exact hv x
    · exact he
  have H := RelativeSequence.transfer _ _ _ r1 r2
  rw [ev] at H
  exact ⟨_,H⟩
end Split

section LoopProduct
open CharacterOrientation (arc arc_surj)
open ProductSpec Products
open scoped unitInterval
variable {X : B}

def addPoint (T : Type) [TopologicalSpace T] : C(T,pointed T) := ⟨Sum.inl,continuous_inl⟩


lemma loop_cw : FiniteBased Loop := by
  let : DiscreteTopology S0 := inferInstanceAs (DiscreteTopology (Unit ⊕ PUnit))
  exact GradedComparison.fs (X := S0) ⟨niceZero.1,discrete_cells S0⟩

lemma axis_cells (k : FiniteBased X) :
    ∃ C : CWStructure (Loop × X), letI := C
      ∃ A : Subcomplex (Loop × X), A.carrier = {z | z.1 = Loop.point} := by
  let L := loop_cw.2.some
  let M := k.2.some
  let := L.val
  let := M.val
  let := loop_cw.1
  let := k.1
  let := CharacterProducts.finiteIndex Loop
  let := CharacterProducts.finiteIndex X
  obtain ⟨i,hi⟩ := L.property
  let C := KuRelativeTensor.productCW Loop X
  let := C
  refine ⟨C,?_⟩
  apply KuRelativeTensor.closedUnion _ (isClosed_eq continuous_fst continuous_const)
  rintro ⟨a,x⟩ (ha : a = Loop.point)
  subst a
  obtain ⟨c,hc⟩ := KuRelativeTensor.locate x
  refine ⟨_,(KuRelativeTensor.joinCell ⟨0,i⟩ c).2,(KuTensor.Cells.mem _ _ i c.2 _).mpr ⟨hi,hc⟩,?_⟩
  exact fun z hz => KuRelativeTensor.singletonCell hi ((KuTensor.Cells.mem _ _ i c.2 z).mp hz).1

lemma loop_model (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (A : Set (Loop × T)) (l : IsClosed A) (a : A = {z | z.1 = Loop.point})
    (f : C(Loop × T,suspension (pointed T)))
    (e : ∀ t x, f (arc t,x) = suspMk (pointed T) t (.inl x))
    (p : ∀ x, f (Loop.point,x) = (suspension (pointed T)).point)
    [CompactSpace Loop] [T2Space Loop] :
    Model (⟨Loop × T,A,l⟩ : Pair.{0}) (suspension (pointed T)) f := by
  refine ⟨f.continuous,?_,?_,?_⟩
  · rintro ⟨z,x⟩ h
    change (z,x) ∈ A at h
    rw [a] at h
    exact (congrArg (fun w => f (w,x)) (show z = Loop.point from h)).trans (p x)
  · apply Cofiber.susInd
    rintro t (x|x)
    · exact .inr ⟨(arc t,x),e _ _⟩
    · exact .inl (suspMk_eq_point (.inr (.inr rfl)))
  · intro Y _ g y gy
    let H : C(T,C(Loop,Y)) := (g.comp (⟨Prod.swap,continuous_swap⟩ : C(T × Loop,Loop × T))).curry
    let G : C(pointed T,C(Loop,Y)) :=
      ⟨Sum.elim H (fun _ => .const _ y),continuous_sum_dom.mpr ⟨H.continuous,continuous_const⟩⟩
    let F : C(I × pointed T,Y) := ⟨fun z => G z.2 (arc z.1),
      (G.continuous.comp continuous_snd).eval (CharacterOrientation.arc_cont.comp continuous_fst)⟩
    have base (t : I) (ht : arc t = Loop.point) (x : pointed T) : F (t,x) = y := by
      cases x with
      | inl x => exact gy (arc t,x) (a.ge ht)
      | inr x => rfl
    let m : BasedMap (suspension (pointed T)) (based Y y) := suspDesc F (by
      rintro ⟨t,x⟩ (ht|ht|hx)
      · exact base t (by rw [show t = 0 from ht]; exact CharacterOrientation.arc_zero) x
      · exact base t (by rw [show t = 1 from ht]; exact CharacterOrientation.arc_one) x
      · change x = _ at hx
        subst x
        rfl)
    refine ⟨m.hom,?_,m.point_eq⟩
    rintro ⟨z,x⟩
    obtain ⟨t,rfl⟩ := arc_surj z
    change m (f (arc t,x)) = _
    rw [e]
    rfl
end LoopProduct

section SplitProjection
open CharacterOrientation (arc arc_surj)
open ProductSpec Products
variable {X : B} {T : Type} [TopologicalSpace T] [CompactSpace T] [CWStructure T]

lemma quotient_split (ord : ExactOrdinary) (A : Subcomplex T) (l : IsClosed A.carrier)
    (v : C(T,X)) (m : Model (⟨T,A.carrier,l⟩ : Pair.{0}) X v)
    (r : C(T,A.carrier)) (hr : ∀ a : A.carrier, r a.val = a)
    (k : FiniteBased X) (q : ℤ) :
    Function.Injective (pullQ q (extend v)) ∧
    Function.Exact (pullQ q (extend v)) (pullQ q (incl A.carrier)) ∧
    Function.Injective (pullQ q (suspMap (extend v))) ∧
    Function.Exact (pullQ q (suspMap (extend v))) (pullQ q (suspMap (incl A.carrier))) := by
  let := isCompact_iff_compactSpace.mp l.isCompact
  let := subcomplexCWStructure A
  let a := plus_finite A.carrier
  let b := plus_finite T
  let R := extend ((addPoint A.carrier).comp r)
  have e : R.comp (incl A.carrier) = .id _ := by
    apply BasedMap.ext
    rintro (x|x)
    · exact congrArg Sum.inl (hr x)
    · rfl
  obtain ⟨d,i,j,l⟩ := model_sequence A l v m
  exact ⟨split_inj ord b k (GradedComparison.fs a) (GradedComparison.fs b)
      j l _ (susp_retract e) q,ord _ _ a b k i q,
    split_inj ord (GradedComparison.fs b) (GradedComparison.fs k)
      (GradedComparison.fs (GradedComparison.fs a)) (GradedComparison.fs (GradedComparison.fs b))
      (Cofiber.suspendExact j) (Cofiber.suspendExact l) _ (susp_retract (susp_retract e)) q,
    ord _ _ (GradedComparison.fs a) (GradedComparison.fs b) (GradedComparison.fs k)
      (Cofiber.suspendExact i) q⟩
end SplitProjection

section Smash
open CharacterOrientation (arc arc_surj)
open Products ProductSpec
variable {X : B}

def forgetPoint (X : B) : BasedMap (pointed X) X := extend (ContinuousMap.id X)

def extra (X : B) : BasedMap Loop (suspension (pointed X)) :=
  suspMap (extend (ContinuousMap.const Unit (Sum.inl X.point : pointed X)))

lemma second_split (ord : ExactOrdinary) (k : FiniteBased X) (q : ℤ) :
    Function.Injective (pullQ q (suspMap (forgetPoint X))) ∧
    ∀ y, pullQ q (extra X) y = 0 → ∃ z, pullQ q (suspMap (forgetPoint X)) z = y := by
  let := k.1
  let C := k.2.some
  let := C.val
  obtain ⟨A,hA⟩ := JointTopology.Homotopy.C2_3.vertexPair X.point (Cellular.point_mem_zero X C)
  let l := P202.Topology.subcomplexClosed A
  let x : A.carrier := ⟨X.point,hA.ge rfl⟩
  have hx (a : A.carrier) : a.val = X.point := hA.le a.property
  have m : Model (⟨X,A.carrier,l⟩ : Pair.{0}) X (ContinuousMap.id X) :=
    ⟨continuous_id,fun _ e => hA.le e,fun y => .inr ⟨y,rfl⟩,
      fun f y e => ⟨f,fun _ => rfl,e _ x.property⟩⟩
  obtain ⟨_,_,hi,he⟩ := quotient_split ord A l (ContinuousMap.id X) m
    (.const X x) (fun a => Subtype.ext (hx a).symm) k q
  refine ⟨hi,fun y hy => (he y).mp ?_⟩
  let b : BasedMap (pointed A.carrier) S0 := extend (.const _ (Sum.inl ()))
  have eq : suspMap (incl A.carrier) = (extra X).comp (suspMap b) := by
    apply BasedMap.ext
    apply Cofiber.susInd
    rintro t (a|a)
    · exact congrArg (fun z => suspMk (pointed X) t (Sum.inl z)) (hx a)
    · rfl
  rw [eq,← pull_comp,hy,map_zero]


def fold (X : B) : C(pointed (Loop × X),Loop × X) :=
  ⟨Sum.elim id (fun _ => (Loop.point,X.point)),continuous_sum_dom.mpr
    ⟨continuous_id,continuous_const⟩⟩

lemma first_split (ord : ExactOrdinary) (k : FiniteBased X) (q : ℤ)
    (f : C(Loop × X,suspension (pointed X)))
    (e : ∀ t x, f (arc t,x) = suspMk (pointed X) t (.inl x))
    (p : ∀ x, f (Loop.point,x) = (suspension (pointed X)).point) :
    Function.Injective (pullQ q (extend f)) ∧
    ∀ y : target (pointed (Loop × X)) q, ∀ a : Q X,
      y.val = pb rationalCup (fold X) (box rationalCup u a) → Positive u →
      ∃ z, pullQ q (extend f) z = y := by
  let := loop_cw.1
  let := (niceF loop_cw).2
  let := k.1
  let := (niceF k).2
  let := k.2.some.val
  obtain ⟨C,A,hA⟩ := axis_cells k
  let := C
  let l := P202.Topology.subcomplexClosed A
  let r : C(Loop × X,A.carrier) :=
    ⟨fun z => ⟨(Loop.point,z.2),hA.ge rfl⟩,(continuous_const.prodMk continuous_snd).subtype_mk _⟩
  obtain ⟨hi,he,_⟩ := quotient_split ord A l f (loop_model X _ l hA f e p)
    r (fun z => Subtype.ext (Prod.ext (show z.val.1 = Loop.point from hA.le z.property).symm rfl))
    (GradedComparison.fs (plus_finite X)) q
  refine ⟨hi,fun y a ey hu => (he y).mp ?_⟩
  apply Subtype.ext
  change pb rationalCup (incl A.carrier).hom y.val = 0
  rw [ey,CharacterProducts.composite,CharacterProducts.pullBox]
  have eq : ContinuousMap.fst.comp ((fold X).comp (incl A.carrier).hom) =
      ContinuousMap.const _ Loop.point := by
    apply ContinuousMap.ext
    rintro (x|x)
    · exact hA.le x.property
    · rfl
  rw [eq,positive_at_point hu]
  let := (rationalCup.ring (TopCat.of (pointed A.carrier))).gradedRing
  exact zero_mul _

open JointTopology.ProjectiveFormula P202Specs.CupProduct
lemma box_parity (hu : Positive u) {q : ℤ} (x : target X q) (n : ℕ) (hn : ¬ Valid (q+1) n) :
    box rationalCup u x.val n = 0 := by
  obtain ⟨v,_,rfl⟩ := positive_component hu
  cases n with
  | zero =>
    let := (rationalCup.ring (TopCat.of (Loop × X))).gradedRing
    let := (rationalCup.ring (TopCat.of X)).gradedRing
    let := (rationalCup.ring (TopCat.of Loop)).gradedRing
    generalize x.val = a
    unfold CharacterSpec.box CharacterSpec.times CharacterSpec.pb
    induction a using DirectSum.induction_on with
    | zero => rw [map_zero,mul_zero]; rfl
    | add a b i j =>
      rw [map_add,mul_add,DFinsupp.add_apply,i,j,zero_add]
    | of n b =>
      rw [rationalCup.pullback_homogeneous,rationalCup.pullback_homogeneous,DirectSum.of_mul_of,
        DirectSum.of_eq_of_ne _ _ _ (by omega)]
  | succ n =>
    rw [show n + 1 = 1 + n by omega] at hn ⊢
    have h : part ℚ (TopCat.of X) n x.val = 0 := by
      change DirectSum.of _ n (x.val n) = 0
      rw [x.property.2 n (by unfold Valid at *; omega),map_zero]
    apply DirectSum.of_injective (β := P202Specs.CupProduct.H ℚ (TopCat.of (Loop × X))) (1+n)
    rw [map_zero]
    change part ℚ (TopCat.of (Loop × X)) (1+n) (CharacterSpec.box rationalCup (DirectSum.of _ 1 v) x.val) = 0
    rw [box_part,h]
    let := (rationalCup.ring (TopCat.of (Loop × X))).gradedRing
    unfold CharacterSpec.box CharacterSpec.times CharacterSpec.pb
    rw [map_zero,mul_zero]

lemma box_fold (hu : Positive u) {q : ℤ} (x : target X q) :
    Range rationalCup (pointed (Loop × X)) (q+1)
      (pb rationalCup (fold X) (box rationalCup u x.val)) := by
  constructor
  · rw [CharacterProducts.composite,CharacterProducts.pullBox]
    change times rationalCup (pb rationalCup (ContinuousMap.const Unit Loop.point) u) _ = 0
    rw [positive_at_point hu]
    let := (rationalCup.ring (TopCat.of Unit)).gradedRing
    exact zero_mul _
  · intro n hn
    rw [pb_component,box_parity hu x n hn,map_zero]

lemma suspends_eq (f : C(Loop × X,suspension (pointed X)))
    (e : ∀ t x, f (arc t,x) = suspMk (pointed X) t (.inl x))
    {a : Q X} {y : Q (suspension X)} (h : Suspends rationalCup u X a y) :
    pb rationalCup (extend f).hom (pb rationalCup (suspMap (forgetPoint X)).hom y) =
      pb rationalCup (fold X) (box rationalCup u a) := by
  obtain ⟨g,hg,hp,eq⟩ := h
  rw [← eq,CharacterProducts.composite,CharacterProducts.composite]
  congr 1
  apply ContinuousMap.ext
  rintro (⟨z,x⟩|b)
  · obtain ⟨t,rfl⟩ := arc_surj z
    change suspMap (forgetPoint X) (f (arc t,x)) = g (arc t,x)
    exact (congrArg (suspMap (forgetPoint X)) (e t x)).trans (hg t x).symm
  · exact (suspMap (forgetPoint X)).point_eq.trans (hp X.point).symm

lemma suspension_law (ord : ExactOrdinary) (hu : Positive u) : SuspensionLaw u hu := by
  intro X h k q
  let := h.1
  let := h.2
  let := k.2.some.val
  let := (niceF (plus_finite X)).1
  let := (niceF (plus_finite X)).2
  obtain ⟨f,hf,hp,_⟩ := exists_smash (pointed X)
  let w := f.comp ((ContinuousMap.id Loop).prodMap (addPoint X))
  have hw (t x) : w (arc t,x) = suspMk (pointed X) t (Sum.inl x) := hf t _
  obtain ⟨hi,he⟩ := first_split (u := u) ord k (q+1) w hw (fun x => hp _)
  obtain ⟨hj,hd⟩ := second_split ord k (q+1)
  have sq (y : target (suspension X) (q+1)) :
      (pullQ (q+1) (extend w) (pullQ (q+1) (suspMap (forgetPoint X)) y)).val =
      pb rationalCup (fold X) (box rationalCup u (des hu X h k q y).val) :=
    suspends_eq w hw ((des_exists hu X h k q).choose_spec y)
  constructor
  · intro y z ey
    apply hj
    apply hi
    apply Subtype.ext
    rw [sq,sq,ey]
  intro x
  obtain ⟨z,hz⟩ := he ⟨_,box_fold hu x⟩ x.val rfl hu
  have read : pb rationalCup w z.val = box rationalCup u x.val := by
    have eq := congrArg (fun a : target (pointed (Loop × X)) (q+1) =>
      pb rationalCup (addPoint (Loop × X)) a.val) hz
    change pb _ _ (pb _ _ z.val) = pb _ _ (pb _ _ _) at eq
    rw [CharacterProducts.composite,CharacterProducts.composite] at eq
    exact eq.trans (CharacterProducts.ident rationalCup _)
  let r := (ContinuousMap.id Loop).prodMk (ContinuousMap.const Loop X.point)
  have er : w.comp r = (extra X).hom := by
    apply ContinuousMap.ext
    intro b
    obtain ⟨t,rfl⟩ := arc_surj b
    exact hw t _
  have zero : pullQ (q+1) (extra X) z = 0 := by
    apply Subtype.ext
    change pb rationalCup (extra X).hom z.val = 0
    rw [← er,← CharacterProducts.composite,read,CharacterProducts.pullBox]
    have e : pb rationalCup (ContinuousMap.snd.comp r) x.val = 0 := by
      change pb rationalCup ((ContinuousMap.const Unit X.point).comp (ContinuousMap.const Loop ())) _ = _
      rw [← CharacterProducts.composite,x.property.1]
      exact map_zero (rationalCup.pullback _)
    rw [e]
    let := (rationalCup.ring (TopCat.of Loop)).gradedRing
    exact mul_zero _
  obtain ⟨y,rfl⟩ := hd z zero
  refine ⟨y,Subtype.ext (desuspension_unique hu (k.2.map Subtype.val)
    ((des_exists hu X h k q).choose_spec y) ?_)⟩
  refine ⟨(suspMap (forgetPoint X)).hom.comp w,?_,?_,?_⟩
  · intro t a
    exact (congrArg (suspMap (forgetPoint X)) (hw t a))
  · intro a
    exact (congrArg (suspMap (forgetPoint X)) (hp (Sum.inl a))).trans (suspMap _).point_eq
  · rw [← CharacterProducts.composite]
    exact read
end Smash

lemma of_exact (ord : ExactOrdinary) : RationalCharacterSpec.result :=
  assemble ord (fun _ => suspension_law ord)

section Change
open CategoryTheory HomologicalComplex P202Specs.CohomologyPairs P202Specs.SingularChains
open P202Specs.UniversalCoefficientsCohomology JointTopology.ProjectiveRing
open P202.UniversalCoefficientsCohomology (cycleClass_map cycleClass_surjective)
open P202Specs.CupProduct
variable {V W : TopCat.{0}}

lemma pull_single (S : Type) [CommRing S] (A : Type) [AddCommGroup A] [Module S A]
    (f : V ⟶ W) (n : ℕ) (a : (ordinaryCochains S A W).X (n : ℤ)) (s : Simplex V n) :
    ordinaryCochainsEquiv S A V n (((ordinaryCochainFunctor S A).map f.op).f (n : ℤ) a)
      (Finsupp.single s 1) =
    ordinaryCochainsEquiv S A W n a
      (((chainMap S S f).f n) (Finsupp.single s 1)) := by
  exact congrArg (show (ordinaryComplex S S W).X (n : ℤ) →ₗ[S] A from a)
    (ConcreteCategory.congr_hom (P202.CupProduct.ordinary_chainMap_degree S f n) _)

lemma term_natural (f : V ⟶ W) (n : ℕ) (a : (ordinaryCochains ℚ ℚ W).X (n : ℤ)) :
    compareTerms ℚ V (n : ℤ) (((ordinaryCochainFunctor ℚ ℚ).map f.op).f (n : ℤ) a) =
    ((ordinaryCochainFunctor ℤ ℚ).map f.op).f (n : ℤ) (compareTerms ℚ W (n : ℤ) a) := by
  apply (ordinaryCochainsEquiv ℤ ℚ V n).injective
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ V n)).ext
  intro s
  rw [Finsupp.coe_basisSingleOne,compare_single,pull_single,pull_single,
    P202.SingularChains.chainMap_single,P202.SingularChains.chainMap_single,compare_single]

def coeffSwitch (V : TopCat.{0}) (n : ℕ) :=
  (descend (ordinaryCochains ℚ ℚ V) (ordinaryCochains ℤ ℚ V)
    (compareTerms ℚ V) (compare_d ℚ V) (n : ℤ)).choose

lemma switch_nat (f : V ⟶ W) (n : ℕ) (x : P202Specs.CupProduct.H ℚ W n) :
    coeffSwitch V n (hPullback ℚ f n x) =
      homologyMap ((ordinaryCochainFunctor ℤ ℚ).map f.op) (n : ℤ) (coeffSwitch W n x) := by
  obtain ⟨a,rfl⟩ := cycleClass_surjective ℚ (ordinaryCochains ℚ ℚ W) (n : ℤ) x
  change coeffSwitch V n (homologyMap ((ordinaryCochainFunctor ℚ ℚ).map f.op) (n : ℤ) _) = _
  rw [cycleClass_map]
  obtain ⟨b,hb,eb⟩ := (descend _ _ (compareTerms ℚ W) (compare_d ℚ W) (n : ℤ)).choose_spec a
  obtain ⟨c,hc,ec⟩ := (descend _ _ (compareTerms ℚ V) (compare_d ℚ V) (n : ℤ)).choose_spec
    (Algebraic.cyclesMap ((ordinaryCochainFunctor ℚ ℚ).map f.op) (n : ℤ) a)
  unfold coeffSwitch
  rw [eb,ec,cycleClass_map]
  apply congrArg
  apply Subtype.ext
  rw [hc]
  exact (term_natural f n a.val).trans (congrArg
    (((ordinaryCochainFunctor ℤ ℚ).map f.op).f (n : ℤ)) hb.symm)
end Change

section Represent
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.CohomologyPairs P202Specs.RelativeFundamentalClass
open P202Specs.SingularChains P202Specs.Topology
open JointTopology.Homotopy HUniversal.Spec
open P202Specs.CupProduct
variable {X Y Z : B}

abbrev pointPairQ (X : B) := boundaryPair X {X.point}

abbrev forgetQ (X : B) (r : ℕ) :=
  homologyMap (relativeToAbsolute ℤ ℚ (pointPairQ X)) ((r+1 : ℕ) : ℤ)

lemma bij_forget (X : B) (r : ℕ) : Function.Bijective (forgetQ X r) := by
  let P := pointPairQ X
  let S := cochainSequence ℤ ℚ P
  have hs := shortExact_of_degreewise_shortExact S
    (P202.CohomologyPairs.short_exact ℤ ℚ P)
  have : Subsingleton P.sub := ⟨fun a b => Subtype.ext
      ((show a.val = X.point from a.property).trans (show b.val = X.point from b.property).symm)⟩
  let t : P.space ⟶ P.sub := TopCat.ofHom (ContinuousMap.const _ ⟨X.point,rfl⟩)
  have ht : P.inclusion ≫ t = 𝟙 P.sub := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro a
    exact Subsingleton.elim _ _
  let F := ordinaryCohomologyFunctor ℤ ℚ (r : ℤ)
  have : Epi (homologyMap S.g (r : ℤ)) := by
    change Epi (F.map P.inclusion.op)
    exact epi_of_epi_fac (show F.map t.op ≫ F.map P.inclusion.op = 𝟙 _ by
      rw [← Functor.map_comp, ← op_comp,ht,op_id,F.map_id])
  have hj : (ComplexShape.up ℤ).Rel (r : ℤ) ((r+1 : ℕ) : ℤ) := by simp
  have hm : Mono (forgetQ X r) := (hs.homology_exact₁ _ _ hj).mono_g (by
    apply (cancel_epi (homologyMap S.g (r : ℤ))).mp
    exact (hs.comp_δ _ _ hj).trans comp_zero.symm)
  let : DiscreteTopology P.sub := inferInstance
  let := discrete_above P.sub (r+1) (by omega)
  let : Subsingleton (ordinaryCohomology ℤ ℚ P.sub ((r+1 : ℕ) : ℤ)) :=
    (coeffSwitch P.sub (r+1)).symm.injective.subsingleton
  have he : Epi (forgetQ X r) :=
    (hs.homology_exact₂ ((r+1 : ℕ) : ℤ)).epi_f (by
      apply ModuleCat.hom_ext
      ext x
      exact Subsingleton.elim (α := ordinaryCohomology ℤ ℚ P.sub ((r+1 : ℕ) : ℤ)) _ _)
  let : IsIso (forgetQ X r) := isIso_of_mono_of_epi _
  exact ConcreteCategory.bijective_of_isIso _

abbrev HQ (X : B) (n : ℕ) := P202Specs.CupProduct.H ℚ (TopCat.of X) n

abbrev hp {X Y : B} (f : BasedMap X Y) (n : ℕ) : HQ Y n →ₗ[ℚ] HQ X n :=
  hPullback ℚ (TopCat.ofHom f.hom) n

def convertQ (X : B) (r : ℕ) : cohom ℚ r X.point ≃ HQ X (r+1) :=
  (Equiv.ofBijective _ (bij_forget X r)).trans (coeffSwitch (TopCat.of X) (r+1)).symm

def ptMap (f : BasedMap X Y) : PointedMap X Y X.point Y.point := ⟨f.hom,f.point_eq⟩

lemma convert_natural (f : BasedMap X Y) (r : ℕ) (z : cohom ℚ r Y.point) :
    hp f (r+1) (convertQ Y r z) = convertQ X r (C3_6.Spec.pull (ptMap f) z) := by
  apply (coeffSwitch (TopCat.of X) (r+1)).injective
  rw [hp,switch_nat]
  simp only [convertQ,Equiv.trans_apply,Equiv.ofBijective_apply]
  erw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  let m : pointPairQ X ⟶ pointPairQ Y :=
    ⟨TopCat.ofHom f.hom,by rintro x (rfl : x = X.point); exact f.point_eq⟩
  obtain ⟨_,_,a⟩ := P202.CohomologyPairs.long_exact ℤ ℚ
  exact ConcreteCategory.congr_hom ((a _ _ m).1 ((r+1 : ℕ) : ℤ)) z

def RepresentsQ (n : ℕ) (Y : B) (v : HQ Y n) : Prop :=
  ∀ X : B, FiniteBased X →
    Function.Surjective (fun f : BasedMap X Y => hp f n v) ∧
    ∀ f g : BasedMap X Y, hp f n v = hp g n v ↔ CofiberSpec.cls f = CofiberSpec.cls g

lemma positive_rep (r : ℕ) : ∃ Y v, RepresentsQ (r+1) Y v := by
  obtain ⟨T,t,c,M,_⟩ := C3_5.existence.1 ℚ r
  obtain ⟨h,_,a⟩ := C3_6.representability
  obtain ⟨v,_,_,rep⟩ := (a ℚ r T M).2.1
  let Y := based T M.point
  refine ⟨Y,convertQ Y r v,?_⟩
  intro X k
  let C := k.2.some
  let := C.val
  obtain ⟨sur,eq⟩ := (rep.1 X X.point (Cellular.point_mem_zero X C)).1
  constructor
  · intro y
    obtain ⟨z,rfl⟩ := (convertQ X r).surjective y
    obtain ⟨f,rfl⟩ := sur z
    exact ⟨⟨f.map,f.point⟩,convert_natural _ _ _⟩
  · intro f g
    rw [convert_natural,convert_natural,(convertQ X r).injective.eq_iff,eq]
    exact ⟨fun h => Quotient.sound h,fun h => Quotient.exact h⟩
end Represent

section Exactness
open CategoryTheory P202Specs.CohomologyPairs P202Specs.CupProduct
variable {X Y Z W : B}

lemma hp_comp (f : BasedMap X Y) (g : BasedMap Y Z) (n : ℕ) (x : HQ Z n) :
    hp f n (hp g n x) = hp (g.comp f) n x := by
  let F := ordinaryCohomologyFunctor ℚ ℚ (n : ℤ)
  exact ConcreteCategory.congr_hom
    (F.map_comp (TopCat.ofHom g.hom).op (TopCat.ofHom f.hom).op).symm x

lemma hp_constant (n : ℕ) (x : HQ Y n) (h : hPullback ℚ
    (TopCat.ofHom (ContinuousMap.const Unit Y.point)) n x = 0) :
    hp (.const X Y) n x = 0 := by
  let a := ContinuousMap.const Unit Y.point
  let b := ContinuousMap.const X ()
  let F := ordinaryCohomologyFunctor ℚ ℚ (n : ℤ)
  have e : hp (.const X Y) n x = hPullback ℚ (TopCat.ofHom b) n
      (hPullback ℚ (TopCat.ofHom a) n x) :=
    ConcreteCategory.congr_hom (F.map_comp (TopCat.ofHom a).op (TopCat.ofHom b).op) x
  rw [e,show hPullback ℚ (TopCat.ofHom a) n x = 0 from h,map_zero]

lemma positive_exact (i : BasedMap X Y) (j : BasedMap Y Z)
    (kx : FiniteBased X) (ky : FiniteBased Y) (kz : FiniteBased Z)
    (e : CofiberSpec.Exact i j) (r : ℕ) :
    Function.Exact (hp j (r+1)) (hp i (r+1)) := by
  obtain ⟨W,v,rep⟩ := positive_rep r
  intro y
  obtain ⟨f,rfl⟩ := (rep Y ky).1 y
  have zero : hp (.const X W) (r+1) v = 0 :=
    hp_constant _ _ (@Subsingleton.elim _ (discrete_above Unit _ (by omega)) _ _)
  change hp i (r+1) (hp f (r+1) v) = 0 ↔ _
  rw [hp_comp,← zero,(rep X kx).2]
  change CofiberSpec.pull i W (CofiberSpec.cls f) = _ ↔ _
  rw [(e W).2.2]
  constructor
  · rintro ⟨a,ha⟩
    induction a using Quotient.inductionOn with
    | _ g => exact ⟨hp g (r+1) v,(hp_comp j g _ _).trans (((rep Y ky).2 _ _).mpr ha)⟩
  · rintro ⟨z,hz⟩
    obtain ⟨g,rfl⟩ := (rep Z kz).1 z
    exact ⟨CofiberSpec.cls g,((rep Y ky).2 _ _).mp ((hp_comp j g _ _).symm.trans hz)⟩

open JointTopology.ProjectiveFormula P202Specs.SingularChains
open scoped Simplicial

abbrev PointValue := P202Specs.CupProduct.H ℚ (TopCat.of Unit) 0

def value {T : Type} [TopologicalSpace T] (a : P202Specs.CupProduct.H ℚ (TopCat.of T) 0)
    (x : T) : PointValue := hPullback ℚ (TopCat.ofHom (ContinuousMap.const Unit x)) 0 a

lemma value_pull {T U : Type} [TopologicalSpace T] [TopologicalSpace U] (f : C(T,U))
    (a : P202Specs.CupProduct.H ℚ (TopCat.of U) 0) (x : T) :
    value (hPullback ℚ (TopCat.ofHom f) 0 a) x = value a (f x) := by
  let F := ordinaryCohomologyFunctor ℚ ℚ 0
  exact ConcreteCategory.congr_hom
    (F.map_comp (TopCat.ofHom f).op (TopCat.ofHom (ContinuousMap.const Unit x)).op).symm a

lemma point_detect {T : Type} [TopologicalSpace T] (a : P202Specs.CupProduct.H ℚ (TopCat.of T) 0)
    (h : ∀ x, value a x = 0) : a = 0 := by
  obtain ⟨g,hg⟩ := rep_exists a
  have hs (s : Simplex (TopCat.of T) 0) : g s = 0 := by
    let x := simplexEquiv (TopCat.of T) 0 s (Convexity.StdSimplex.single 0)
    let u := (simplexEquiv (TopCat.of Unit) 0).symm (ContinuousMap.const _ ())
    let f := TopCat.ofHom (ContinuousMap.const Unit x)
    have eq : (TopCat.toSSet.map f).app (Opposite.op ⦋0⦌) u = s := by
      apply (simplexEquiv _ 0).injective
      rw [P202.SingularChains.simplexEquiv_postcomp]
      apply ContinuousMap.ext
      intro t
      exact congrArg (simplexEquiv _ _ s) (Subsingleton.elim _ t)
    obtain ⟨b,hb,eb⟩ := rep_pullback f hg
    have hz := (P202.CupProduct.homologyπ_eq_zero_iff_zero ℚ _ b).mp (hb.trans (h x))
    have e := eb u
    dsimp only at e
    rw [eq,hz,P202.CupProduct.cocycleValue_zero,LinearMap.zero_apply] at e
    exact e.symm
  exact rep_unique hg ⟨0,map_zero _,fun s => by rw [P202.CupProduct.cocycleValue_zero,
    LinearMap.zero_apply,hs]⟩

lemma value_ext {T : Type} [TopologicalSpace T] {a b : P202Specs.CupProduct.H ℚ (TopCat.of T) 0}
    (h : ∀ x, value a x = value b x) : a = b := by
  apply sub_eq_zero.mp
  apply point_detect
  intro x
  unfold value
  rw [map_sub,sub_eq_zero]
  exact h x

structure Values where
  down : PointValue
instance : TopologicalSpace Values := ⊥
instance : DiscreteTopology Values := ⟨rfl⟩
def Disc : B := based Values ⟨0⟩

lemma values_cont (k : FiniteBased X) (a : HQ X 0) :
    Continuous (fun x : X => (⟨value a x⟩ : Values)) := by
  let := k.2.some.val
  let := JointTopology.CWTopology.localPaths X
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ContinuousAt.congr continuousAt_const
  filter_upwards [(IsOpen.pathComponent x).mem_nhds (show x ∈ pathComponent x from Joined.refl _)] with y hy
  obtain ⟨p⟩ := (show Joined x y from hy)
  have H : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const Unit x))
      (TopCat.ofHom (ContinuousMap.const Unit y)) :=
    ⟨⟨fun z => p z.1,p.continuous.comp continuous_fst⟩,fun _ => p.source,fun _ => p.target⟩
  exact congrArg (fun v => (⟨v⟩ : Values))
    (ConcreteCategory.congr_hom ((P202.CohomologyPairs.homotopy_invariant ℚ ℚ).1 H 0) a)

lemma values_surj (k : FiniteBased X) (f : BasedMap X Disc) :
    ∃ a : HQ X 0, ∀ x, value a x = (show Values from f x).down := by
  classical
  let := k.1
  let F : C(X,Values) := f.hom
  let R := Set.range F
  let : Finite R := (isCompact_range F.continuous).finite_of_discrete.to_subtype
  let := Fintype.ofFinite R
  let e : R ↪ ℕ := (Fintype.equivFin R).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  let t : C(X,ℕ) := ⟨fun x => e ⟨F x,x,rfl⟩,
    continuous_of_discreteTopology.comp (F.continuous.subtype_mk (p := R) (fun x => ⟨x,rfl⟩))⟩
  let w (n : ℕ) : PointValue := if h : ∃ x, t x = n then (F h.choose).down else 0
  obtain ⟨a,ha⟩ := (Chern.strata t ℚ 0).surjective
    (fun n => hPullback ℚ (TopCat.ofHom (ContinuousMap.const (Level t n) ())) 0 (w n))
  refine ⟨a,fun x => ?_⟩
  let z : Level t (t x) := ⟨x,rfl⟩
  have eq := congrArg (fun b : P202Specs.CupProduct.H ℚ (TopCat.of (Level t (t x))) 0 =>
    value b z) (congrFun ha (t x))
  dsimp only at eq
  rw [value_pull,value_pull] at eq
  refine eq.trans ?_
  have iden (b : PointValue) : value b () = b :=
    ConcreteCategory.congr_hom ((ordinaryCohomologyFunctor ℚ ℚ 0).map_id (Opposite.op (TopCat.of Unit))) b
  change value (w (t x)) () = _
  rw [iden]
  have hx : ∃ y, t y = t x := ⟨x,rfl⟩
  unfold w
  rw [dite_eq_left hx]
  have hh : (⟨F hx.choose,hx.choose,rfl⟩ : R) = ⟨F x,x,rfl⟩ := e.injective hx.choose_spec
  exact congrArg (fun z : R => z.val.down) hh

lemma disc_eq {f g : BasedMap X Disc} (e : CofiberSpec.cls f = CofiberSpec.cls g) : f = g := by
  obtain ⟨H⟩ := Cofiber.hom e
  apply BasedMap.ext
  intro x
  have hc : Continuous (fun t : unitInterval => (show Values from H (t,x))) :=
    H.continuous.comp (continuous_id.prodMk continuous_const)
  exact (H.apply_zero x).symm.trans
    ((PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval) hc
      (x := 0) (y := 1)).trans (H.apply_one x))

def reducedAt (X : B) (n : ℕ) (v : HQ X n) : Prop :=
  hPullback ℚ (TopCat.ofHom (ContinuousMap.const Unit X.point)) n v = 0

def classifyZero (k : FiniteBased X) (v : HQ X 0) (h : reducedAt X 0 v) :
    BasedMap X Disc := ⟨⟨_,values_cont k v⟩,congrArg (fun a => (⟨a⟩ : Values)) h⟩

lemma zero_exact (i : BasedMap X Y) (j : BasedMap Y Z) (ky : FiniteBased Y)
    (kz : FiniteBased Z) (e : CofiberSpec.Exact i j)
    (y : HQ Y 0) (hy : reducedAt Y 0 y) :
    hp i 0 y = 0 ↔ ∃ z : HQ Z 0, reducedAt Z 0 z ∧ hp j 0 z = y := by
  constructor
  · intro h
    let f := classifyZero ky y hy
    have ef : f.comp i = .const X Disc := by
      apply BasedMap.ext
      intro x
      have hx := value_pull i.hom y x
      change value (hp i 0 y) x = _ at hx
      rw [h] at hx
      exact congrArg (fun a => (⟨a⟩ : Values)) (hx.symm.trans (map_zero _))
    obtain ⟨a,ha⟩ := ((e Disc).2.2 (CofiberSpec.cls f)).mp (congrArg CofiberSpec.cls ef)
    induction a using Quotient.inductionOn with
    | _ g =>
      have hg : g.comp j = f := disc_eq ha
      obtain ⟨z,hz⟩ := values_surj kz g
      refine ⟨z,(hz Z.point).trans (congrArg (fun v : Values => v.down) g.point_eq),?_⟩
      apply value_ext
      intro x
      exact (value_pull j.hom z x).trans ((hz (j x)).trans
        (congrArg (fun a : BasedMap Y Disc => (show Values from a x).down) hg))
  · rintro ⟨z,hz,rfl⟩
    let g := classifyZero kz z hz
    have hg : (g.comp j).comp i = .const X Disc :=
      disc_eq (((e Disc).2.2 (CofiberSpec.cls (g.comp j))).mpr ⟨CofiberSpec.cls g,rfl⟩)
    apply point_detect
    intro x
    exact (value_pull i.hom (hp j 0 z) x).trans ((value_pull j.hom z (i x)).trans
      (congrArg (fun a : BasedMap X Disc => (show Values from a x).down) hg))

lemma component_exact (i : BasedMap X Y) (j : BasedMap Y Z) (kx : FiniteBased X)
    (ky : FiniteBased Y) (kz : FiniteBased Z) (e : CofiberSpec.Exact i j)
    (n : ℕ) (y : HQ Y n) (hy : reducedAt Y n y) :
    hp i n y = 0 ↔ ∃ z : HQ Z n, reducedAt Z n z ∧ hp j n z = y := by
  cases n with
  | zero => exact zero_exact i j ky kz e y hy
  | succ n =>
    rw [positive_exact i j kx ky kz e n y]
    exact ⟨fun ⟨z,hz⟩ => ⟨z,@Subsingleton.elim _ (discrete_above Unit (n+1) (by omega)) _ _,hz⟩,
      fun ⟨z,_,hz⟩ => ⟨z,hz⟩⟩

lemma red_component (q : ℤ) (y : target Y q) (n : ℕ) : reducedAt Y n (y.val n) := by
  unfold reducedAt
  rw [← pb_component,y.property.1]
  rfl

lemma ordinary_exact : ExactOrdinary := by
  intro X Y Z i j kx ky kz e q y
  constructor
  · intro hy
    have lift (n : ℕ) : ∃ z : HQ Z n, reducedAt Z n z ∧ hp j n z = y.val n ∧
        (¬Valid q n → z = 0) := by
      by_cases h : Valid q n
      · have hn : hp i n (y.val n) = 0 := by
          rw [hp,← pb_component]
          exact congrArg (fun v : target X q => v.val n) hy
        obtain ⟨z,hz,ez⟩ := (component_exact i j kx ky kz e n _ (red_component q y n)).mp hn
        exact ⟨z,hz,ez,fun hn => (hn h).elim⟩
      · exact ⟨0,map_zero _,(map_zero _).trans (y.property.2 _ h).symm,fun _ => rfl⟩
    choose z hz ez vz using lift
    let := kz.1
    obtain ⟨N,hN⟩ := bounded Z (kz.2.map Subtype.val)
    let w : Q Z := ∑ n ∈ Finset.range N, DirectSum.of _ n (z n)
    have hw (n : ℕ) : w n = z n := by
      by_cases h : n < N
      · unfold w
        rw [DirectSum.sum_apply,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr h),
          DirectSum.of_eq_same]
        intro m _ hm
        exact DirectSum.of_eq_of_ne _ _ _ (by omega)
      exact @Subsingleton.elim _ (hN n (by omega)) _ _
    have hr : Range rationalCup Z q w := by
      constructor
      · ext n
        rw [pb_component,hw]
        exact hz n
      · intro n hn
        rw [hw,vz n hn]
    refine ⟨⟨w,hr⟩,Subtype.ext ?_⟩
    change pb rationalCup j.hom w = _
    ext n
    rw [pb_component,hw]
    exact ez n
  · rintro ⟨z,rfl⟩
    apply Subtype.ext
    change pb rationalCup i.hom (pb rationalCup j.hom z.val) = 0
    ext n
    rw [pb_component]
    exact (component_exact i j kx ky kz e n _ (red_component q (pullQ q j z) n)).mpr
      ⟨z.val n,red_component q z n,(pb_component _ _ n).symm⟩
end Exactness

theorem comparison : RationalCharacterSpec.result := of_exact ordinary_exact

end IndexGeometry.TOP05.RationalCharacter
end
