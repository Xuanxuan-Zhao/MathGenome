import MathGenome.Internal.TopologyRiemannianGeometry.P202.Comparison.DeRhamRing
import Mathlib.Algebra.Field.ZMod
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddProductTests
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddCyclicDetector
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Counit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Products
noncomputable section
namespace IndexGeometry.TOP05.OddProductTests
open CategoryTheory P202Specs.CupProduct P202Specs.AlexanderWhitney
open scoped TensorProduct DirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {p n d : ℕ}
lemma dual_cycle {p : ℕ} [Fact p.Prime] {I G H : Type} [Finite I]
    [AddCommGroup G] [AddCommGroup H] [Module (ZMod p) H]
    (e : G →+ Module.Dual (ZMod p) H) (he : Function.Injective e) (v : I → G)
    (hv : Function.Injective (fun a : I →₀ ZMod p => a.sum fun i r => r.val • v i))
    (c : I → ZMod p) : ∃ x : H, ∀ i, e (v i) x = c i := by
  let B := Finsupp.linearCombination (ZMod p) (fun i => e (v i))
  have h (a : I →₀ ZMod p) : B a = e (a.sum fun i r => r.val • v i) := by
    simp only [B,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_nsmul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hb : Function.Injective B := fun a b hab =>
    hv (he ((h a).symm.trans (hab.trans (h b))))
  obtain ⟨x,hx⟩ := (LinearMap.flip_surjective_iff₁.mpr hb) (Finsupp.linearCombination (ZMod p) c)
  refine ⟨x,fun i => ?_⟩
  have h' := LinearMap.congr_fun hx (Finsupp.single i 1)
  simpa only [LinearMap.flip_apply,B,Finsupp.linearCombination_single,one_smul] using h'

abbrev coRing (p : ℕ) := P202.CupProduct.naturalCupRing.{0,0} (ZMod p) P202.EilenbergZilber.equivalence
abbrev Star (p : ℕ) (X : TopCat.{0}) := HStar (ZMod p) X
local instance cupGrading (p : ℕ) (X : TopCat.{0}) : DirectSum.GRing (H (ZMod p) X) :=
  ((coRing p).ring X).gradedRing
local instance cupAlgebra (p : ℕ) (X : TopCat.{0}) : DirectSum.GAlgebra (ZMod p) (H (ZMod p) X) :=
  ((coRing p).ring X).algebra
abbrev inc (p : ℕ) (X : TopCat.{0}) := DirectSum.of (H (ZMod p) X)
abbrev Hm (p : ℕ) (X : TopCat.{0}) := P202Specs.TopologicalKunneth.H (ZMod p) X
abbrev evalAt (p : ℕ) (X : TopCat.{0}) (d : ℕ) : H (ZMod p) X d →ₗ[ZMod p] Module.Dual (ZMod p) (Hm p X d) :=
  P202Specs.UniversalCoefficients.evaluation (ZMod p) (ZMod p)
    (P202Specs.SingularChains.ordinaryComplex (ZMod p) (ZMod p) X) (d : ℤ)

variable {X Y : TopCat.{0}} {a b r s : ℕ}

def probe (x : Hm p X r) : Star p X →+ ZMod p where
  toFun u := evalAt p X r (u r) x
  map_zero' := by simp
  map_add' := by intro u v; simp

lemma probe_same (x : Hm p X r) (u : H (ZMod p) X r) :
    probe x (inc p X r u) = evalAt p X r u x := by
  change evalAt p X r ((inc p X r u) r) x = _
  rw [DirectSum.of_eq_same]

lemma probe_other (x : Hm p X r) (u : H (ZMod p) X a) (h : r ≠ a) :
    probe x (inc p X a u) = 0 := by
  change evalAt p X r ((inc p X a u) r) x = _
  rw [DirectSum.of_eq_of_ne _ _ _ h,map_zero,LinearMap.zero_apply]

def crossCycle (x : Hm p X r) (y : Hm p Y s) : Hm p (productSpace X Y) (r+s) :=
  P202Specs.TopologicalKunneth.ordinaryExternal (ZMod p)
    (P202.EilenbergZilber.externalProductData (ZMod p)) X Y r s (x ⊗ₜ[ZMod p] y)

lemma inc_mul (u : H (ZMod p) X a) (v : H (ZMod p) X b) :
    inc p X a u * inc p X b v =
      inc p X (a+b) (((coRing p).ring X).product a b u v) := by
  rw [DirectSum.of_mul_of,((coRing p).ring X).product_eq]

lemma probe_cross (x : Hm p X r) (y : Hm p Y s)
    (u : H (ZMod p) X a) (v : H (ZMod p) Y b) :
    probe (crossCycle x y)
      ((coRing p).pullback (firstProjection X Y) (inc p X a u) *
       (coRing p).pullback (secondProjection X Y) (inc p Y b v)) =
    probe x (inc p X a u) * probe y (inc p Y b v) := by
  rw [(coRing p).pullback_homogeneous,(coRing p).pullback_homogeneous,inc_mul]
  by_cases h : r+s = a+b
  · by_cases ha : r = a
    · have hb : s = b := by omega
      subst r s
      rw [probe_same,probe_same,probe_same]
      exact P202.DeRhamRing.externalCup_evaluation _ a b _ _ u v x y
    · rw [probe_other x u ha,zero_mul]
      let i : Diagonal (a+b) := ⟨(r,s),h⟩
      have hi : i ≠ ⟨(a,b),rfl⟩ := fun e => ha (congrArg (fun z => z.val.1) e)
      have off := P202.DeRhamRing.externalCup_evaluation_offDiagonal (ZMod p) a b
        (P202.EilenbergZilber.externalProductData (ZMod p)) ((coRing p).ring _)
        u v i hi x y
      have cast_probe {m l : ℕ} (e : m=l) (z : Hm p (productSpace X Y) m)
          (t : H (ZMod p) (productSpace X Y) l) :
          probe z (inc p _ l t) = evalAt p _ l t (e ▸ z) := by subst l; exact probe_same z t
      rw [cast_probe h]
      exact off
  · rw [probe_other _ _ h]
    by_cases ha : r = a
    · rw [probe_other y v (by omega),mul_zero]
    · rw [probe_other x u ha,zero_mul]
end IndexGeometry.TOP05.OddProductTests
namespace IndexGeometry.TOP05.OddProductTests
attribute [local instance] cupGrading cupAlgebra

section ComparisonStar
open CategoryTheory HomologicalComplex OrdinarySpec OddPowerSpec
open ProductSpec P202Specs.CupProduct P202Specs.AlexanderWhitney
open P202Specs.RelativeSingularChains (Pair projection relativeMap projection_map)
open P202Specs.SingularChains (Simplex ordinaryNonnegativeIso)
open P202Specs.CohomologyPairs (ordinaryCochains)
open BocksteinSpec (back)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {p n m : ℕ} {U V : Pair.{0}} (e : ScalarSpec.Comparison.{0,0} (ZMod p))

def forgetClass (U : Pair.{0}) (m : ℕ) : Coh p U m →+ H (ZMod p) U.space m :=
  ((e.abs U.space).coh m).toAddMonoidHom.comp
    (back (projection sing U) (ZMod p) m).hom.toAddMonoidHom

def toStar (U : Pair.{0}) (m : ℕ) : Coh p U m →+ Star p U.space :=
  (inc p U.space m).comp (forgetClass e U m)

lemma toStar_cast (h : n=m) (x : Coh p U n) :
    toStar e U m (regrade h x) = toStar e U n x := by subst m; rfl

lemma forget_pull (f : U ⟶ V) (x : Coh p V m) :
    forgetClass e U m (hPull f (ZMod p) m x) =
    hPullback (ZMod p) f.map m (forgetClass e V m x) := by
  have h : projection sing U ≫ relativeMap sing f =
      sing.map f.map ≫ projection sing V := projection_map sing f
  have eq := congrArg (fun g => back g (ZMod p) (m : ℤ)) h
  simp only [back,op_comp,Functor.map_comp,homologyMap_comp] at eq
  have eq' := congrArg (fun k => k x) eq
  change back (projection sing U) (ZMod p) m (hPull f (ZMod p) m x) =
    back (sing.map f.map) (ZMod p) m (back (projection sing V) (ZMod p) m x) at eq'
  change (e.abs U.space).coh m (back (projection sing U) (ZMod p) m _) = _
  rw [eq']
  exact (e.space f.map m).2.2 _

lemma toStar_pull (f : U ⟶ V) (x : Coh p V m) :
    toStar e U m (hPull f (ZMod p) m x) =
    (coRing p).pullback f.map (toStar e V m x) := by
  unfold toStar
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,forget_pull,
    (coRing p).pullback_homogeneous]

lemma forget_repr (a : (RC U (ZMod p)).cycles (m : ℤ)) :
    ∃ z : (ordinaryCochains (ZMod p) (ZMod p) U.space).cycles (m : ℤ),
    (∀ s : Simplex U.space m, cocycleValue (ZMod p) U.space m z (Finsupp.single s 1) =
      rVal U (ZMod p) m a (Finsupp.single s 1)) ∧
    forgetClass e U m (rClass U (ZMod p) m a) =
      (ordinaryCochains (ZMod p) (ZMod p) U.space).homologyπ (m : ℤ) z := by
  let f := (contra (ZMod p)).map (projection sing U).op
  let b := cyclesMap f (m : ℤ) a
  obtain ⟨z,hz,hc⟩ := (e.abs U.space).cocycles m b
  refine ⟨z,?_,?_⟩
  · intro s
    let t := (ordinaryNonnegativeIso ℤ ℤ U.space m).inv (Finsupp.single s 1)
    have h := (e.abs U.space).pure m (_root_.IndexGeometry.TOP05.Chains.homCochains
      (sing.obj U.space) (ZMod p) |>.iCycles (m : ℤ) b) t 1
    erw [mul_one,← hz] at h
    unfold t at h
    rw [e.generator] at h
    have he := congrArg (fun k => k a) (cyclesMap_i f (m : ℤ))
    change (Chains.homCochains (sing.obj U.space) (ZMod p)).iCycles (m : ℤ) b =
      f.f (m : ℤ) ((RC U (ZMod p)).iCycles (m : ℤ) a) at he
    erw [he] at h
    exact h
  · have he := congrArg (fun k => k a) (homologyπ_naturality f (m : ℤ))
    exact (congrArg ((e.abs U.space).coh m) he).trans hc

lemma toStar_cup {c : Cups p U} (hc : IsCup c) (x : Coh p U m) (y : Coh p U n) :
    toStar e U (m+n) (c m n x y) = toStar e U m x * toStar e U n y := by
  obtain ⟨a,rfl⟩ := RelativeLaws.reps U (ZMod p) m x
  obtain ⟨b,rfl⟩ := RelativeLaws.reps U (ZMod p) n y
  obtain ⟨d,hd,ed⟩ := hc m n a b
  obtain ⟨a',ha,ea⟩ := forget_repr e a
  obtain ⟨b',hb,eb⟩ := forget_repr e b
  obtain ⟨d',hd',ed'⟩ := forget_repr e d
  obtain ⟨z,hz,ez⟩ := ((coRing p).ring U.space).represents m n a' b'
  have eq : z = d' := by
    apply P202.CupProduct.cocycleValue_injective
    apply (Finsupp.basisSingleOne : Module.Basis (Simplex U.space (m+n)) (ZMod p) _).ext
    intro s
    rw [Finsupp.coe_basisSingleOne,hd',hd,hz,P202.CupProduct.cup_single,ha,hb,
      RelativeLaws.cup_single]
    simp
  unfold toStar
  rw [← ed,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    ea,eb,ed',inc_mul,ez,eq]

end ComparisonStar
section Realization
open CategoryTheory P202Specs.SingularChains P202Specs.CohomologyPairs
open P202Specs.CupProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
variable {p n : ℕ}
abbrev singularCoh (p : ℕ) (n : ℕ) :=
  let k := ZMod p
  let F : SSet.{0} ⥤ ChainComplex (ModuleCat.{0} k) ℤ :=
    (SimplicialObject.whiskering _ _).obj (finsuppFunctor k k) ⋙
      AlgebraicTopology.alternatingFaceMapComplex _ ⋙
      (degreeEmbedding 0).extendFunctor _
  F.op ⋙ dualComplexFunctor k k (ComplexShape.down ℤ) ⋙
    HomologicalComplex.homologyFunctor _ _ (n : ℤ)

abbrev resolve (X : TopCat.{0}) := SSet.toTop.obj (TopCat.toSSet.obj X)

def restrictReal (p : ℕ) (X : TopCat.{0}) (n : ℕ) :
    H (ZMod p) (resolve X) n →ₗ[ZMod p] H (ZMod p) X n :=
  ((singularCoh p n).map (sSetTopAdj.unit.app (TopCat.toSSet.obj X)).op).hom

lemma restrictReal_pull (X : TopCat.{0}) (x : H (ZMod p) X n) :
    restrictReal p X n (hPullback (ZMod p) (sSetTopAdj.counit.app X) n x) = x := by
  let F := singularCoh p n
  have eq : F.map (TopCat.toSSet.map (sSetTopAdj.counit.app X)).op ≫
      F.map (sSetTopAdj.unit.app (TopCat.toSSet.obj X)).op = 𝟙 _ := by
    rw [← F.map_comp,← op_comp,sSetTopAdj.right_triangle_components]
    exact F.map_id _
  exact congrArg (fun g => g x) eq

def retractReal (p : ℕ) (X : TopCat.{0}) : Star p (resolve X) →+ Star p X :=
  DirectSum.toAddMonoid fun n =>
    (inc p X n).comp (restrictReal p X n).toAddMonoidHom

lemma retractReal_pull (X : TopCat.{0}) (x : Star p X) :
    retractReal p X ((coRing p).pullback (sSetTopAdj.counit.app X) x) = x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | of n x =>
    erw [(coRing p).pullback_homogeneous (sSetTopAdj.counit.app X) n x,retractReal,DirectSum.toAddMonoid_of]
    exact congrArg (inc p X n) (restrictReal_pull X x)
end Realization

section Primitive
open JointGeometry.Spectra.Specs CategoryTheory
open P202Specs.AlexanderWhitney
open P202Specs.RelativeSingularChains (Pair)
open ProductSpec OddPowerSpec UniversalHomologySpec EMRepresentSpec SmashSpec
open private openCell_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
variable {p n m : ℕ} {X : Pair.{0}} {ι : Family.{0}}
  {P : Powers.{0} p} {B : Beta.{0} p}
/-- A CW test object over an arbitrary based space, with underlying map
the singular counit. No product topology condition on CW complexes. -/
lemma cw_resolve (Z : TopCat.{0}) (z : Z) :
    ∃ W : BasedSpace.{0}, Nonempty (Spaces.basedCells W) ∧
      ∃ h : W.space = resolve Z, (h ▸ W.point : resolve Z) ∈
        (sSetTopAdj.counit.app Z) ⁻¹' ({z} : Set Z) := by
  let W := JointGeometry.EMSpaces.basedRealization
    (X := TopCat.toSSet.obj Z) (TopCat.toSSetObj₀Equiv.symm z)
  refine ⟨W.toBasedSpace,?_,rfl,?_⟩
  · obtain ⟨j,hj⟩ := W.pointCell
    exact ⟨JointGeometry.SpaceCofibers.cwStructure W,j,(openCell_eq W 0 j).symm ▸ hj⟩
  · exact KTheoryFoundations.Homotopy.SingularPathPullback.counit_vertex Z z

end Primitive

open JointGeometry.Spectra.Specs CategoryTheory
open P202Specs.AlexanderWhitney
open P202Specs.RelativeSingularChains (Pair relativeMap)
open ProductSpec OddPowerSpec UniversalHomologySpec SmashSpec OddProductTestsSpec OrdinarySpec
open scoped DirectSum
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 4000000
variable {p : ℕ} {B : Beta.{0} p} {U V : Pair.{0}} {c : Cups p V} {c' : Cups p U}

lemma pull_coord (hB : IsBeta B) (f : U ⟶ V) (hc : IsCup c) (hc' : IsCup c')
    (x : Coh p V 1) (u : ℕ) :
    hPull f (ZMod p) _ (coordClass c B x u) =
      coordClass c' B (hPull f (ZMod p) 1 x) u := by
  cases u with
  | zero => rfl
  | succ k =>
    obtain ⟨s,_,_,hf⟩ := hB
    have h : B U 1 (hPull f (ZMod p) 1 x) = hPull f (ZMod p) 2 (B V 1 x) :=
      Bockstein.natural (s := s) (relativeMap sing f) (hf _ 1) (hf _ 1) x
    rw [coordClass,coordClass,OddPower.pull_grade,OddCyclicDetector.iterate_pull f hc hc']
    rw [h]

lemma pull_tuple (hB : IsBeta B) (f : U ⟶ V) (hc : IsCup c) (hc' : IsCup c')
    (xs : ℕ → Coh p V 1) (b : List ℕ) :
    hPull f (ZMod p) _ (tupleClass c B xs b) =
      tupleClass c' B (fun i => hPull f (ZMod p) 1 (xs i)) b := by
  induction b generalizing xs with
  | nil => rw [tupleClass,tupleClass,map_zero]
  | cons u l ih =>
    cases l with
    | nil => rw [tupleClass,tupleClass,OddPower.pull_grade,pull_coord hB f hc hc']
    | cons v l =>
      erw [tupleClass,tupleClass,OddCyclicDetector.cup_pull f hc hc' (coordDeg u) (tupleDegree (v::l)),pull_coord hB f hc hc',ih]
      rfl

variable (e : ScalarSpec.Comparison.{0,0} (ZMod p))

lemma normalize_cycle [Fact p.Prime] (L : BasedSpace.{0}) {m : ℕ}
    (x : Coh p (pt L) m) (hx : x ≠ 0) :
    ∃ z : Hm p L.space m, probe z (toStar e (pt L) m x) = 1 := by
  let g := forgetClass e (pt L) m
  have hg : Function.Injective g :=
    ((e.abs L.space).coh m).injective.comp (EMLetters.inject_pr L m (ZMod p))
  let a := evalAt p L.space m
  have ha : Function.Injective a :=
    (P202.UniversalCoefficients.evaluation_bijective (ZMod p)
      (P202Specs.SingularChains.ordinaryComplex (ZMod p) (ZMod p) L.space) (m : ℤ)).1
  have hn : ∃ y, a (g x) y ≠ 0 := by
    by_contra! h
    apply hx
    apply hg
    apply ha
    rw [map_zero,map_zero]
    exact LinearMap.ext h
  obtain ⟨y,hy⟩ := hn
  refine ⟨(a (g x) y)⁻¹ • y,?_⟩
  unfold toStar
  rw [AddMonoidHom.comp_apply,probe_same,map_smul]
  exact inv_mul_cancel₀ hy

lemma factor_test [Fact p.Prime] (L : BasedSpace.{0}) (x : Coh p (pt L) 1)
    (hx : x ≠ 0) {d : Cups p (pt L)}
    (hpow : ∀ k, iterateCup d (B (pt L) 1 x) k ≠ 0) (u : ℕ) :
    ∃ z : Hm p L.space (coordDeg u), ∀ v,
      probe z (toStar e (pt L) _ (coordClass d B x v)) = if v = u then 1 else 0 := by
  have hn : coordClass d B x u ≠ 0 := by
    cases u with
    | zero => exact hx
    | succ k =>
      have aux {m n : ℕ} (h : m = n) (y : Coh p (pt L) m) (hy : y ≠ 0) :
          regrade h y ≠ 0 := by subst n; exact hy
      rw [coordClass]
      apply aux
      exact hpow k
  obtain ⟨z,hz⟩ := normalize_cycle e L _ hn
  refine ⟨z,fun v => ?_⟩
  by_cases hv : v = u
  · subst v
    rw [ite_eq_left rfl,hz]
  rw [ite_eq_right hv]
  exact probe_other z (forgetClass e (pt L) (coordDeg v) (coordClass d B x v)) (by unfold coordDeg; split_ifs <;> omega)

abbrev pairSpace (L T : BasedSpace.{0}) : BasedSpace.{0} :=
  ⟨productSpace L.space T.space,(L.point,T.point)⟩

def leftMap (L T : BasedSpace.{0}) : pt (pairSpace L T) ⟶ pt L :=
  pointed (X := pairSpace L T) (X' := L) ⟨(firstProjection L.space T.space).hom,rfl⟩

def rightMap (L T : BasedSpace.{0}) : pt (pairSpace L T) ⟶ pt T :=
  pointed (X := pairSpace L T) (X' := T) ⟨(secondProjection L.space T.space).hom,rfl⟩

lemma probe_product {L T : BasedSpace.{0}} {r s m n : ℕ}
    (z : Hm p L.space r) (w : Hm p T.space s)
    (x : Coh p (pt L) m) (y : Coh p (pt T) n)
    {a : Cups p (pt (pairSpace L T))} (ha : IsCup a) :
    probe (crossCycle z w)
      (toStar e (pt (pairSpace L T)) (m+n) (a m n (hPull (leftMap L T) (ZMod p) m x)
        (hPull (rightMap L T) (ZMod p) n y))) =
    probe z (toStar e (pt L) m x) * probe w (toStar e (pt T) n y) := by
  rw [toStar_cup e ha,toStar_pull,toStar_pull]
  exact probe_cross z w (forgetClass e (pt L) m x) (forgetClass e (pt T) n y)

lemma finite_test [Fact p.Prime] (hB : IsBeta B) (L : BasedSpace.{0})
    (x : Coh p (pt L) 1) (hx : x ≠ 0)
    (hpow : ∀ c : Cups p (pt L), IsCup c → ∀ k, iterateCup c (B (pt L) 1 x) k ≠ 0)
    (t : List ℕ) (ht : t ≠ []) :
    ∃ (T : BasedSpace.{0}) (xs : ℕ → Coh p (pt T) 1) (r : ℕ) (w : Hm p T.space r),
      ∀ a : Cups p (pt T), IsCup a → ∀ b : List ℕ, b.length = t.length →
      probe w (toStar e (pt T) (tupleDegree b) (tupleClass a B xs b)) = if b = t then 1 else 0 := by
  induction t with
  | nil => contradiction
  | cons u t ih =>
    have hd := OddPower.cups_spec p (pt L)
    obtain ⟨z,hz⟩ := factor_test e L x hx (hpow _ hd) u
    cases t with
    | nil =>
      refine ⟨L,fun _ => x,coordDeg u,z,?_⟩
      intro a ha b hb
      rw [OddPower.cup_unique ha hd]
      obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp hb
      rw [tupleClass,toStar_cast,hz]
      simp
    | cons i t =>
      obtain ⟨T,ys,s,w,hw⟩ := ih (by simp)
      let f := leftMap L T
      let g := rightMap L T
      let xs : ℕ → Coh p (pt (pairSpace L T)) 1
        | 0 => hPull f (ZMod p) 1 x
        | j+1 => hPull g (ZMod p) 1 (ys j)
      refine ⟨pairSpace L T,xs,coordDeg u + s,crossCycle z w,?_⟩
      intro a ha b hb
      obtain _ | ⟨v,_ | ⟨j,b⟩⟩ := b
      · simp at hb
      · simp at hb
      have hk := OddPower.cups_spec p (pt T)
      have h1 := pull_coord hB f hd ha x v
      have h2 := pull_tuple hB g hk ha ys (j::b)
      rw [tupleClass]
      change probe (crossCycle z w) (toStar e (pt (pairSpace L T)) (coordDeg v + tupleDegree (j::b))
        (a (coordDeg v) (tupleDegree (j::b)) (coordClass a B (hPull f (ZMod p) 1 x) v)
          (tupleClass a B (fun k => hPull g (ZMod p) 1 (ys k)) (j::b)))) = _
      rw [← h1,← h2,probe_product e (L := L) (T := T) z w _ _ ha,hz,hw _ hk _ (Nat.succ.inj hb)]
      by_cases h : v = u <;> simp [h]

theorem productTests : OddProductTestsSpec.productTests := by
  intro p hp ho P B _ hB t ht
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨L,x,hx,hpow⟩ := OddCyclicDetector.detector p hp ho B hB
  obtain ⟨e,_⟩ := ProductsCoefficients.scalarComparison.{0,0}
    OrdinaryProducts.comparison (ZMod p)
  obtain ⟨T,ys,r,w,hw⟩ := finite_test e hB L x hx hpow t ht
  obtain ⟨⟨U,u⟩,hcw,h,hu⟩ := cw_resolve T.space T.point
  change U = resolve T.space at h
  subst U
  change sSetTopAdj.counit.app T.space u = T.point at hu
  let W : BasedSpace := ⟨resolve T.space,u⟩
  let f : pt W ⟶ pt T := pointed (X := W) (X' := T) ⟨(sSetTopAdj.counit.app T.space).hom,hu⟩
  let φ := (probe w).comp ((retractReal p T.space).comp (DirectSum.toAddMonoid (toStar e (pt W))))
  refine ⟨W,hcw,fun j => hPull f (ZMod p) 1 (ys j),φ,?_⟩
  intro c hc b hb
  have hd := OddPower.cups_spec p (pt T)
  rw [← pull_tuple hB f hd hc]
  unfold φ
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,DirectSum.toAddMonoid_of,toStar_pull]
  exact (congrArg (probe w) (retractReal_pull T.space (toStar e (pt T) (tupleDegree b) (tupleClass (OddPower.cups p (pt T)) B ys b)))).trans (hw _ hd b hb)

end IndexGeometry.TOP05.OddProductTests
