import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDeRham
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DeRhamBridge
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Cohomology

noncomputable section
namespace JointTopology.Bundles.BDeRham
open Specs.Geo0702.Euler.DeRhamBridge
open Geo0702.Cohomology.Spec
open P202Specs.SingularChains P202Specs.CohomologyPairs P202Specs.CupProduct
open CategoryTheory HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
universe u

open Geo0702.Euler.DeRhamBridge in
theorem comparisonLaws : BDeRhamSpec.comparisonLaws.{u} :=
  ⟨integrationComparison, naturality, gradedComparison, wedgeCup⟩

theorem frontBack : BDeRhamSpec.frontBack.{u} :=
  fun X => (singularRing X).represents

theorem constants : BDeRhamSpec.constants.{u} := by
  intro n k M _ S P hP
  let U := singularRing (TopCat.of M)
  let _ := U.gradedRing
  obtain ⟨a,ha,hu⟩ := U.unit_represents
  refine ⟨a,ha,fun r => ?_⟩
  have h := P202.DeRhamRing.comparison_unit S (calculus S) P hP U (comparisonValue S)
    (Geo0702.Euler.DeRhamBridge.integrationComparison S)
  rw [map_smul]
  exact congrArg (fun z : H ℝ (TopCat.of M) 0 => r • z) (h.trans hu)

-- Compare cycles before and after forgetting scalars in the universe of X.
-- The fibre computation in Geo0702.FibreGenerator uses small modules only.
private lemma forgetπ {R : Type} [CommRing R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (asAb R K).homologyπ n ≫ (homologyAbIso R K n).hom =
      ((K.sc n).mapCyclesIso (forget₂ _ Ab)).hom ≫ (forget₂ _ Ab).map (K.homologyπ n) := by
  let D := K.sc n
  let V := forget₂ (ModuleCat.{u} R) Ab
  let h := D.leftHomologyData
  change (D.map V).homologyπ ≫ (D.mapHomologyIso V).hom =
    (D.mapCyclesIso V).hom ≫ V.map D.homologyπ
  rw [h.mapHomologyIso_eq V, h.mapCyclesIso_eq V]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    (h.map V).homologyπ_comp_homologyIso_hom_assoc, ← V.map_comp]
  rw [← h.π_comp_homologyIso_inv]
  rfl

variable {R : Type} [CommRing R] (g : R →+* ℝ)
  (F : CoefficientMaps.{0,u} g.toAddMonoidHom) (X : TopCat.{u})

private lemma realRep (p : ℕ) (a : (ordinaryCochains R R X).cycles (p : ℤ)) :
    ∃ b : (ordinaryCochains ℝ ℝ X).cycles (p : ℤ),
      absoluteCoefficientMap g.toAddMonoidHom F X p
        ((ordinaryCochains R R X).homologyπ (p : ℤ) a) =
        (ordinaryCochains ℝ ℝ X).homologyπ (p : ℤ) b ∧
      ∀ s, cocycleValue ℝ X p b (Finsupp.single s 1) =
        g (cocycleValue R X p a (Finsupp.single s 1)) := by
  let K := ordinaryCochains R R X
  let L := ordinaryCochains ℝ ℝ X
  let n : ℤ := p
  let A := (K.sc n).mapCyclesIso (forget₂ (ModuleCat.{u} R) Ab)
  let B := (L.sc n).mapCyclesIso (forget₂ (ModuleCat.{u} ℝ) Ab)
  let x := A.inv a
  let y := cyclesMap (F.absolute X) n x
  have ax : A.hom x = a := Iso.inv_hom_id_apply A a
  refine ⟨B.hom y, ?_, ?_⟩
  · have e := congrArg (fun f => f x) (forgetπ K n)
    change (homologyAbIso R K n).hom ((asAb R K).homologyπ n x) = K.homologyπ n (A.hom x) at e
    rw [ax] at e
    change (homologyAbIso ℝ L n).hom
      (homologyMap (F.absolute X) n ((homologyAbIso R K n).inv (K.homologyπ n a))) =
      L.homologyπ n (B.hom y)
    rw [← e, Iso.hom_inv_id_apply]
    exact (congrArg (fun f => (homologyAbIso ℝ L n).hom (f x))
      (homologyπ_naturality (F.absolute X) n)).trans
        (congrArg (fun f => f y) (forgetπ L n))
  · intro s
    have e : L.iCycles n (B.hom y) = (F.absolute X).f n (K.iCycles n a) := by
      have h : K.iCycles n (A.hom x) = (asAb R K).iCycles n x :=
        congrArg (fun f => f x) ((K.sc n).mapCyclesIso_hom_iCycles (forget₂ (ModuleCat R) Ab))
      rw [ax] at h
      rw [h]
      exact (congrArg (fun f => f y)
        ((L.sc n).mapCyclesIso_hom_iCycles (forget₂ (ModuleCat ℝ) Ab))).trans
          (congrArg (fun f => f x) (cyclesMap_i (F.absolute X) n))
    exact (congrArg (fun z => simplexValue (R := ℝ) X p z s) e).trans
      (F.absolute_value X p _ s)

open P202Specs.AlexanderWhitney
open P202.CupProduct (classMap_surjective cocycleValue_injective cup_single)

theorem realCoefficients : BDeRhamSpec.realCoefficients.{u} := by
  refine ⟨Geo0702.Cohomology.coefficientChange, ?_⟩
  intro R _ g F X U
  let V := singularRing X
  let _ := U.gradedRing
  let _ := V.gradedRing
  dsimp only
  constructor
  · obtain ⟨a, ha, ea⟩ := U.unit_represents
    obtain ⟨b, hb, eb⟩ := V.unit_represents
    obtain ⟨c, ec, hc⟩ := realRep g F X 0 a
    have h : c = b := by
      apply cocycleValue_injective ℝ X 0
      rw [hb]
      apply (Finsupp.basisSingleOne : Module.Basis _ ℝ (Chains ℝ X 0)).ext
      intro s
      simp only [Finsupp.coe_basisSingleOne, hc, ha, oneCochain,
        P202.SingularChains.augmentationLinear_single, map_one]
    subst c
    rw [ea, eb]
    exact ec
  · intro p q x y
    obtain ⟨a, rfl⟩ := classMap_surjective R X p x
    obtain ⟨b, rfl⟩ := classMap_surjective R X q y
    obtain ⟨c,hc,ec⟩ := U.represents p q a b
    obtain ⟨a',ea,ha⟩ := realRep g F X p a
    obtain ⟨b',eb,hb⟩ := realRep g F X q b
    obtain ⟨c',ec',hc'⟩ := realRep g F X (p+q) c
    obtain ⟨d,hd,ed⟩ := V.represents p q a' b'
    have h : c' = d := by
      apply cocycleValue_injective ℝ X (p+q)
      rw [hd]
      apply (Finsupp.basisSingleOne : Module.Basis _ ℝ (Chains ℝ X (p+q))).ext
      intro s
      simp only [Finsupp.coe_basisSingleOne, hc', hc, cup_single, one_mul, ha, hb, map_mul]
    subst d
    let e := absoluteCoefficientMap g.toAddMonoidHom F X
    exact (congrArg (e ((p+q : ℕ) : ℤ)) ec).trans
      (ec'.trans (ed.symm.trans (congrArg₂ (fun i j => V.product p q i j) ea.symm eb.symm)))

end JointTopology.Bundles.BDeRham
