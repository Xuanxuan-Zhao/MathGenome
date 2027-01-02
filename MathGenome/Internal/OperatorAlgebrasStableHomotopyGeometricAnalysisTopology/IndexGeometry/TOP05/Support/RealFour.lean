import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.BasicFundamentalGroups
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealFour
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealProjective
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LineClasses
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BBockstein
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory P202Specs.SpheresDisks P202Specs.RealProjectiveHomology
open P202Specs.RealProjectiveRing P202Specs.CupProduct
open JointTopology.Bundles LineSpaces P202.Cellular
open Geo0702.Bockstein.Spec (Cochains doubling moduloTwo)
open Geo0702.Cohomology.Spec
open P202Specs.SingularChains P202Specs.UniversalCoefficientsCohomology
open P202.UniversalCoefficientsCohomology HomologicalComplex
open private coefficientMap sequenceShortExact coefficientSequence cyclesAbIso
  cyclesAbIso_π_inv cyclesAbIso_i_inv cyclesAbIso_π_apply cyclesAbIso_i_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Bockstein
open private double_cochains from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BBockstein
namespace IndexGeometry.TOP05.RealFour
open RealFourSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

abbrev K := ordinaryComplex ℤ ℤ X
abbrev M (n : ℕ) := K.homology (n : ℤ)

lemma hzero : Nonempty (M 0 ≃ₗ[ℤ] ℤ) :=
  (P202.Homology.RealProjectiveHomology.integralHomology 4 0).1 (.inl rfl)

lemma vanish (n : ℕ) (hn : n ≠ 0) (h1 : n ≠ 1) (h3 : n ≠ 3) : Subsingleton (M n) := by
  apply ModuleCat.subsingleton_of_isZero
  apply (P202.Homology.RealProjectiveHomology.integralHomology 4 n).2.2
  unfold Odd
  omega

lemma torsion (n : ℕ) (hn : n ≠ 0) (x : M n) : x + x = 0 := by
  by_cases h : n = 1 ∨ n = 3
  · obtain ⟨e⟩ := (P202.Homology.RealProjectiveHomology.integralHomology 4 n).2.1
      (by rcases h with rfl | rfl <;> norm_num)
    apply e.injective
    rw [map_add, map_zero, ← two_mul]
    exact (congrArg (fun t : F => t * e x) (show (2 : F) = 0 by decide)).trans (zero_mul _)
  · exact (vanish n hn (by omega) (by omega)).elim _ _

/-- Additivity in the first argument transfers the exponent bound to Ext. -/
lemma extKilled (n : ℕ) (hn : n ≠ 0) (x : actualExt ℤ ℤ K n) : x + x = 0 := by
  let E := AlgebraicExt.extMaps.{0,0,0} (R := ℤ) 1
  let P := AlgebraicExt.resolutionFamily ℤ (M n)
  let B := ModuleCat.of ℤ ℤ
  have hh : 𝟙 (M n) + 𝟙 (M n) = 0 := by
    ext y
    exact torsion n hn y
  have z := E.add_first P P 0 0 (𝟙 B)
  rw [zero_add] at z
  have hz := add_left_cancel ((add_zero _).trans z)
  have a := E.add_first P P (𝟙 _) (𝟙 _) (𝟙 B)
  rw [hh, E.id, ← hz] at a
  exact (LinearMap.congr_fun a x).symm

lemma edgeOnto (n : ℕ) :
    ∃ α : actualExt ℤ ℤ K n →+ H ℤ X (n+1), Function.Surjective α := by
  obtain ⟨α,_,_,he,_⟩ := split_exact_positive ℤ ℤ K (ordinary_zero ℤ X) (ordinary_free ℤ X) n
  refine ⟨α.toAddMonoidHom, fun y => (he y).mp ?_⟩
  ext x
  let f := evaluation ℤ ℤ K ((n+1 : ℕ) : ℤ) y
  have h := congrArg f (torsion (n+1) (by omega) x)
  rw [map_add,map_zero] at h
  change f x = 0
  omega

lemma vanishH (n : ℕ) (h2 : n ≠ 2) (h4 : n ≠ 4) (hn : n ≠ 0) :
    Subsingleton (H ℤ X n) := by
  cases n with
  | zero => contradiction
  | succ n =>
    haveI : Module.Free ℤ (M n) := by
      by_cases h : n = 0
      · subst n
        exact Module.Free.of_equiv (Classical.choice hzero).symm
      · letI := vanish n h (by omega) (by omega)
        exact Module.Free.of_subsingleton _ _
    haveI : Subsingleton (actualExt ℤ ℤ K n) :=
      P103.Ch11.VanishingAndFlatness.ext_projective ℤ (M n) ℤ Module.Projective.of_free
        (AlgebraicExt.resolutionFamily ℤ (M n)).val
        (AlgebraicExt.resolutionFamily ℤ (M n)).property 0
    obtain ⟨_,h⟩ := edgeOnto n
    exact h.subsingleton

lemma killH (n : ℕ) (hn : n ≠ 0) (y : H ℤ X (n+1)) : y + y = 0 := by
  obtain ⟨α,h⟩ := edgeOnto n
  obtain ⟨x,rfl⟩ := h y
  rw [← map_add, extKilled n hn, map_zero]

open P202.Cohomology.RealProjectiveRing
abbrev red := absoluteCoefficientMap moduloTwo (Geo0702.Cohomology.coefficientMaps moduloTwo) X
abbrev eAb (R : Type) [CommRing R] (n : ℤ) := homologyAbIso R (Cochains R X) n
abbrev gAb (n : ℤ) := homologyMap (coefficientMap moduloTwo X) n

lemma redBij (n : ℕ) (hn : n = 2 ∨ n = 4) : Function.Bijective (red n) := by
  have rho (x : H ℤ X n) : red n x = (eAb F n).hom (gAb n ((eAb ℤ n).inv x)) := rfl
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have h := (ShortComplex.ab_exact_iff_function_exact _).mp
      ((sequenceShortExact X).homology_exact₂ n)
    change Function.Exact (homologyMap (coefficientMap doubling X) (n : ℤ)) (gAb n) at h
    rw [double_cochains, homologyMap_add, homologyMap_id] at h
    have hg : gAb n ((eAb ℤ n).inv a) = 0 := by
      apply (AddCommGrpCat.mono_iff_injective (eAb F n).hom).mp inferInstance
      rw [map_zero, ← rho, ha]
    obtain ⟨x,hx⟩ := (h _).mp hg
    change x + x = (eAb ℤ n).inv a at hx
    rw [← Iso.inv_hom_id_apply (eAb ℤ n) a, ← hx, map_add]
    rcases hn with rfl | rfl
    · exact killH 1 (by decide) _
    · exact killH 3 (by decide) _
  · intro y
    have h := (ShortComplex.ab_exact_iff _).mp
      ((sequenceShortExact X).homology_exact₃ n (n+1 : ℕ) (by simp))
    obtain ⟨x,hx⟩ := h ((eAb F n).inv y) (by
      apply (AddCommGrpCat.mono_iff_injective (eAb ℤ (n+1 : ℕ)).hom).mp inferInstance
      exact (vanishH (n+1) (by omega) (by omega) (by omega)).elim _ _)
    change gAb n x = _ at hx
    exact ⟨(eAb ℤ n).hom x, by rw [rho, Iso.hom_inv_id_apply,hx,Iso.inv_hom_id_apply]⟩

lemma evenGroup (n : ℕ) (hn : n = 2 ∨ n = 4) : Nonempty (H ℤ X n ≃+ F) := by
  obtain ⟨e⟩ := cohomologyGroups 4 n (by omega)
  exact ⟨(AddEquiv.ofBijective (red n) (redBij n hn)).trans e.toAddEquiv⟩

theorem integral : RealFourSpec.integral := by
  refine ⟨?_,evenGroup 2 (.inl rfl),evenGroup 4 (.inr rfl),(fun n hn h2 h4 => vanishH n h2 h4 hn),
    fun n hn => ModuleCat.subsingleton_of_isZero ((P202.CohomologyPairs.negative ℤ ℤ).1 X n hn).2⟩
  obtain ⟨e⟩ := hzero
  let d := LinearEquiv.ofBijective _ ((topological_zero ℤ ℤ).1 X)
  exact ⟨(d.trans ((e.arrowCongr (LinearEquiv.refl ℤ ℤ)).trans
    (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ))).toAddEquiv⟩

open Grass Frames

def complexUnit (x : sphere 4) : Projective.Sphere ℂ 4 :=
  ⟨WithLp.toLp 2 (fun i => (x.val i : ℂ)), by
    have h := x.property
    simp only [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, WithLp.ofLp_toLp,
      Complex.norm_real] at h ⊢
    exact h⟩

lemma complexUnit_cont : Continuous complexUnit := by
  apply Continuous.subtype_mk
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℂ)).comp (continuous_pi fun i => Complex.continuous_ofReal.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) i).comp (show Continuous (fun x : sphere 4 => x.val) from continuous_subtype_val)))

def frame4 (x : sphere 4) : Stiefel ℂ 1 ⊤ := extend le_top (Projective.frame (complexUnit x))

lemma frame4_cont : Continuous frame4 :=
  (show Continuous (extend (𝕜 := ℂ) (r := 1) (s := ↑(5 : ℕ)) le_top) from continuous_iSup_rng (i := 5) continuous_coinduced_rng).comp
    (Projective.frame_cont.comp complexUnit_cont)

def signFlip : isometryGroup ℂ 1 :=
  ⟨LinearEquiv.neg ℂ, by
    intro v w
    simp [pairing]⟩

lemma frame4_flip (x : sphere 4) : frame4 (antipodal 4 x) = Grass.right (frame4 x) signFlip := by
  suffices h : (frame4 (antipodal 4 x)).eval = (Grass.right (frame4 x) signFlip).eval by
    exact (show ∀ a b : Stiefel ℂ 1 ⊤, a.eval = b.eval → a = b from by rintro ⟨a,_,_⟩ ⟨b,_,_⟩ h; cases h; rfl) _ _ h
  apply LinearMap.ext; intro u; funext j
  change u 0 * Projective.pad (n := 4) (fun i => ((-x.val) i : ℂ)) j =
    (-u 0) * Projective.pad (n := 4) (fun i => (x.val i : ℂ)) j
  simp [Projective.pad]

lemma spanFlip (x : sphere 4) : spanMap (frame4 (antipodal 4 x)) = spanMap (frame4 x) := by
  rw [frame4_flip]
  have eq : (Grass.right (frame4 x) signFlip).eval = (frame4 x).eval.comp signFlip.val.toLinearMap := rfl
  unfold spanMap
  simp only [eq, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

def classify4 : C(Space 4, Infinite ℂ) where
  toFun := Quotient.lift (fun x => spanMap (frame4 x)) (by
    intro x y h
    rcases h with h|h
    · rw [Subtype.ext h]
    · exact (congrArg (fun t => spanMap (frame4 t)) (show x = antipodal 4 y from
        Subtype.ext h)).trans (spanFlip y))
  continuous_toFun := by
    apply continuous_quot_lift
    exact (show Continuous (extendPlane (𝕜 := ℂ) (r := 1) (s := ↑(5 : ℕ)) le_top) from continuous_iSup_rng (i := 5) continuous_coinduced_rng).comp
      (Projective.unitLine_continuous.comp complexUnit_cont)

lemma span4 : ComplexSpan classify4 := fun x => Projective.unitLine_span (complexUnit x)

/-- A logarithm exists on the simply connected sphere. Its antipodal difference
    lifts the constant −1 and so is constant, yet changes sign. -/
lemma noOdd (g : sphere 4 → ℂ) (hg : Continuous g) (hn : ∀ x, g x ≠ 0)
    (ho : ∀ x, g (antipodal 4 x) = -g x) : False := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
  haveI : LocallyPathConnectedSpace (sphere 4) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) (sphere 4)
  haveI : SimplyConnectedSpace (sphere 4) := (P202.Topology.spheresSimplyConnected 4 (by decide)).2
  let p := Classical.arbitrary (sphere 4)
  obtain ⟨l,⟨_,hl⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨g,hg⟩ : C(sphere 4, ℂ)) (a₀ := p) (Complex.exp_log (hn p)) hn
  let d : C(sphere 4, ℂ) := l.comp (antipodal 4).hom - l
  have ed (x) : Complex.exp (d x) = -1 := by
    change Complex.exp (l (antipodal 4 x) - l x) = _
    have e (y) : Complex.exp (l y) = g y := congrFun hl y
    rw [Complex.exp_sub,e,e,ho,neg_div,div_self (hn x)]
  have u := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (ContinuousMap.const (sphere 4) (-1 : ℂ)) (a₀ := p) (ed p) (fun _ => neg_ne_zero.mpr one_ne_zero)
  have c : d = ContinuousMap.const _ (d p) := u.unique ⟨rfl,funext ed⟩ ⟨rfl,funext fun _ => ed p⟩
  have e : d (antipodal 4 p) = d p := DFunLike.congr_fun c _
  change l (antipodal 4 (antipodal 4 p)) - l (antipodal 4 p) = l (antipodal 4 p) - l p at e
  rw [show antipodal 4 (antipodal 4 p) = p from Subtype.ext (neg_neg _)] at e
  have z : d p = 0 := by
    change l (antipodal 4 p) - l p = 0
    linear_combination -e / 2
  have := ed p
  rw [z,Complex.exp_zero] at this
  norm_num at this

open Bundle

/-- A trivialization would send the tautological vector on the double cover
    to a nowhere vanishing odd complex function. -/
lemma nontrivialLine (T : JointTopology.VBundle ℂ (Infinite ℂ)) (ht : LineClass.Taut T)
    (i : (T.pullback classify4).Iso (JointTopology.VBundle.scalar ℂ (Space 4))) : False := by
  obtain ⟨P,hp,ha,m,⟨L⟩⟩ := ht
  let q := quotientMap 4
  let V := T.pullback classify4
  have lin (x : sphere 4) := L.linear (classify4 (q x)) (frame4 x) (by rw [hp]; rfl)
  choose a ea _ using lin
  let b (x : sphere 4) (u : Std ℂ 1) : V.Total := ⟨q x, a x u⟩
  let emb : V.Total → Space 4 × T.Total := pullbackTotalSpaceEmbedding (classify4 : Space 4 → _)
  have eb (x u) : emb (b x u) = (q x, L.ev (frame4 x) u) := by rw [ea]; rfl
  let v : Std ℂ 1 := fun _ => 1
  have cb : Continuous (fun x => b x v) := by
    apply (inducing_pullbackTotalSpaceEmbedding T.F T.E classify4).continuous_iff.mpr
    change Continuous (fun x => emb (b x v))
    simp only [eb]
    exact q.hom.continuous.prodMk (L.cont.comp (frame4_cont.prodMk continuous_const))
  have inj : Function.Injective emb := by
    rintro ⟨x,u⟩ ⟨y,w⟩ h
    have e : x = y := congrArg Prod.fst h
    subst y
    have t : (⟨classify4 x,u⟩ : T.Total) = ⟨classify4 x,w⟩ := congrArg Prod.snd h
    have h' : u = w := by simpa using t
    rw [h']
  let scalar (z : V.Total) : ℂ := i.equiv z.1 z.2
  refine noOdd (fun x => scalar (b x v)) ?_ ?_ ?_
  · exact continuous_snd.comp ((Trivial.homeomorphProd (Space 4) ℂ).continuous.comp
      (i.continuous.comp cb))
  · intro x
    exact (map_ne_zero_iff _ (i.equiv (q x)).injective).mpr
      ((map_ne_zero_iff _ (a x).injective).mpr (by intro h; simpa [v] using congrFun h 0))
  · intro x
    have e : b (antipodal 4 x) v = b x (-v) := by
      apply inj
      rw [eb,eb,frame4_flip,← ha,L.act]
      exact Prod.ext (Quotient.sound (Or.inr rfl)) rfl
    rw [e]
    change i.equiv (q x) (a x (-v)) = -i.equiv (q x) (a x v)
    rw [map_neg,map_neg]

lemma chernNe [CWStructure (Space 4)] {a : LineClass.H ℤ 2 (Infinite ℂ)}
    {c : LineClass.Classifier ℂ ℤ 2} (hc : LineClass.Classifies a c)
    (T : JointTopology.VBundle ℂ (Infinite ℂ)) (ht : LineClass.Taut T) (h : T.rank = 1) :
    c (T.pullback classify4) h ≠ 0 := by
  letI : Nonempty (Space 4) := ⟨coordinatePoint 4⟩
  intro he
  obtain ⟨i⟩ := ((hc.2.2 (T.pullback classify4) h).1 (JointTopology.VBundle.scalar ℂ (Space 4))
    LineClass.scalarRank).mp (he.trans (LineClass.scalarZero hc).symm)
  exact nontrivialLine T ht i

abbrev rc (n : ℕ) (a : (Cochains ℤ X).cycles n) :=
  (cyclesAbIso F X n).hom (cyclesMap (coefficientMap moduloTwo X) n ((cyclesAbIso ℤ X n).inv a))

lemma rc_class (n : ℕ) (a : (Cochains ℤ X).cycles n) :
    red n ((Cochains ℤ X).homologyπ n a) = (Cochains F X).homologyπ n (rc n a) := by
  let f := coefficientMap moduloTwo X
  change (homologyAbIso F (Cochains F X) n).hom
    (homologyMap f n ((homologyAbIso ℤ (Cochains ℤ X) n).inv _)) = _
  rw [cyclesAbIso_π_inv, ← cyclesAbIso_π_apply]
  exact congrArg (fun u => (eAb F n).hom (u ((cyclesAbIso ℤ X n).inv a)))
    (homologyπ_naturality f (n : ℤ))

lemma rc_val (n : ℕ) (a : (Cochains ℤ X).cycles n) (t : Simplex X n) :
    cocycleValue F X n (rc n a) (Finsupp.single t 1) =
      (cocycleValue ℤ X n a (Finsupp.single t 1) : F) := by
  let f := coefficientMap moduloTwo X
  have e : (Cochains F X).iCycles n (rc n a) = f.f n ((Cochains ℤ X).iCycles n a) := by
    unfold rc
    rw [cyclesAbIso_i_apply]
    have h := congrArg (fun k => k ((cyclesAbIso ℤ X n).inv a)) (cyclesMap_i f (n : ℤ))
    exact h.trans (congrArg (fun u => f.f n u) (cyclesAbIso_i_inv a))
  unfold cocycleValue
  rw [e]
  exact (Geo0702.Cohomology.coefficientMaps moduloTwo).absolute_value X n _ t

/-- Simplex-wise reduction commutes with the Alexander–Whitney product. -/
lemma red_square (A : CohomologyRing ℤ X) (B : CohomologyRing F X) (u : H ℤ X 2) :
    red 4 (A.product 2 2 u u) = B.product 2 2 (red 2 u) (red 2 u) := by
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective ((Cochains ℤ X).homologyπ 2)).mp inferInstance u
  obtain ⟨b,hb,eb⟩ := A.represents 2 2 a a
  obtain ⟨c,hc,ec⟩ := B.represents 2 2 (rc 2 a) (rc 2 a)
  erw [eb,rc_class (2+2),rc_class 2,ec]
  congr 1
  apply P202.CupProduct.cocycleValue_injective F X (2+2)
  apply Finsupp.lhom_ext'
  intro t
  apply LinearMap.ext_ring
  change cocycleValue F X (2+2) (rc (2+2) b) (Finsupp.single t 1) =
    cocycleValue F X (2+2) c (Finsupp.single t 1)
  rw [rc_val,hb,hc,P202.CupProduct.cup_single,P202.CupProduct.cup_single,rc_val,rc_val]
  simp

lemma power_square (B : CohomologyRing F X) (x : H F X 1) :
    B.product 2 2 (cupPower B x 2) (cupPower B x 2) = cupPower B x 4 := by
  letI := B.gradedRing
  apply (show Function.Injective (DirectSum.of (H F X) (2+2)) from DirectSum.of_injective _)
  erw [← B.product_eq, ← DirectSum.of_mul_of, ← cupPower_homogeneous,
    ← cupPower_homogeneous, ← pow_add]

abbrev connecting := ((eAb F 1).inv ≫ (sequenceShortExact X).δ 1 2 (by decide) ≫
  (eAb ℤ 2).hom).hom

lemma connecting_ne (x : H F X 1) (hx : x ≠ 0) : connecting x ≠ 0 := by
  intro he
  have h := (ShortComplex.ab_exact_iff _).mp
    ((sequenceShortExact X).homology_exact₃ 1 2 (by decide))
  obtain ⟨a,ha⟩ := h ((eAb F 1).inv x) (by
    apply (AddCommGrpCat.mono_iff_injective (eAb ℤ 2).hom).mp inferInstance
    rw [map_zero]
    exact he)
  have az : a = 0 := by
    apply (AddCommGrpCat.mono_iff_injective (eAb ℤ 1).hom).mp inferInstance
    exact (vanishH 1 (by decide) (by decide) (by decide)).elim _ _
  apply hx
  apply (AddCommGrpCat.mono_iff_injective (eAb F 1).inv).mp inferInstance
  rw [← ha,az,map_zero,map_zero]

lemma uniqueTwo (a b : H ℤ X 2) (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by
  have i := (redBij 2 (.inl rfl)).1
  exact i (nonzeroCohomologyClassUnique 4 2 (by decide) _ _
    ((map_ne_zero_iff _ i).mpr ha) ((map_ne_zero_iff _ i).mpr hb))

theorem calculation : RealFourSpec.calculation := by
  obtain ⟨v,_,hd,hv⟩ := RealProjective.universalClass
  let x := hPullback F (RealProjectiveSpec.inclusion 4) 1 v
  have hx : x ≠ 0 := hv 4 (by decide)
  have hδ := connecting_ne x hx
  refine ⟨Geo0702.Cohomology.coefficientMaps doubling, Geo0702.Cohomology.coefficientMaps moduloTwo,
    (coefficientSequence X).zero, sequenceShortExact X, classify4,x,span4,hd 4,hx,
    (redBij 2 (.inl rfl)).1,?_,?_⟩
  · intro y
    by_cases h : y = 0
    · exact ⟨0,(zero_smul _ _).trans h.symm⟩
    · exact ⟨1,(one_smul ℤ (connecting x)).trans (uniqueTwo _ _ hδ h)⟩
  intro _ a c hc T ht hT
  let u := c (T.pullback classify4) hT
  have hu : u ≠ 0 := chernNe hc T ht hT
  refine ⟨uniqueTwo _ _ hu hδ,?_⟩
  intro A B
  obtain ⟨P,hP⟩ := RealProjective.finiteRing B 4 x (fun _ => hx)
  have pn (k : ℕ) (hk : k ≤ 4) : cupPower (B.ring X) x k ≠ 0 := by
    rw [← hP]
    intro he
    apply (one_ne_zero : (1 : F) ≠ 0)
    apply (P.generators k hk).1
    simp [he]
  have e : red 2 u = cupPower (B.ring X) x 2 :=
    nonzeroCohomologyClassUnique 4 2 (by decide) _ _
      ((map_ne_zero_iff _ (redBij 2 (.inl rfl)).1).mpr hu) (pn _ (by decide))
  have sq : red 4 ((A.ring X).product 2 2 u u) = cupPower (B.ring X) x 4 := by
    rw [red_square _ (B.ring X),e,power_square]
  refine ⟨e,sq,pn _ (by decide),?_⟩
  intro z
  apply pn 4 (by decide)
  rw [← sq,z,map_zero]

end IndexGeometry.TOP05.RealFour
