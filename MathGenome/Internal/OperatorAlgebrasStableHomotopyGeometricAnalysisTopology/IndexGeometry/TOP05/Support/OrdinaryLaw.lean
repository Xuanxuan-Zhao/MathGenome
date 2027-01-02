import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrdinaryLaw
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_12
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Coordinate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_11
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_4

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs JointTopology JointTopology.Bundles
namespace IndexGeometry.TOP05.OrdinaryLaw
open Cohomology OrientationSpec CoordinateSpec TensorSpec P202.Cellular
open IndexGeometry.TOP05.Multiplicative (RingData Test)
open LineSpaces LineClass ExactSpec OrdinaryLawSpec
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000

section Reduction
open P202Specs.RelativeSingularChains OrdinarySpec SmashSpec
open HomologicalComplex Opposite

abbrev F := contra.{0,0} ℤ ⋙ HomologicalComplex.homologyFunctor _ _ (2 : ℤ)
abbrev forget₂ (X : BasedSpace.{0}) :=
  F.map (P202Specs.RelativeSingularChains.projection sing (pt X)).op

/-- Splitting off the basepoint gives a chain retraction. Its complementary
projection factors through a point and vanishes in degree two. -/
lemma forget_bij (hz : Subsingleton (H ℤ 2 (PUnit : Type))) (X : BasedSpace.{0}) :
    Function.Bijective (forget₂ X) := by
  let B := pt X
  let π := P202Specs.RelativeSingularChains.projection sing B
  let i := inclusion sing B
  let j : X.space ⟶ B.sub := TopCat.ofHom (ContinuousMap.const _ ⟨X.point,rfl⟩)
  let k := sing.map j
  have e : i ≫ k = 𝟙 _ := by
    change sing.map B.inclusion ≫ sing.map j = _
    rw [← Functor.map_comp, show B.inclusion ≫ j = 𝟙 _ by
      ext x
      exact (show X.point = x.val from Eq.symm x.property), CategoryTheory.Functor.map_id]
  have z : i ≫ (𝟙 _ - k ≫ i) = 0 := by rw [Preadditive.comp_sub,Category.comp_id,← Category.assoc,e,Category.id_comp,sub_self]
  let l := cokernel.desc i _ z
  have q : π ≫ l = 𝟙 _ - k ≫ i := cokernel.π_desc _ _ _
  have g : i ≫ π = 0 := cokernel.condition _
  have r : l ≫ π = 𝟙 _ := by
    apply (cancel_epi π).mp
    rw [← Category.assoc,q,Preadditive.sub_comp,Category.assoc,g,comp_zero,sub_zero,Category.id_comp,Category.comp_id]
  have a : F.map π.op ≫ F.map l.op = 𝟙 _ := by
    rw [← Functor.map_comp,← op_comp,r,op_id,CategoryTheory.Functor.map_id]
  have b : F.map l.op ≫ F.map π.op = 𝟙 _ := by
    let U := TopCat.of (PUnit : Type)
    let t : B.space ⟶ U := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
    let w : U ⟶ B.sub := TopCat.ofHom (ContinuousMap.const _ ⟨X.point,rfl⟩)
    have hk : k = sing.map t ≫ sing.map w := (sing.map_comp t w)
    have hw : F.map (sing.map w).op = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact hz.elim _ _
    rw [← Functor.map_comp,← op_comp,q,op_sub,Functor.map_sub,op_id,CategoryTheory.Functor.map_id,
      hk,op_comp,op_comp,Functor.map_comp,Functor.map_comp,hw,zero_comp,comp_zero,sub_zero]
  exact Function.bijective_iff_has_inverse.mpr ⟨fun x => F.map l.op x,
    fun x => ConcreteCategory.congr_hom a x, fun x => ConcreteCategory.congr_hom b x⟩

lemma forget_nat {X Y : BasedSpace.{0}} (f : BasedMap X Y) (a : F.obj (op (red Y))) :
    forget₂ X (F.map (push f).op a) = pull f.hom (forget₂ Y a) := by
  have e := projection_map sing (pointed f)
  have t : F.map (push f).op ≫ forget₂ X =
      forget₂ Y ≫ F.map (sing.map (TopCat.ofHom f.hom)).op := by
    unfold forget₂
    rw [← F.map_comp,← F.map_comp,← op_comp,← op_comp]
    exact congrArg (fun u => F.map (Quiver.Hom.op u)) e
  exact ConcreteCategory.congr_hom t a

variable {h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB ℤ)} {E : Theory.{0}}
lemma comparison (hz : Subsingleton (H ℤ 2 (PUnit : Type)))
    {ι : EMRepresentSpec.Family.{0}} (hc : OrdinarySpectrumSpec.cohomological ℤ ι h)
    (rep : Integral h E) : Nonempty (Comparison E) := by
  obtain ⟨p,e,he⟩ := rep
  let := p
  obtain ⟨d,hd,_⟩ := hc p
  let j (X : CW.{0}) := AddEquiv.ofBijective (forget₂ X.val).hom.toAddMonoidHom (forget_bij hz X.val)
  refine ⟨⟨fun X => ((e 2 X).trans (d 2 X)).trans (j X),?_⟩⟩
  intro X Y f a
  simp only [AddEquiv.trans_apply,he,hd]
  exact forget_nat f _
end Reduction

/-- The two inclusions detect cohomology of a disjoint union. -/
lemma plus_inj (Z : TopCat.{0}) (hz : Subsingleton (H ℤ 2 (PUnit : Type)))
    (a b : H ℤ 2 (Z ⊕ (PUnit : Type)))
    (h : pull (⟨Sum.inl,continuous_inl⟩ : C(Z,Z ⊕ (PUnit : Type))) a =
         pull (⟨Sum.inl,continuous_inl⟩ : C(Z,Z ⊕ (PUnit : Type))) b) : a = b := by
  let B : Bool → TopCat.{0} := fun i => bif i then TopCat.of (PUnit : Type) else Z
  let l : ∀ i, C(B i,Z ⊕ (PUnit : Type))
    | false => ⟨Sum.inl,continuous_inl⟩
    | true => ⟨Sum.inr,continuous_inr⟩
  let f : C((Σ i, B i),Z ⊕ (PUnit : Type)) :=
    ⟨fun z => l z.1 z.2,continuous_sigma_iff.mpr fun i => (l i).continuous⟩
  let j : C(Z ⊕ (PUnit : Type),Σ i, B i) :=
    ⟨Sum.elim (fun x => ⟨false,x⟩) (fun x => ⟨true,x⟩),by
      exact (continuous_sigmaMk (σ := fun i => ↥(B i)) (i := false)).sumElim
        (continuous_sigmaMk (σ := fun i => ↥(B i)) (i := true))⟩
  have eq : pull f a = pull f b := by
    apply (JointTopology.Singular.cohomologyProduct ℤ ℤ Bool B 2).1
    funext i
    change pull (TopCat.sigmaι B i).hom (pull f a) = pull (TopCat.sigmaι B i).hom (pull f b)
    rw [pullComp,pullComp]
    cases i
    · exact h
    · exact hz.elim _ _
  have e : f.comp j = ContinuousMap.id _ := by ext (z|z) <;> rfl
  have q := congrArg (fun x => pull j x) eq
  simpa only [pullComp,e,pullId] using q

variable {M : ProjectiveModel} {E : Theory.{0}} {L : JointTopology.VBundle ℂ P}
lemma additive (hz : Subsingleton (H ℤ 2 (PUnit : Type))) (e : Comparison E)
    (x : E.H 2 (infiniteCW M))
    (ht : ∀ (V : ProductSpace 2) [CWStructure V.X] (m : C(V.X,P)), Tensor L V m →
      pull m (e.iso (infiniteCW M) x) =
        pull (projection V 0) (e.iso (infiniteCW M) x) +
        pull (projection V 1) (e.iso (infiniteCW M) x)) : OrdinaryLawSpec.Additive M E x L := by
  intro V _ m hm
  apply (e.iso (whole V)).injective
  simp only [map_add,e.natural]
  apply plus_inj V.X hz
  rw [pullAdd,pullComp,pullComp,pullComp]
  exact ht V m hm

def cellEquiv (M : ProjectiveModel) : H ℤ 2 CP ≃+ H ℤ 2 (sphereCW M).val := by
  let f : C((sphereCW M).val,CP) := ⟨M.chart,M.chart.continuous⟩
  let j : C(CP,(sphereCW M).val) := ⟨M.chart.symm,M.chart.symm.continuous⟩
  refine { toFun := pull f, invFun := pull j, map_add' := pullAdd f
           left_inv := ?_, right_inv := ?_ }
  · intro a
    rw [pullComp,show f.comp j = ContinuousMap.id _ by ext x; exact M.chart.apply_symm_apply x,pullId]
  · intro a
    rw [pullComp,show j.comp f = ContinuousMap.id _ by ext x; exact M.chart.symm_apply_apply x,pullId]

def twice (M : ProjectiveModel) (E : Theory.{0}) :
    E.H 0 (pointCW M) ≃+ E.H 2 (sphereCW M) :=
  (E.shift 0 (pointCW M) M.oneCW).trans (E.shift 1 (Susp (pointCW M) M.oneCW) M.twoCW)

lemma normalized (M : ProjectiveModel) (e : Comparison E) (v : H ℤ 2 P)
    (hv : Function.Bijective (fun z : ℤ => z • res ℂ ℤ 2 v)) :
    ∃ (u : ℤ ≃+ E.H 0 (pointCW M)) (x : ComplexOrientation M E (u 1)),
      e.iso (infiniteCW M) x.val = v := by
  let t := AddEquiv.ofBijective (zmultiplesHom _ (res ℂ ℤ 2 v)) hv
  let u := ((t.trans (cellEquiv M)).trans (e.iso (sphereCW M)).symm).trans (twice M E).symm
  let x := (e.iso (infiniteCW M)).symm v
  have hx : e.iso (infiniteCW M) x = v := AddEquiv.apply_symm_apply _ _
  refine ⟨u,⟨x,?_⟩,hx⟩
  change E.pull 2 (X := sphereCW M) (Y := infiniteCW M) (bottomCell M) x = twice M E (u 1)
  apply (e.iso (sphereCW M)).injective
  have ht : t 1 = res ℂ ℤ 2 v := one_zsmul _
  simp only [e.natural,hx,u,AddEquiv.trans_apply,AddEquiv.apply_symm_apply,ht]
  exact (pullComp (⟨M.chart,M.chart.continuous⟩ : C((sphereCW M).val,CP)) (incl ℂ) v).symm

/-- The unit of a bilinear unital product on an infinite cyclic group is a generator. -/
lemma unitSign {G : Type} [AddCommGroup G] (u : ℤ ≃+ G) (a : G)
    (p : G →+ G →+ G) (hu : ∀ x, p a x = x) :
    a = u 1 ∨ a = -u 1 := by
  let k := u.symm a
  have e : k • u 1 = a := by rw [← map_zsmul,smul_eq_mul,mul_one]; exact u.apply_symm_apply a
  have r : k * u.symm (p (u 1) (u 1)) = 1 := by
    rw [← smul_eq_mul,← map_zsmul,← AddMonoidHom.smul_apply,← map_zsmul,e,hu,
      AddEquiv.symm_apply_apply]
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ r) with h|h
  · left; rw [← e,h,one_smul]
  · right; rw [← e,h,neg_smul,one_smul]

/-- Fix the sign of the degree-two comparison by the suspended unit,
keeping the positive hyperplane generator on the ordinary side. -/
lemma orientUnit (R : RingData E M.zeroCW) (u : ℤ ≃+ E.H 0 (pointCW M))
    (x : ComplexOrientation M E (u 1)) (e : Comparison E)
    (b : Test (pointCW M) (pointCW M) (pointCW M)) (hb : Diag (pointCW M) b) :
    ∃ (d : Comparison E) (y : ComplexOrientation M E R.one),
      d.iso (infiniteCW M) y.val = e.iso (infiniteCW M) x.val := by
  have hu : ∀ a : E.H 0 (pointCW M), R.prod b (show (0 : ℤ) = 0+0 by rfl) R.one a = a := by
    apply R.leftUnit b
    rintro (z|z)
    · cases z
      exact hb _
    · cases z
      exact b.point_eq.trans (show SpaceBridge.smashPoint _ _ _ _ = _ from
        Quot.sound ⟨Or.inr rfl,Or.inl rfl⟩).symm
  rcases unitSign u R.one _ hu with r|r
  · exact ⟨e,⟨x.val,by rw [r]; exact x.property⟩,rfl⟩
  · let d : Comparison E := {
      iso := fun X => (e.iso X).trans (AddEquiv.neg _)
      natural := by
        intro X Y f a
        simp only [AddEquiv.trans_apply,AddEquiv.neg_apply,e.natural]
        exact (map_neg _ _).symm }
    refine ⟨d,⟨-x.val,?_⟩,?_⟩
    · unfold IsOrientation
      rw [r,map_neg,map_neg,map_neg,x.property]
    · change -e.iso _ (-x.val) = _
      rw [map_neg,neg_neg]

lemma encode_add {R : RingData E M.zeroCW}
    {b : Test (pointCW M) (pointCW M) (pointCW M)} {A : Type} [CommRing A]
    (C : Coefs R A b) (u v : Series M E 2 2) :
    encode C (u+v) = encode C u + encode C v := by
  have aux {i j : ℤ} (h : i = j) (x y : E.H i (pointCW M)) :
      cast (congrArg (fun n => ↥(E.H n (pointCW M))) h) (x+y) =
      cast (congrArg (fun n => ↥(E.H n (pointCW M))) h) x +
      cast (congrArg (fun n => ↥(E.H n (pointCW M))) h) y := by subst j; rfl
  funext d
  change encode C (u+v) d = encode C u d + encode C v d
  unfold encode
  dsimp only [Pi.add_apply]
  rw [← map_add,← map_add]
  apply congrArg
  apply congrArg
  exact aux (by simp only [FinitePowersSpec.weight]; omega) _ _

lemma seriesLaw (rep : Represented E) (R : RingData E M.zeroCW)
    (hc : FinitePowersSpec.CommutativeProducts (M := M) R)
    (x : ComplexOrientation M E R.one) (hx : OrdinaryLawSpec.Additive M E x.val L) :
    SeriesLaw M E R x L := by
  intro V _
  refine ⟨TensorLaw.charts rep hc x V (by decide) (by decide),?_⟩
  intro b A _ C D m hm
  change expansion C D m x = MvPowerSeries.X 0 + MvPowerSeries.X 1
  rw [← TensorLaw.proj C D 0,← TensorLaw.proj C D 1]
  unfold expansion
  have h := hx V m hm
  dsimp only at h
  rw [h,map_add,encode_add]

open P202Specs.CupProduct (NaturalCohomologyRing HStar hPullback)
set_option maxHeartbeats 1600000

lemma pointCoefficients (μ : NaturalCohomologyRing.{0,0} ℤ)
    (p : CP) (b : H ℤ 0 CP) (hb : Function.Bijective (fun n : ℤ => n • b))
    (h : letI := (μ.ring OrdinaryLawSpec.sphere).gradedRing
         OrdinaryLawSpec.inc OrdinaryLawSpec.sphere 0 b = 1) :
    letI := (μ.ring ptSpace).gradedRing
    ∃ u : ℤ ≃+ H ℤ 0 ptSpace, ∀ n, OrdinaryLawSpec.inc ptSpace 0 (u n) = (n : HStar ℤ ptSpace) := by
  let := (μ.ring OrdinaryLawSpec.sphere).gradedRing
  let := (μ.ring ptSpace).gradedRing
  let i : ptSpace ⟶ OrdinaryLawSpec.sphere := TopCat.ofHom (ContinuousMap.const _ p)
  let j := toPoint OrdinaryLawSpec.sphere
  let a := hPullback ℤ i 0 b
  have ha : OrdinaryLawSpec.inc ptSpace 0 a = 1 := by
    change OrdinaryLawSpec.inc ptSpace 0 (hPullback ℤ i 0 b) = 1
    rw [← μ.pullback_homogeneous i 0 b,h,map_one]
  have back : hPullback ℤ j 0 a = b := by
    apply DirectSum.of_injective 0
    rw [← μ.pullback_homogeneous j 0 a,ha,map_one,h]
  have bij : Function.Bijective (fun n : ℤ => n • a) := by
    constructor
    · intro n m he
      apply hb.1
      simpa only [map_zsmul,back] using congrArg (hPullback ℤ j 0) he
    · intro x
      obtain ⟨n,hn⟩ := hb.2 (hPullback ℤ j 0 x)
      refine ⟨n,?_⟩
      change n • hPullback ℤ i 0 b = x
      rw [← map_zsmul]
      refine (congrArg (hPullback ℤ i 0) hn).trans ?_
      change pull i.hom (pull j.hom x) = x
      rw [pullComp,show j.hom.comp i.hom = ContinuousMap.id _ by ext z,pullId]
  refine ⟨AddEquiv.ofBijective (zmultiplesHom _ a) bij,fun n => ?_⟩
  change OrdinaryLawSpec.inc ptSpace 0 (n • a) = _
  rw [map_zsmul,ha,zsmul_eq_mul,mul_one]

lemma pullCoeff (μ : NaturalCohomologyRing.{0,0} ℤ)
    (u : ℤ ≃+ H ℤ 0 ptSpace)
    (hu : letI := (μ.ring ptSpace).gradedRing
          ∀ n, OrdinaryLawSpec.inc ptSpace 0 (u n) = (n : HStar ℤ ptSpace))
    (X : TopCat.{0}) (n : ℤ) :
    letI := (μ.ring X).gradedRing
    OrdinaryLawSpec.inc X 0 (hPullback ℤ (toPoint X) 0 (u n)) = (n : HStar ℤ X) := by
  let := (μ.ring ptSpace).gradedRing
  let := (μ.ring X).gradedRing
  rw [← μ.pullback_homogeneous (toPoint X) 0 (u n), hu, map_intCast]

lemma detect [CompactSpace CP] [T2Space CP] (p : CP)
    (hz : Subsingleton (H ℤ 2 (PUnit : Type)))
    (v : H ℤ 2 P) (hv : Function.Bijective (fun z : ℤ => z • res ℂ ℤ 2 v))
    (V : ProductSpace 2) (r s : ℤ)
    (h : pull (projection V 0) v + pull (projection V 1) v =
      r • pull (projection V 0) v + s • pull (projection V 1) v) :
    r = 1 ∧ s = 1 := by
  let j : C(CP,P) := incl ℂ
  let k := ContinuousMap.const CP (j p)
  have zero : pull k v = 0 := by
    let t := ContinuousMap.const (PUnit : Type) (j p)
    have e : pull t v = 0 := hz.elim _ _
    change pull (t.comp (toPoint OrdinaryLawSpec.sphere).hom) v = 0
    rw [← pullComp,e]
    exact map_zero _
  have aux (a b : C(CP,P)) : pull a v + pull b v = r • pull a v + s • pull b v := by
    let f : C(CP,V.X) := ⟨fun z => V.chart.symm ![a z,b z],by
      apply V.lift
      intro i
      simp only [Equiv.apply_symm_apply]
      fin_cases i
      · exact a.continuous
      · exact b.continuous⟩
    have l : (projection V 0).comp f = a := by ext z; simp [projection,f]
    have d : (projection V 1).comp f = b := by ext z; simp [projection,f]
    have q := congrArg (hPullback ℤ (TopCat.ofHom f) 2) h
    rw [map_add,map_add,map_zsmul,map_zsmul] at q
    change pull f (pull _ v) + pull f (pull _ v) =
      r • pull f (pull _ v) + s • pull f (pull _ v) at q
    rw [pullComp,pullComp,l,d] at q
    exact q
  constructor
  · apply hv.1
    simpa only [zero,zsmul_zero,add_zero,one_smul] using (aux j k).symm
  · apply hv.1
    simpa only [zero,zsmul_zero,zero_add,one_smul] using (aux k j).symm


lemma directCalculation (v : H ℤ 2 P) (L : JointTopology.VBundle ℂ P)
    {g : P202Specs.SingularChains.homology ℤ ℤ OrdinaryLawSpec.sphere 2}
    (hg : fundamental g) (ev : eval (res ℂ ℤ 2 v) g = 1)
    (μ₀ : NaturalCohomologyRing.{0,0} ℤ)
    (pres : ∀ μ : NaturalCohomologyRing.{0,0} ℤ,
      ComplexProjectiveSpec.finitePresentation μ 1 (res ℂ ℤ 2 v))
    (hv : Function.Bijective (fun z : ℤ => z • res ℂ ℤ 2 v))
    (hz : Subsingleton (H ℤ 2 (PUnit : Type)))
    (tensor : ∀ (V : ProductSpace 2) [CWStructure V.X] (m : C(V.X,P)), Tensor L V m →
      pull m v = pull (projection V 0) v + pull (projection V 1) v) :
    OrdinaryCalculation v L g := by
  refine ⟨⟨μ₀⟩,?_,?_⟩
  · intro k hk
    by_cases e : k = 0
    · subst k
      simpa using hz
    exact ModuleCat.subsingleton_of_isZero
      ((P202.CohomologyPairs.negative ℤ ℤ).1 ptSpace _ (by omega)).2
  intro μ
  obtain ⟨G,_⟩ := hg
  have : CompactSpace CP := G.closed.1
  have : T2Space CP := (Projective.complexEquiv 1).t2Space
  let p := Projective.complexEquiv 1 (P202Specs.ComplexProjectiveRing.projectiveOrigin 1)
  let := (μ.ring OrdinaryLawSpec.sphere).gradedRing
  let := (μ.ring ptSpace).gradedRing
  obtain ⟨b,hb,hpow⟩ := (pres μ).2.2.2 0 (by decide)
  rw [pow_zero] at hpow
  obtain ⟨u,hu⟩ := pointCoefficients μ p b hb hpow.symm
  let w := res ℂ ℤ 2 v
  let t : ℤ ≃+ H ℤ 2 CP := AddEquiv.ofBijective (zmultiplesHom _ w) hv
  let σ := u.symm.trans t
  have hσ (n : ℤ) : σ (u n) = n • w := by
    simp only [σ,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
    rfl
  have val (n : ℤ) : eval (n • w) g = n := by
    rw [map_zsmul,LinearMap.smul_apply,show eval w g = 1 from ev,smul_eq_mul,mul_one]
  refine ⟨u,σ,hu,fun n => (congrArg (fun a => eval a g) (hσ n)).trans (val n),?_,?_,?_⟩
  · intro z he a
    obtain ⟨n,rfl⟩ := u.surjective a
    obtain ⟨k,hk⟩ := hv.2 z
    change k • w = z at hk
    subst z
    rw [val] at he
    rw [he,one_smul,hσ,map_zsmul,pullCoeff μ u hu,zsmul_eq_mul]
  · rw [hσ,one_smul]
  · intro V _ m hm
    let := (μ.ring V.X).gradedRing
    intro term F
    simp only [term,pullCoeff μ u hu,← zsmul_eq_mul,← map_zsmul,← map_add]
    constructor
    · rintro ⟨r,s,rfl,e⟩
      have q := DirectSum.of_injective 2 e
      obtain ⟨rfl,rfl⟩ := detect p hz v hv V r s ((tensor V m hm).symm.trans q)
      change linearSeries 1 1 = MvPowerSeries.X 0 + MvPowerSeries.X 1
      simp [linearSeries]
    · rintro rfl
      refine ⟨1,1,?_,?_⟩
      · change MvPowerSeries.X 0 + MvPowerSeries.X 1 = linearSeries 1 1
        simp [linearSeries]
      · rw [one_smul,one_smul]
        exact congrArg (OrdinaryLawSpec.inc V.X 2) (tensor V m hm)

theorem specialization : OrdinaryLawSpec.specialization := by
  obtain ⟨_,_,ι,_,_,_,_,hA⟩ := ordinaryCoefficients.{0}
  obtain ⟨h,_,_,_,hc,_⟩ := hA ℤ
  obtain ⟨p,ht⟩ := Exactness.cohomological.{0}
  let := p
  obtain ⟨E₀,r,hr⟩ := ht (OrthogonalSpec.restrict (EMSpec.HSp h))
  have hp : ∃ q, EMSpec.represents h h (fun a b : ℤ => a*b) q :=
    by
      obtain ⟨_,_,_,_,_,_,_,mul⟩ := EM.result.{0}
      obtain ⟨_,_,_,q,_,hq,_⟩ := mul ℤ
      exact ⟨q,hq⟩
  obtain ⟨⟨μ⟩,_,_,a,c,ha,laws,⟨g,hg,ev⟩,dual,_,pres⟩ := ComplexProjective.calculation
  obtain ⟨T,htT,t⟩ := ha.1
  obtain ⟨d,hd,_⟩ := dual T htT t
  have univ : LineSpec.Universal T.dual := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,lines⟩ := LineClasses.classification
    exact (lines T htT t).2.1
  obtain ⟨⟨cw⟩,_⟩ := LineClasses.classification
  let := cw
  have hval {X : Type} [TopologicalSpace X] [CWStructure X] (f : C(X,P)) :
      c (T.dual.pullback f) d = pull f (-a) :=
    ((ha.2.2 T.dual d).2.1 f).trans (congrArg (fun z => pull f z) hd)
  have tensor (V : ProductSpace 2) [CWStructure V.X] :
      (∃ m, Tensor T.dual V m) ∧ ∀ m, Tensor T.dual V m →
        pull m (-a) = pull (projection V 0) (-a) + pull (projection V 1) (-a) := by
    obtain ⟨k,hk⟩ := (laws (T.dual.pullback (projection V 0)) d).1
      (T.dual.pullback (projection V 1)) d
    refine ⟨(univ (X := V.X)).1 _ k,fun m hm => ?_⟩
    exact (hval m).symm.trans ((((ha.2.2 _ k).1 (T.dual.pullback m) d).mpr hm).symm.trans
      (hk.trans (congrArg₂ (· + ·) (hval _) (hval _))))
  have hv : Function.Bijective (fun z : ℤ => z • res ℂ ℤ 2 (-a)) := by
    let := (μ.ring (ProjectiveRingSpec.X ℂ 1)).gradedRing
    obtain ⟨b,hb,hpow⟩ := ((pres μ).1 1).2.2.2 1 le_rfl
    rw [pow_one] at hpow
    have he : res ℂ ℤ 2 (-a) = b := DirectSum.of_injective 2 hpow
    rw [he]
    exact hb
  have hz : Subsingleton (H ℤ 2 (PUnit : Type)) := by
    let : CWStructure (PUnit : Type) := Incidence.pointCells.choose
    have zero (x : H ℤ 2 (PUnit : Type)) : x = 0 :=
      (pullId x).symm.trans (constantZero ha PUnit.unit x)
    exact ⟨fun x y => (zero x).trans (zero y).symm⟩
  refine ⟨h,hp,⟨E₀,p,r,hr⟩,a,c,ha,laws,g,hg,ev,T,htT,t,univ,d,hd,tensor,
    directCalculation (-a) T.dual hg ev μ (fun ν => (pres ν).1 1) hv hz
      (fun V _ => (tensor V).2),?_⟩
  intro M E rep
  obtain ⟨e⟩ := comparison hz hc rep
  obtain ⟨u,x,hx⟩ := normalized M e (-a) hv
  have add (e' : Comparison E) (y : E.H 2 (infiniteCW M)) (he : e'.iso (infiniteCW M) y = -a) :
      OrdinaryLawSpec.Additive M E y T.dual := by
    apply additive hz e'
    rw [he]
    exact fun V _ => (tensor V).2
  refine ⟨⟨e,u,x,hx,add e _ hx⟩,?_⟩
  intro R comm
  obtain ⟨e',y,hy⟩ := orientUnit R u x e (IndexGeometry.TOP05.Multiplicative.smashDiagonal (pointCW M))
    (fun _ => rfl)
  have hval' := hy.trans hx
  have hadd := add e' _ hval'
  obtain ⟨q,w,hw⟩ := rep
  exact ⟨e',y,hval',hadd,seriesLaw ⟨q,OrthogonalSpec.restrict (EMSpec.HSp h),w,hw⟩ R comm y hadd⟩

theorem result : OrdinaryLawSpec.result := by
  obtain ⟨h,hp,hr,a,c,ha,laws,g,hg,ev,T,ht,t,univ,d,hd,tensor,_,general⟩ := specialization
  exact ⟨h,hp,hr,a,c,ha,laws,g,hg,ev,T,ht,t,univ,d,hd,tensor,general⟩

end IndexGeometry.TOP05.OrdinaryLaw
