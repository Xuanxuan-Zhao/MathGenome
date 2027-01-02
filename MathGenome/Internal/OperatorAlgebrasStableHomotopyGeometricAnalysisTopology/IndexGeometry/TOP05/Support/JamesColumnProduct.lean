import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProductsSmashComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesColumnCohomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnProduct
noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesBonds
open TriangleSpec TelescopeSpec JamesSplittingSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Action
open HomotopicalAlgebra MonoidalCategory OrthogonalSpec OrthogonalComparison
open LevelSpec StableModelSpec ConvolutionSpec
open Connectivity (D R)
open CofibrantObject.HoCat

abbrev W (K : Spaces.Objects.{0}) := L.obj (Sequential.suspensionSpectrumOf K)

def freeComparison (K : Spaces.Objects.{0}) : W K ≅ R (Enriched.F K 0) :=
  L.mapIso (Enriched.suspensionIso K).some

end Action
end IndexGeometry.TOP05.JamesBonds

namespace IndexGeometry.TOP05.JamesBonds.Action
open JointTopology JointTopology.Homotopy P202.Cellular P202.Topology
open P202.Topology.HomotopyExtension Metric
open HomotopicalAlgebra OrthogonalSpec LevelSpec StableModelSpec ConvolutionSpec
open CofibrantObject.HoCat JamesSplittingSpec TriangleSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

lemma trivial_level : (cof orth.{0}).rlp = fib orth ⊓ weak orth := by
  obtain ⟨M,hw,hf,hc⟩ := LevelModel.both.{0}.2.2.2.1
  rw [← hc,cofibrations_rlp,trivialFibrations,hf,hw]

lemma diskLift {V W : BasedSpace.{0}} (q : BasedMap V W)
    (hq : ∀ n, lifts (bd n) q.hom) (n : ℕ)
    (b : C(P202.Cellular.Disk n,W)) (a : C(Sphere n,V))
    (ha : ∀ s, q (a s) = b (boundaryInclusion n s)) :
    ∃ l : C(P202.Cellular.Disk n,V), (∀ x, q (l x) = b x) ∧
      ∀ s, l (boundaryInclusion n s) = a s := by
  let e := DiskCylinder.cube n
  let B := b.comp ⟨_, e.symm.continuous⟩
  let d : C((bd n).src,Sphere n) :=
    ⟨fun z => ⟨(e.symm z.val).val,mem_sphere_zero_iff_norm.mpr
      ((DiskCylinder.cube_boundary _ _).mp (show e (e.symm z.val) ∈ P202Specs.Topology.CubeBoundary n by
        rw [e.apply_symm_apply]; exact z.property))⟩,
      (continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  obtain ⟨l,he,hl⟩ := hq n (a.comp d) B (ContinuousMap.ext fun z => ha (d z))
  refine ⟨l.comp ⟨_,e.continuous⟩,fun x => (DFunLike.congr_fun hl (e x)).trans
    (congrArg b (e.symm_apply_apply x)),fun x => ?_⟩
  let z : (bd n).src := ⟨e (boundaryInclusion _ x),(DiskCylinder.cube_boundary _ _).mpr
    (mem_sphere_zero_iff_norm.mp x.property)⟩
  exact (DFunLike.congr_fun he z).trans (congrArg a (Subtype.ext (congrArg
    (fun u : P202.Cellular.Disk n => u.val) (e.symm_apply_apply (boundaryInclusion n x)))))

lemma liftBased {X V W : BasedSpace.{0}} (c : Spaces.basedCells X) (q : BasedMap V W)
    (hq : ∀ n, lifts (bd n) q.hom) (f : BasedMap X W) :
    ∃ g : BasedMap X V, ∀ x, q (g x) = f x := by
  let : CWStructure X := c.val
  obtain ⟨A,hA⟩ := C2_3.vertexPair X.point (Cellular.point_mem_zero X c)
  let P (x : X) (y : V) := q y = f x ∧ (x ∈ A.carrier → y = V.point)
  suffices ∃ g : C(X,V), ∀ x, P x (g x) by
    obtain ⟨g,hg⟩ := this
    exact ⟨⟨g,(hg _).2 (hA.ge (Set.mem_singleton _))⟩,fun x => (hg x).1⟩
  apply C1_6.constrainedMap
  intro n i b hb
  by_cases hi : i ∈ A.cells n
  · have m := selected_disk_mem closureOpenCell A i hi
    refine ⟨ContinuousMap.const _ V.point, fun z => ((hb z).2 (m _)).symm, fun x => ?_⟩
    have ex : characteristic X n i x = X.point := hA.le (m x)
    exact ⟨q.point_eq.trans (by rw [ex,f.point_eq]), fun _ => rfl⟩
  obtain ⟨l,hl,he⟩ := diskLift q hq n (f.hom.comp (characteristic X n i)) b (fun z => (hb z).1)
  refine ⟨l,he,fun x => ⟨hl x,fun hx => ?_⟩⟩
  rcases disk_point_alternative x with ⟨z,rfl⟩|⟨z,rfl⟩
  · exact (he z).trans ((hb z).2 hx)
  · exact (hi (selected_of_openCell_mem A i ⟨z,rfl⟩ hx)).elim


open P202Specs.PrismHomotopy SmashSpec
open SmashComparison (sm)
open Enriched (generator)

def Dominated (K : Spaces.Objects.{0}) : Prop :=
  ∃ Y : BasedSpace.{0}, Nonempty (Spaces.basedCells Y) ∧
    ∃ (s : BasedMap K.val Y) (r : BasedMap Y K.val),
      (r.comp s).hom.HomotopicRel (BasedMap.id K.val).hom {K.val.point}

lemma lifted {K : Spaces.Objects.{0}} (d : Dominated K) {X : Sp.{0}}
    (p : X ⟶ Enriched.F K 0) (hp : (cof orth).rlp p) :
    ∃ (a : BasedMap K.val (X.val.level 0)) (f : BasedMap K.val K.val),
      Nonempty (PairHomotopy (𝟙 (pt K.val)) (pointed (.id K.val) ≫ pointed f)) ∧
      ∀ x, (orth.map p 0) (a x) = generator K 0 (f x) := by
  rw [trivial_level] at hp
  obtain ⟨Y,⟨c⟩,s,r,⟨H⟩⟩ := d
  obtain ⟨a,ha⟩ := liftBased c (orth.map p 0)
    (StableModel.diskTest LevelModel.orthConcrete hp 0) ((generator K 0).comp r)
  refine ⟨a.comp s,r.comp s,⟨⟨H.symm.toHomotopy,?_⟩⟩,fun x => ha (s x)⟩
  rintro t ⟨x,hx⟩
  exact (H.symm.eq_fst t hx).trans hx

lemma canonicalFree (K : Spaces.Objects.{0}) :
    ∃ e : Enriched.S K ≅ Enriched.R K, ∀ x, e.hom.hom.level 0 x = generator K 0 x := by
  obtain ⟨f,hf⟩ := (Enriched.seqZero K (Enriched.R K)).surjective (generator K 0)
  obtain ⟨g,hg⟩ := (Enriched.restrictedFree K (Enriched.S K)).surjective (BasedMap.id _)
  refine ⟨⟨f,g,?_,?_⟩,fun x => congrArg (fun a : BasedMap K.val ((Enriched.R K).obj.stage 0) => a x) hf⟩
  · apply (Enriched.seqZero K (Enriched.S K)).injective
    exact (congrArg (g.hom.level 0).comp hf).trans hg
  · apply (Enriched.restrictedFree K (Enriched.R K)).injective
    exact (congrArg (f.hom.level 0).comp hg).trans hf

lemma smashed {K A : Spaces.Objects.{0}} (f : BasedMap K.val K.val) (g : BasedMap A.val A.val)
    (hf : PairHomotopy (𝟙 (pt K.val)) (pointed (.id K.val) ≫ pointed f))
    (hg : PairHomotopy (𝟙 (pt A.val)) (pointed (.id A.val) ≫ pointed g)) :
    let T := Convolution.spaceSmash K A
    L.map (freeMap (X := T) (Y := T) (sm f g)) = 𝟙 (W T) := by
  let T := Convolution.spaceSmash K A
  let H := SmashComparison.sh hf hg
  have eq : (sm (.id K.val) (.id A.val)) = BasedMap.id T.val := by
    ext z
    obtain ⟨x,rfl⟩ := (SmashComparison.quot K.val A.val).surjective z
    rfl
  have hr : (sm f g).hom.HomotopicRel (BasedMap.id T.val).hom {T.val.point} := by
    refine ⟨⟨⟨H.homotopy.symm.toContinuousMap,?_,?_⟩,?_⟩⟩
    · intro z
      refine (H.homotopy.symm.apply_zero z).trans ?_
      change sm f g (sm (.id K.val) (.id A.val) z) = _
      rw [eq]
      rfl
    · exact H.homotopy.symm.apply_one
    · rintro t x (rfl : x = T.val.point)
      exact (H.preserves _ ⟨_,rfl⟩).trans (sm f g).point_eq.symm
  have h := JamesColumnCohomology.Stable.stable_retract T.property T.property
    (.id T.val) (sm f g) hr
  rw [← L.map_comp,JamesColumnCohomology.Stable.free_comp] at h
  exact h


open SpaceBridge (smashPoint)
open IndexGeometry.TOP05.Convolution (spaceSmash freePair liftPair)

lemma comparisonEpi {K A : Spaces.Objects.{0}} (dk : Dominated K) (da : Dominated A)
    {X Y D E : Sp.{0}} (p : X ⟶ Enriched.F K 0) (q : Y ⟶ Enriched.F A 0)
    (hp : (cof orth).rlp p) (hq : (cof orth).rlp q)
    (d : Day X Y D) (e : Day (Enriched.F K 0) (Enriched.F A 0) E)
    (w : D ⟶ E) (hw : PushoutProductSpec.induced d e p q w) :
    Epi (L.map (restriction.map (w ≫ (Convolution.freeIso e).hom))) := by
  obtain ⟨a,f,⟨hf⟩,ha⟩ := lifted dk p hp
  obtain ⟨b,g,⟨hg⟩,hb⟩ := lifted da q hq
  let T := spaceSmash K A
  let u : BasedMap T.val (D.val.level 0) :=
    Convolution.smashDesc (fun x y => d.p 0 0 (a x) (b y))
      (((Convolution.pairing d).cont 0 0).comp (Convolution.kpMap a b))
      (fun y => by rw [a.point_eq]; exact (Convolution.pairing d).left _ _ _)
      (fun x => by rw [b.point_eq]; exact (Convolution.pairing d).right _ _ _)
  let t : Enriched.S T ⟶ restriction.obj D := ⟨suspensionSpectrumExtension u⟩
  obtain ⟨i,hi⟩ := canonicalFree T
  let v := restriction.map (w ≫ (Convolution.freeIso e).hom)
  have h : t ≫ v = freeMap (X := T) (Y := T) (sm f g) ≫ i.hom := by
    apply ObjectProperty.hom_ext _
    apply Triangles.free_ext
    intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := (SmashComparison.quot K.val A.val).surjective z
    change (liftPair e (freePair K A 0 0)).level 0
      ((orth.map w 0) (d.p 0 0 (a x) (b y))) =
      i.hom.hom.level 0 (smashPoint K.val A.val (f x) (g y))
    rw [hi]
    have hxy : (orth.map w 0) (d.p 0 0 (a x) (b y)) =
        e.p 0 0 (generator K 0 (f x)) (generator A 0 (g y)) := by
      rw [← ha,← hb]
      exact hw 0 0 _ _
    rw [hxy]
    refine (Convolution.liftP e (freePair K A 0 0) 0 0 (generator K 0 (f x)) (generator A 0 (g y))).trans ?_
    change Enriched.cell T (directSum (unit 0) (unit 0)) (smashPoint K.val A.val (f x) (g y)) = _
    rw [Convolution.dsUnit]
    rfl
  have eq : (L.map i.inv ≫ L.map t) ≫ L.map v = 𝟙 _ := by
    rw [Category.assoc,← L.map_comp t,h,L.map_comp,smashed f g hf hg,
      Category.id_comp,← L.map_comp,i.inv_hom_id,L.map_id]
  exact (SplitEpi.mk _ eq).epi
end IndexGeometry.TOP05.JamesBonds.Action
namespace IndexGeometry.TOP05.JamesBonds
open TriangleSpec TelescopeSpec JamesSplittingSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Action
open HomotopicalAlgebra MonoidalCategory OrthogonalSpec OrthogonalComparison
open LevelSpec StableModelSpec ConvolutionSpec
open Connectivity (D R)
open CofibrantObject.HoCat

/-- Tensor on the left by the suspension spectrum of K. The comparison
maps go from derived smashes to the ordinary smash of spaces. -/
structure Tensor (K : Spaces.Objects.{0}) where
  F : CatSp ⥤ CatSp
  left : F.IsLeftAdjoint
  exactCones : Connectivity.ConePreserving F
  unit : F.obj (D 0) ≅ W K
  compareData : ∀ A : Spaces.Objects.{0}, {f : F.obj (W A) ⟶ W (Convolution.spaceSmash K A) //
    Dominated K → Dominated A → Epi f}

abbrev Tensor.compare {K : Spaces.Objects.{0}} (t : Tensor K) (A : Spaces.Objects.{0}) :=
  (t.compareData A).val

def tensor (K : Spaces.Objects.{0}) : Tensor K := by
  have h0 := DerivedSmash.result.{0}
  let M := h0.choose
  have h1 := h0.choose_spec
  let m := h1.choose
  have h2 := h1.choose_spec
  let s := h2.choose
  have h3 := h2.choose_spec
  let cl := h3.choose
  have h4 := h3.choose_spec
  let cm := h4.choose
  have h5 := h4.choose_spec
  let day := h5.choose
  have h6 := h5.choose_spec
  let basis := h6.choose
  have h7 := h6.choose_spec
  have hw := h7.2.2.2.1
  have hc := h7.2.2.2.2.1
  have d := h7.2.2.2.2.2.2.2
  let m' := d.choose
  have h8 := d.choose_spec
  let s' := h8.choose
  have h9 := h8.choose_spec
  let br := h9.choose
  have h10 := h9.choose_spec
  let U := h10.choose
  have h11 := h10.choose_spec
  let adj := h11.choose
  let X := resolutionObj (Enriched.F K 0)
  have cx : IsCofibrant X := by unfold X; infer_instance
  have cs : IsCofibrant Convolution.sphere.{0} := by
    rw [isCofibrant_iff,cofibration_iff,hc]
    exact PushoutProduct.sphereCofibrant _ (fun _ => Homeomorph.refl _) (fun _ => rfl)
      (fun _ _ _ _ => rfl) _ initialIsInitial _
  have h : DerivedSmash.BoxLaw Sp.{0} := DerivedSmash.boxOfDay hw hc day h7.2.2.1
  have left : (tensorLeft (orthQ.obj X)).IsLeftAdjoint :=
    (adj (CofibrantObject.mk X)).isLeftAdjoint
  have leftF : (Connectivity.smashFunctor X).IsLeftAdjoint := by
    unfold Connectivity.smashFunctor
    infer_instance
  have hf : Connectivity.ConePreserving (Connectivity.smashFunctor X) :=
    Connectivity.preserve hc _ (tensorLeft X) (DerivedSmash.leftTensor h X cx)
      (fun A ha => Connectivity.evaluateSmash X A cx ha)
  let u : X ⊗ Convolution.sphere ≅ X :=
    Connectivity.dayIso (day _ _) (Convolution.canonical _ _) ≪≫ Convolution.rightIso _
  have resolution (Y : Sp.{0}) : IsIso (L.map (restriction.map (pResolutionObj Y))) := by
    apply convenientStableEquivalence.Q_inverts
    change orthWeak (pResolutionObj Y)
    rw [← hw,← weakEquivalence_iff]
    infer_instance
  let r (A : Spaces.Objects.{0}) : R (resolutionObj (Enriched.F A 0)) ≅ W A :=
    asIso (L.map (restriction.map (pResolutionObj (Enriched.F A 0)))) ≪≫ (freeComparison A).symm
  let e := (Connectivity.smashFunctor X).mapIso Connectivity.sphereModel.some ≪≫
    (Connectivity.evaluateSmash X Convolution.sphere cx cs).some ≪≫
    L.mapIso (restriction.mapIso u) ≪≫ r K
  refine ⟨_,leftF,hf,e,fun A => ?_⟩
  let Y := resolutionObj (Enriched.F A 0)
  have cy : IsCofibrant Y := by unfold Y; infer_instance
  let l := (Connectivity.smashFunctor X).mapIso (r A).symm ≪≫
    (Connectivity.evaluateSmash X Y cx cy).some
  let w : X ⊗ Y ⟶ Enriched.F (Convolution.spaceSmash K A) 0 :=
    (pResolutionObj (Enriched.F K 0) ⊗ₘ pResolutionObj (Enriched.F A 0)) ≫
      (Convolution.freeIso (day _ _)).hom
  refine ⟨l.hom ≫ L.map (restriction.map w) ≫ (freeComparison _).inv,fun dk da => ?_⟩
  have hp (V : Sp.{0}) : (cof orth).rlp (pResolutionObj V) := by
    rw [← hc,cofibrations_rlp]
    exact mem_trivialFibrations _
  have : Epi (L.map (restriction.map w)) :=
    comparisonEpi dk da _ _ (hp _) (hp _) (day _ _) (day _ _) _ (h7.2.2.1 _ _)
  infer_instance

abbrev arity (p n : ℕ) := p * (n+1)
abbrev dim (p n : ℕ) := (n+1) * (p*2-2)
abbrev piece (p n : ℕ) := power (arity p n) 1
abbrev space (p n : ℕ) (h : IsCGWH (piece p n)) : Spaces.Objects.{0} :=
  ⟨piece p n,h⟩

def castProduct (m n N : ℕ) (e : N = m+n) :
    BasedMap (smash (power m 1) (power n 1)) (power N 1) := by
  subst N
  exact Product.multiply _ _ _

def juxtapose (p n : ℕ) :
    BasedMap (smash (piece p n) (piece p 0)) (piece p (n+1)) := by
  have h : arity p (n+1) = arity p n + arity p 0 := by
    unfold arity
    rw [Nat.mul_succ p (n+1),Nat.mul_one]
  exact castProduct _ _ _ h

/-- The composite from the derived smash through juxtaposition in the plane. -/
def productMap (p n : ℕ) (h : IsCGWH (piece p n)) (k : IsCGWH (piece p 0))
    (l : IsCGWH (piece p (n+1))) :
    (tensor (space p n h)).F.obj (W (space p 0 k)) ⟶ W (space p (n+1) l) :=
  (tensor (space p n h)).compare (space p 0 k) ≫
    L.map (TriangleSpec.freeMap (X := Convolution.spaceSmash (space p n h) (space p 0 k))
      (Y := space p (n+1) l) (juxtapose p n))


end Action
end IndexGeometry.TOP05.JamesBonds

namespace IndexGeometry.TOP05.JamesColumnProduct
open JamesBonds.Action JamesSplittingSpec TriangleSpec
set_option backward.isDefEq.respectTransparency false

def SpaceDetection : Prop :=
  ∀ [Preadditive CatSp] (p : ℕ), p.Prime →
  ∀ (n : ℕ) (h : IsCGWH (piece p n)) (k : IsCGWH (piece p 0))
    (l : IsCGWH (piece p (n+1))) (hG : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (ZMod p))),
    ∀ x : W (space p (n+1) l) ⟶ susp (dim p n + dim p 0) (OrthogonalSpec.restrict (EMSpec.HSp hG)),
      x ≠ 0 → L.map (freeMap (X := Convolution.spaceSmash (space p n h) (space p 0 k))
        (Y := space p (n+1) l) (juxtapose p n)) ≫ x ≠ 0

theorem ofSpaceDetection (test : SpaceDetection) : JamesColumnProductSpec.result := by
  intro a p hp S hS n h k l hG
  have e : S = Connectivity.S := by
    obtain ⟨U,u⟩ := S
    change U = sphereSpectrum at hS
    subst U
    rfl
  subst S
  let t := tensor (space p n h)
  refine ⟨t.F,productMap p n h k l,t.left,⟨t.unit⟩,t.exactCones,?_⟩
  intro x hx hz
  have dom := JamesColumnCohomology.Stable.dominance
    (fun i _ => ⟨JamesColumnCohomology.Flags.lift i⟩) p hp
  have : Epi (t.compare (space p 0 k)) := (t.compareData _).property (dom n) (dom 0)
  apply test p hp n h k l hG x hx
  apply (cancel_epi (t.compare (space p 0 k))).mp
  rw [Limits.comp_zero,← Category.assoc]
  exact hz

end IndexGeometry.TOP05.JamesColumnProduct

namespace IndexGeometry.TOP05.JamesColumnProduct
open JamesSplittingSpec TriangleSpec EMRepresentSpec JamesColumnCohomology.Stable
open HomologicalComplex OrdinarySpec P202Specs.RelativeSingularChains
open private sectionOfRetract from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {X Y : BasedSpace.{0}} {G : Type} [AddCommGroup G] {d : ℕ}

lemma resolution_split (f : BasedMap (resolution X) X)
    (hf : f.hom = (sSetTopAdj.counit.app X.space).hom) :
    ∃ i : red X ⟶ red (resolution X), i ≫ push f = 𝟙 _ := by
  let P := SmashSpec.pt X
  let Q := SmashSpec.pt (resolution X)
  let s : P.space ⟶ P.sub := TopCat.ofHom (ContinuousMap.const _ ⟨X.point,rfl⟩)
  obtain ⟨r,er,_⟩ := sectionOfRetract P s (by
    ext x
    exact (show x.val = X.point from x.property).symm)
  let F := Ordinary.R.{0} ⋙ (P202Specs.SingularChains.degreeEmbedding 0).extendFunctor _
  let a := sSetTopAdj.unit.app (TopCat.toSSet.obj X.space)
  have e : F.map a ≫ sing.map (SmashSpec.pointed f).map = 𝟙 _ := by
    have eq : (SmashSpec.pointed f).map = sSetTopAdj.counit.app X.space := TopCat.hom_ext hf
    rw [eq]
    change F.map a ≫ F.map (TopCat.toSSet.map (sSetTopAdj.counit.app X.space)) = _
    rw [← F.map_comp]
    exact (congrArg F.map (sSetTopAdj.right_triangle_components X.space)).trans (F.map_id _)
  refine ⟨r ≫ F.map a ≫ projection sing Q,?_⟩
  change _ ≫ relativeMap sing (SmashSpec.pointed f) = _
  rw [Category.assoc,Category.assoc,projection_map,← Category.assoc (F.map a),e,Category.id_comp]
  exact er

lemma resolution_inj (f : BasedMap (resolution X) X)
    (hf : f.hom = (sSetTopAdj.counit.app X.space).hom) :
    Function.Injective (pullH f G d) := by
  obtain ⟨i,hi⟩ := resolution_split f hf
  let F := contra G ⋙ homologyFunctor _ _ (d : ℤ)
  have h : F.map (push f).op ≫ F.map i.op = 𝟙 _ := by
    rw [← F.map_comp,← op_comp,hi,op_id,F.map_id]
  exact Function.LeftInverse.injective (g := F.map i.op) (fun x => ConcreteCategory.congr_hom h x)

def Classified (G : Type) [AddCommGroup G] (T : BasedSpace.{0}) (n : ℕ) : Prop :=
  ∃ c : H T G n,
    ∀ (X : BasedSpace.{0}), Nonempty (Spaces.basedCells X) →
      ∀ f g : BasedMap X T,
        pullH f G n c = pullH g G n c ↔ CofiberSpec.cls f = CofiberSpec.cls g

def Classifier (G : Type) [AddCommGroup G] (E : Spc) (d : ℕ) : Prop :=
  ∀ i, Classified G (E.obj.stage i) (d+i)

lemma classifier (G : Type) [AddCommGroup G] (d : ℕ) :
    Classifier G (convenientShift (d : ℤ) (R G)) d := by
  induction d with
  | zero =>
    intro i
    rw [Nat.zero_add]
    obtain ⟨ι,_,hr,_⟩ := EMRepresent.classification.{0}
    refine ⟨ι G i,?_⟩
    intro X c f g
    obtain ⟨e,he,_⟩ := hr G i X c
    exact (show ev ι f = ev ι g ↔ _ from by rw [← he,← he,e.injective.eq_iff]; exact Iff.rfl)
  | succ d ih =>
    have e : convenientShift ((d+1 : ℕ) : ℤ) (R G) =
        convenientShift 1 (convenientShift (d : ℤ) (R G)) := by
      apply (show ∀ {A B : Spc}, A.obj = B.obj → A = B from by
        rintro ⟨a,ha⟩ ⟨b,hb⟩ h; change a = b at h; subst b; rfl)
      exact Function.iterate_succ_apply' forwardShift d (R G).obj
    rw [e]
    intro i
    rw [show d+1+i = d+(i+1) by omega]
    exact ih (i+1)


variable {E : Spc}

lemma map_comp_extend (h : IsCGWH X) (k : IsCGWH Y) (u : BasedMap X Y)
    (f : BasedMap Y (E.obj.stage 0)) :
    L.map (free h k u) ≫ L.map (extend (E := E) k f) =
      L.map (extend (E := E) h (f.comp u)) := by
  rw [← L.map_comp]
  exact congrArg L.map (ObjectProperty.hom_ext _ (Triangles.free_ext fun _ => rfl))

lemma classify_eq (m : Model G E d) (c : H (E.obj.stage 0) G d)
    (hc : ∀ (X : BasedSpace.{0}), Nonempty (Spaces.basedCells X) →
      ∀ f g : BasedMap X (E.obj.stage 0),
        pullH f G d c = pullH g G d c ↔ CofiberSpec.cls f = CofiberSpec.cls g)
    (h : IsCGWH X) (cx : Nonempty (Spaces.basedCells X)) (f g : BasedMap X (E.obj.stage 0)) :
    pullH f G d c = pullH g G d c ↔
      L.map (extend (E := E) h f) = L.map (extend (E := E) h g) := by
  obtain ⟨_,adj⟩ := Triangles.adjunction X cx.some
  obtain ⟨e,he⟩ := adj E m.omega
  rw [hc X cx]
  exact (show CofiberSpec.cls f = CofiberSpec.cls g ↔ e (CofiberSpec.cls f) = e (CofiberSpec.cls g) from e.injective.eq_iff.symm).trans
    (iff_of_eq (congrArg₂ Eq (he f) (he g)))

lemma stable_inj (m : Model G E d) (cl : Classifier G E d)
    (h : IsCGWH X) (k : IsCGWH Y) (dom : JamesBonds.Action.Dominated ⟨Y,k⟩)
    (u : BasedMap X Y) (hu : Function.Injective (pullH u G d)) :
    Function.Injective (fun x : L.obj (W k) ⟶ L.obj E => L.map (free h k u) ≫ x) := by
  obtain ⟨c,hc⟩ := cl 0
  obtain ⟨Z,cz,s,r,hr⟩ := dom
  obtain ⟨l,adj⟩ := Triangles.adjunction Z cz.some
  obtain ⟨e,he⟩ := adj E m.omega
  have rep (x : L.obj (W k) ⟶ L.obj E) :
      ∃ f : BasedMap Y (E.obj.stage 0), x = L.map (extend (E := E) k f) := by
    obtain ⟨z,hz⟩ := e.surjective (L.map (free l k r) ≫ x)
    obtain ⟨f,rfl⟩ := Quotient.exists_rep z
    refine ⟨f.comp s,?_⟩
    rw [← map_comp_extend k l s (E := E)]
    have eq : L.map (extend (E := E) l f) = L.map (free l k r) ≫ x := (he f).symm.trans hz
    rw [eq,← Category.assoc,stable_retract k l s r hr,Category.id_comp]
  intro x y xy
  obtain ⟨f,rfl⟩ := rep x
  obtain ⟨g,rfl⟩ := rep y
  obtain ⟨a,ca,v,hv,_⟩ := Cellular.basedApproximation X
  have eq := congrArg (fun t => L.map (free a h v) ≫ t) xy
  dsimp only at eq
  rw [map_comp_extend,map_comp_extend,map_comp_extend,map_comp_extend,
    ← classify_eq m c hc a ca] at eq
  rw [EMNormalization.pull_comp,EMNormalization.pull_comp v] at eq
  have eq' := resolution_inj (G := G) (d := d) v hv eq
  rw [EMNormalization.pull_comp,EMNormalization.pull_comp] at eq'
  have eq'' := congrArg (pullH r G d) (hu eq')
  rw [← EMNormalization.pull_comp,← EMNormalization.pull_comp,classify_eq m c hc l cz,
    ← map_comp_extend l k r (E := E),← map_comp_extend l k r (E := E)] at eq''
  have h' := congrArg (fun t => L.map (free k l s) ≫ t) eq''
  rwa [← Category.assoc,← Category.assoc,stable_retract k l s r hr,
    Category.id_comp,Category.id_comp] at h'

def OrdinaryDetection : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ n : ℕ,
    Function.Injective (pullH (JamesBonds.Action.juxtapose p n) (ZMod p)
      (JamesBonds.Action.dim p n + JamesBonds.Action.dim p 0))

theorem ofOrdinaryDetection (test : OrdinaryDetection) : JamesColumnProductSpec.result := by
  apply ofSpaceDetection
  intro a p hp n h k l hG x hx hz
  have dom := JamesColumnCohomology.Stable.dominance
    (fun i _ => ⟨JamesColumnCohomology.Flags.lift i⟩) p hp (n+1)
  have inj := stable_inj (shifted (ZMod p) _) (classifier _ _)
    (Convolution.spaceSmash (JamesBonds.Action.space p n h) (JamesBonds.Action.space p 0 k)).property
    l dom _ (test p hp n)
  exact hx (inj (hz.trans (Limits.comp_zero).symm))

end IndexGeometry.TOP05.JamesColumnProduct

namespace IndexGeometry.TOP05.JamesColumnProduct
open JamesBonds JamesBonds.Columns JamesBonds.Charts JamesBonds.Charts.Relative
open Finsupp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {p n N : ℕ}

/-- Only words having a gap at the prescribed weight can contribute. -/
lemma cut_zero (n : ℕ) (z : Columns.Chains (ZMod p))
    (h : ∀ w : List ℕ, Columns.weight (w.take (2*n)) = p*n → z w = 0) :
    cutValue p n z = 0 := by
  apply Finset.sum_eq_zero
  intro w hw
  have e : detect p (1 : ZMod p) n (w.take (2*n)) = 0 := by
    by_contra ne
    exact (mem_support_iff.mp hw) (h w (Columns.support n _ _ ne).2)
  simp only [e,zero_mul,zero_mul]

lemma cut_kernel (hp : p.Prime) (n : ℕ) (F : Filtration (p*(n+1)))
    (C : F.Coordinates (ZMod p)) (x : F.A 0 (2*(n+1)))
    (a : F.R (2*(n+1)) (2*(n+1)))
    (ha : F.forget _ _ a = F.restrictTo _ _ x)
    (hz : ∀ w : List ℕ, Columns.weight (w.take (2*n)) = p*n → C.read _ a w = 0) : x = 0 := by
  have pure : Pure p (n+1) (C.read _ a) := by
    have h := component_mem (p*(n+1)) (2*(n+1)) (C.read _ a)
    rw [← C.right,C.left] at h
    exact h
  have cyc : diff (C.read _ a) = 0 := by
    have aux (j : ℕ) (b : F.R (j+1) (j+1))
        (h : F.forget _ _ b ∈ (F.restrictTo (j+1) (j+1)).range) :
        diff (C.read _ b) = 0 := (C.image_iff j b).mp h
    have pos : 0 < 2*(n+1) := by omega
    have aux' : ∀ j, 0 < j → ∀ b : F.R j j,
        F.forget _ _ b ∈ (F.restrictTo j j).range → diff (C.read j b) = 0 := by
      rintro (_|j) hj
      · omega
      exact aux j
    exact aux' _ pos a ⟨x,ha.symm⟩
  let z : cycles p (n+1) (ZMod p) := ⟨_,pure,cyc⟩
  have h := cut_inj hp n z (cut_zero n _ hz)
  apply F.restrict_inj _ _ le_rfl
  rw [map_zero,← ha,C.kernel]
  exact (QuotientAddGroup.eq_zero_iff z).mp h

/-- At the relevant degree the restriction need only cover the next
relative group and preserve the coordinates at the selected shapes. -/
lemma restrict_kernel (hp : p.Prime) (n : ℕ) (F D : Filtration (p*(n+1)))
    (C : F.Coordinates (ZMod p))
    (k : ℕ) (hk : k = 2*(n+1))
    (r : ∀ j, F.R j j →+ D.R j j) (s : F.A k k →+ D.A k k)
    (forget : ∀ a, D.forget k k (r k a) = s (F.forget k k a))
    (inc : ∀ y, r k (F.δ k k (F.forget (k+1) (k+1) y)) =
      D.δ k k (D.forget (k+1) (k+1) (r (k+1) y)))
    (onto : Function.Surjective (r (k+1)))
    (read : ∀ a, r k a = 0 → ∀ w : List ℕ, Columns.weight (w.take (2*n)) = p*n → C.read k a w = 0)
    (x : F.A 0 k) (h : s (F.restrictTo k k x) = 0) : x = 0 := by
  subst k
  let k := 2*(n+1)
  obtain ⟨a,ha⟩ := F.onto k (F.restrictTo k k x)
  obtain ⟨y,hy⟩ := (D.atR k k (r k a)).mp (by rw [forget,ha,h])
  obtain ⟨z,rfl⟩ := D.onto (k+1) y
  obtain ⟨b,rfl⟩ := onto z
  let t := F.δ k k (F.forget (k+1) (k+1) b)
  refine cut_kernel hp n F C x (a-t) ?_ (read _ ?_)
  · have ht : F.forget k k t = 0 := (F.atR k k t).mpr ⟨_,rfl⟩
    rw [map_sub,ht,sub_zero,ha]
  · rw [map_sub,sub_eq_zero]
    exact (inc b |>.trans hy).symm

open Boundary

lemma oriented_frames (hn : 2 ≤ N) (G : Type) [AddCommGroup G] :
    ∃ E : Frames G N, Incidences (basis G (by omega : 0 < N) E) := by
  let : NeZero N := ⟨by omega⟩
  obtain ⟨F⟩ := frames_exist ℤ (show 0 < N by omega)
  have h : Coherent (Coord.orient F) := fun k a b s t =>
    (Coord.normalized_one F hn s).trans (Coord.normalized_one F hn t).symm
  obtain ⟨E,he⟩ := Coeff.oriented (by omega : 0 < N)
    (integral_of_coherent (Coord.orient F) h) G
  exact ⟨E,incidences_of_local (B := basis G (by omega : 0 < N) E)
    (of_oriented G (by omega : 0 < N) E he (fun k => short N k G))⟩

end IndexGeometry.TOP05.JamesColumnProduct

namespace IndexGeometry.TOP05.JamesColumnProduct
open JamesBonds JamesBonds.Columns JamesBonds.Charts JamesBonds.Charts.Relative
open Excision OrdinarySpec HomologicalComplex Opposite Topology
open P202Specs.RelativeSingularChains
open P202Specs.MayerVietoris (pieceInclusion pieceMap)
open Shrink.Squeeze (pair)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {N k : ℕ}

/-- A restriction of the open filtration by a union of whole strata
containing the full chart of each retained stratum. -/
structure Region (N : ℕ) where
  V : ∀ k, Set (Shrink.Squeeze.pair N k).space
  isOpen : ∀ k, IsOpen (V k)
  compat : ∀ k x, (up N k).map x ∈ V k ↔ x ∈ V (k+1)
  terminal : ∀ k, N < k → ∀ x, x ∈ V k
  good : ∀ {k}, Shape N k → Prop
  contains : ∀ {k} (b : Shape N k), good b → ∀ x, (chartMap b).map x ∈ V k
  full : ∀ {k} (b : Shape N k) x, (chartMap b).map x ∈ V k →
    x ∉ Set.range (inc b).map → good b

namespace Region
variable (D : Region N)

abbrev P (k : ℕ) := P202Specs.MayerVietoris.piece (Shrink.Squeeze.pair N k) (D.V k)
abbrev incl (k : ℕ) := pieceInclusion (Shrink.Squeeze.pair N k) (D.V k)
abbrev next (k : ℕ) : D.P (k+1) ⟶ D.P k :=
  pieceMap (up N k) (fun x hx => (D.compat k x).mpr hx)

lemma incl_open (k : ℕ) : OpenPair (D.incl k) :=
  ⟨(D.isOpen k).isOpenEmbedding_subtypeVal,fun _ => Iff.rfl⟩

lemma next_open (k : ℕ) : OpenPair (D.next k) :=
  ((D.incl_open (k+1)).comp (up_open N k)).restrict (D.isOpen k)
    (fun x => (D.compat k x.val).mpr x.property)

abbrev Good (k : ℕ) := {b : Shape N k // D.good b}

def ins (b : D.Good k) : patch b.val ⟶ D.P k :=
  restrictTo (chartMap b.val) _ (D.contains _ b.property)

def punct (b : D.Good k) : away b.val ⟶ D.P (k+1) :=
  restrictTo (nextMap b.val) _ (fun x =>
    (D.compat k _).mp (D.contains _ b.property ((inc b.val).map x)))

lemma sq (b : D.Good k) : inc b.val ≫ D.ins b = D.punct b ≫ D.next k :=
  PairMap.ext _ _ rfl

abbrev patchArrow (b : D.Good k) :=
  induce _ _ _ _ (D.sq b)

lemma patches_bij (k : ℕ) (G : Type) [AddCommGroup G] (d : ℤ) :
    Function.Bijective (fun x : Coh G d (D.next k) =>
      fun b : D.Good k => res G d (D.patchArrow b) x) := by
  classical
  letI := Boundary.shapeFinite N k
  letI := Fintype.ofFinite (D.Good k)
  apply (Function.bijective_iff_existsUnique _).mpr
  intro y
  have h := assemble (fun b : D.Good k => inc b.val) (fun b => inc_open b.val)
    D.punct G d y Finset.univ (D.next k) (D.next_open k)
    (fun b _ => D.ins b)
    (fun b _ => (chartMap_open b.val).restrict (D.isOpen k) (D.contains _ b.property))
    (fun b _ => D.sq b)
    (fun b _ x ⟨z,hz⟩ => preimage b.val x ⟨z.val,congrArg Subtype.val hz⟩)
    (fun b _ c _ x z hz ne => meet b.val c.val x z (congrArg Subtype.val hz)
      (fun e => ne (Subtype.ext e))) (by
      intro x
      have prev (e : x.val ∈ Set.range (up N k).map) :
          x ∈ Set.range (D.next k).map := by
        obtain ⟨z,hz⟩ := e
        exact ⟨⟨z,(D.compat k z).mp (hz.symm ▸ x.property)⟩,Subtype.ext hz⟩
      rcases covers x.val with hx|⟨b,z,hz⟩
      · exact Or.inl (prev hx)
      by_cases h : z ∈ Set.range (inc b).map
      · obtain ⟨w,rfl⟩ := h
        exact Or.inl (prev ⟨(nextMap b).map w,hz⟩)
      let i : D.Good k := ⟨b,D.full b z (hz.symm ▸ x.property) h⟩
      exact Or.inr ⟨i,Finset.mem_univ _,z,Subtype.ext hz⟩)
  obtain ⟨x,hx,ux⟩ := h
  exact ⟨x,funext (fun i => hx i (Finset.mem_univ _)),fun z hz =>
    ux z (fun i _ => congrFun hz i)⟩

abbrev forgetOpen (k : ℕ) : Cok (D.next k) ⟶ Cok (up N k) :=
  induce _ _ (D.incl (k+1)) (D.incl k) (PairMap.ext _ _ rfl)

abbrev toFull (k : ℕ) := D.forgetOpen k ≫ collapseMap N k

lemma factor_patch (b : D.Good k) :
    D.patchArrow b ≫ D.forgetOpen k = inclusionMap b.val :=
  Excision.factor (PairMap.ext _ _ rfl)

lemma onPatch (G : Type) [AddCommGroup G] (d : ℤ) (b : D.Good k)
    (x : (Excision.H G d).obj (op (cokernel (Relative.inclusion N k)))) :
    res G d (slice b.val) x =
      res G d (localMap b.val) (res G d (D.patchArrow b) (res G d (D.toFull k) x)) := by
  rw [← full_slice,← D.factor_patch b,Category.assoc,res_comp,res_comp]
  rfl

lemma onto [NeZero N] (k : ℕ) (G : Type) [AddCommGroup G] (d : ℤ) :
    Function.Surjective (res G d (D.toFull k)) := by
  classical
  intro y
  let z : ∀ b : Shape N k, modelH b G d := fun b =>
    if h : D.good b then res G d (localMap b) (res G d (D.patchArrow ⟨b,h⟩) y) else 0
  obtain ⟨x,hx⟩ := (restrict_bij N k G d).surjective z
  refine ⟨x,(D.patches_bij k G d).injective (funext fun b => ?_)⟩
  apply (bij (local_iso b.val G) d).injective
  exact (D.onPatch G d b x).symm.trans ((congrFun hx b.val).trans (dif_pos b.property))

abbrev absMap (k : ℕ) := R.map (D.incl k) ≫ R.map (Shrink.Squeeze.projection N k)
abbrev chainSeq (k : ℕ) := ShortComplex.cokernelSequence (R.map (D.next k))
abbrev coSeq (k : ℕ) (G : Type) [AddCommGroup G] := (D.chainSeq k).op.map (contra G)

def morphism (k : ℕ) : D.chainSeq k ⟶ Relative.sequence N k :=
  ShortComplex.homMk (D.absMap (k+1)) (D.absMap k) (D.toFull k)
    (by
      change D.absMap (k+1) ≫ Relative.inclusion N k = R.map (D.next k) ≫ D.absMap k
      unfold absMap
      rw [Category.assoc,← square,← Category.assoc,← Category.assoc,← R.map_comp,← R.map_comp]
      rw [R.map_comp,R.map_comp]
      rw [← R.map_comp (D.incl (k+1)),← R.map_comp (D.next k),show D.incl (k+1) ≫ up N k = D.next k ≫ D.incl k from PairMap.ext _ _ rfl])
    (by
      change _ ≫ cokernel.π _ = cokernel.π _ ≫ _ ≫ _
      rw [induce_π_assoc,Category.assoc]
      exact congrArg (fun t => R.map (D.incl k) ≫ t) (cokernel.π_desc _ _ _).symm)

variable (G : Type) [AddCommGroup G]

lemma exactSeq (k : ℕ) : (D.coSeq k G).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  exact (Ordinary.bothOfSplit (D.chainSeq k) (D.next_open k).split G).2.choose

def filtered (hn : 0 < N) : Filtration N where
  A k j := (Excision.H G (deg N j)).obj (op (R.obj (D.P k)))
  R k j := Coh G (deg N j) (D.next k)
  forget k j := (homologyMap (D.coSeq k G).f (deg N j)).hom.toAddMonoidHom
  res k j := (homologyMap (D.coSeq k G).g (deg N j)).hom.toAddMonoidHom
  δ k j := ((D.exactSeq G k).δ _ _ (adjacent N j)).hom.toAddMonoidHom
  atA k j x := element_exact ((D.exactSeq G k).homology_exact₂ (deg N j)) x
  atNext k j x := element_exact ((D.exactSeq G k).homology_exact₃ _ _ (adjacent N j)) x
  atR k j x := element_exact ((D.exactSeq G k).homology_exact₁ _ _ (adjacent N j)) x
  off k j ne x := by
    letI : NeZero N := ⟨hn.ne'⟩
    obtain ⟨y,rfl⟩ := D.onto k G (deg N j) x
    rw [Boundary.concentrated hn G k j ne y]
    exact map_zero (res G (deg N j) (D.toFull k)).hom
  stop k j hk x := by
    letI : NeZero N := ⟨hn.ne'⟩
    haveI : IsIso (D.incl k) := (D.incl_open k).iso (fun y => ⟨⟨y,D.terminal k hk y⟩,rfl⟩)
    obtain ⟨y,rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (res G (deg N j) (R.map (D.incl k)))).surjective x
    obtain ⟨z,rfl⟩ := (bij (Shrink.Squeeze.projection_iso N k G) (deg N j)).surjective y
    rw [beyond N k G j hk z]
    exact (congrArg (res G (deg N j) (R.map (D.incl k))) (map_zero (res G (deg N j) (R.map (Shrink.Squeeze.projection N k))).hom)).trans (map_zero (res G (deg N j) (R.map (D.incl k))).hom)

open Finsupp

lemma forget_natural (k : ℕ) (x : relative N k G k) :
    homologyMap (D.coSeq k G).f (deg N k) (res G (deg N k) (D.toFull k) x) =
    res G (deg N k) (D.absMap k) (homologyMap (dual N k G).f (deg N k) x) := by
  let φ := (contra G).mapShortComplex.map (ShortComplex.opMap (D.morphism k))
  have e := congrArg (fun f => homologyMap f (deg N k)) φ.comm₁₂
  rw [homologyMap_comp,homologyMap_comp] at e
  exact ConcreteCategory.congr_hom e x

lemma delta_natural (k : ℕ) (x : absolute N (k+1) G (k+1)) :
    res G (deg N k) (D.toFull k) ((short N k G).δ _ _ (adjacent N k) x) =
      (D.exactSeq G k).δ _ _ (adjacent N k)
        (res G (deg N (k+1)) (D.absMap (k+1)) x) := by
  let φ := (contra G).mapShortComplex.map (ShortComplex.opMap (D.morphism k))
  exact ConcreteCategory.congr_hom (HomologySequence.δ_naturality φ (short N k G)
    (D.exactSeq G k) _ _ (adjacent N k)) x

lemma restrict_eq (h : Concentrated N G) (k j : ℕ) (x : reduced (JamesSplittingSpec.power N 1) G (deg N j)) :
    (filtration N G h).restrictTo j k (startCohomology N j G x) =
      res G (deg N j) (push (into N k 1)) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Filtration.restrictTo,AddMonoidHom.comp_apply,ih]
    change res G (deg N j) (push (step N k 1)) (res G (deg N j) (push (into N k 1)) x) = _
    rw [← res_comp,Ordinary.push_comp]
    have eq : (into N k 1).comp (step N k 1) = into N (k+1) 1 :=
      BasedMap.ext (step_into (n := N) (k := k) (r := 1))
    rw [eq]

abbrev totalMap (k : ℕ) := D.absMap k ≫ push (into N k 1)

lemma detects {p n : ℕ} (hp : p.Prime) (D : Region (p*(n+1)))
    (cut : ∀ b : Shape (p*(n+1)) (2*(n+1)),
      Columns.weight (b.word.take (2*n)) = p*n → D.good b) :
    Function.Injective (res (ZMod p) (deg (p*(n+1)) (2*(n+1))) (D.totalMap (2*(n+1)))) := by
  let N := p*(n+1)
  let k := 2*(n+1)
  let G := ZMod p
  have hn : 2 ≤ N := hp.two_le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have pos : 0 < N := by omega
  letI : NeZero N := ⟨pos.ne'⟩
  let h := Boundary.concentrated pos G
  let F := filtration N G h
  obtain ⟨E,he⟩ := oriented_frames hn G
  let C := coordinates h (Boundary.basis G pos E) he
  let r := fun i => (res G (deg N i) (D.toFull i)).hom.toAddMonoidHom
  let s := (res G (deg N k) (D.absMap k)).hom.toAddMonoidHom
  apply (injective_iff_map_eq_zero (res G (deg N k) (D.totalMap k)).hom).mpr
  intro x hx
  apply (startCohomology N k G).injective
  rw [map_zero]
  refine restrict_kernel hp n F (D.filtered G pos) C k rfl r s
    (D.forget_natural G k) ?_ (D.onto _ _ _) ?_ _ ?_
  · intro y
    exact (D.delta_natural G k _).trans (congrArg
      ((D.exactSeq G k).δ _ _ (adjacent N k)) (D.forget_natural G (k+1) y).symm)
  · intro a ha w hw
    change mapDomain Shape.word (Boundary.basis G pos E k a) w = 0
    by_cases m : w ∈ Set.range (Shape.word (n := N) (k := k))
    · obtain ⟨b,rfl⟩ := m
      rw [mapDomain_apply_of_injective Shape.word_injective,Boundary.basis_apply]
      let i : D.Good k := ⟨b,cut b hw⟩
      have t := D.onPatch G (deg N k) i a
      change res G (deg N k) (D.toFull k) a = 0 at ha
      rw [ha] at t
      rw [show res G (deg N k) (slice b) a = 0 from t.trans (by rw [show res G (deg N k) (D.patchArrow i) 0 = 0 from map_zero (res G (deg N k) (D.patchArrow i)).hom]; exact map_zero (res G (deg N k) (localMap i.val)).hom),map_zero]
    · exact mapDomain_of_notMem_range _ _ m
  · change res G (deg N k) (D.absMap k)
      ((filtration N G h).restrictTo k k (startCohomology N k G x)) = 0
    rw [restrict_eq]
    exact (res_comp (deg N k) (D.absMap k) (push (into N k 1)) x).symm.trans hx

end Region
end IndexGeometry.TOP05.JamesColumnProduct
namespace IndexGeometry.TOP05.JamesColumnProduct.Gap
open JamesBonds JamesBonds.Charts JamesBonds.Charts.Relative JamesBonds.Product
open Excision Topology JamesSplittingSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {m n k : ℕ}

def window (m n : ℕ) : Set (Block (m+n) 1) := {u |
  ∀ (i : Fin m) (j : Fin n), (u.1.val (i.castAdd n)).1 < (u.1.val (j.natAdd m)).1}

lemma window_open (m n : ℕ) : IsOpen (window m n) := by
  unfold window
  simp only [Set.ofPred_forall]
  have h (i : Fin (m+n)) : Continuous (fun u : Block (m+n) 1 => (u.1.val i).1) :=
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).fst
  exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_lt (h _) (h _)

def gap (m n : ℕ) : Set (Total (m+n) 1) := π '' window m n

def good (m n : ℕ) (b : Shape (m+n) k) := ∃ σ : Equiv.Perm (Fin (m+n)),
  ∀ (i : Fin m) (j : Fin n), b.col (σ (i.castAdd n)) < b.col (σ (j.natAdd m))

def V (m n k : ℕ) : Set (Aug (m+n) k 1) :=
  {x | Sum.elim (fun u : U (m+n) k 1 => u.val ∈ gap m n) (fun _ => True) x}

def region (m n : ℕ) : Region (m+n) where
  V := V m n
  isOpen k := by
    apply isOpen_sum_iff.mpr
    exact ⟨(open_projection _ (window_open m n)).preimage continuous_subtype_val,isOpen_univ⟩
  compat k x := by cases x <;> exact Iff.rfl
  terminal k hk x := by
    rcases x with ⟨y,hy⟩|z
    · obtain ⟨u,hu,rfl⟩ := hy
      have he : (levels u.1.val).card ≤ m+n := Finset.card_image_le.trans (by simp)
      exact (hk.not_ge (le_trans hu he)).elim
    · trivial
  good := good m n
  contains := by
    rintro k b ⟨σ,hσ⟩ u
    exact ⟨act σ u.val,fun i j => u.property.1 _ _ (hσ i j),(fiber.mpr ⟨σ,rfl⟩).symm⟩
  full := by
    intro k b u hu ha
    obtain ⟨v,hv,eq⟩ := (show π u.val ∈ gap m n from hu)
    obtain ⟨σ,rfl⟩ := fiber.mp eq.symm
    have hc : (levels u.val.1.val).card = k := by
      apply (b.lower u.property).antisymm'
      exact Nat.le_of_not_gt fun lt => ha (inc_range b u (mem_U.mpr lt))
    have cen := (b.center u.property).mp hc
    refine ⟨σ,fun i j => ?_⟩
    have lt : (u.val.1.val (σ (i.castAdd n))).1 < (u.val.1.val (σ (j.natAdd m))).1 := hv i j
    rw [cen,cen] at lt
    exact (b.increasing u.property).lt_iff_lt.mp lt

lemma prefix_gap (b : Shape (m+n) k) (a : ℕ) (h : Columns.weight (b.word.take a) = m) :
    good m n b := by
  let t := Finset.univ.filter fun j : Fin k => j.val < a
  let s := Finset.univ.filter fun i => b.col i ∈ t
  have card : s.card = m := by
    refine Eq.trans ?_ h
    rw [Columns.weight,Shape.word,List.map_take,List.map_ofFn,List.sum_take_ofFn]
    refine (Finset.sum_card_fiberwise_eq_card_filter Finset.univ t b.col).symm.trans ?_
    apply Finset.sum_congr rfl
    intro j _
    exact (Shape.Cut.blocks_card b j).trans (Nat.sub_add_cancel (b.size_pos j)).symm
  let l : ↥s ≃ Fin m := Fintype.equivFinOfCardEq (by simpa using card)
  have hc : (sᶜ).card = n := by rw [Finset.card_compl,card,Fintype.card_fin]; omega
  let r : ↥(sᶜ) ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hc)
  let e := Equiv.sumCompl (fun i => i ∈ s)
  let f : ↥(sᶜ) ≃ {i // i ∉ s} := Equiv.subtypeEquivRight (fun _ => Finset.mem_compl)
  let σ : Equiv.Perm (Fin (m+n)) :=
    finSumFinEquiv.symm.trans ((l.symm.sumCongr (r.symm.trans f)).trans e)
  refine ⟨σ,fun i j => ?_⟩
  have hl : σ (i.castAdd n) ∈ s := by
    simp only [σ,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,Equiv.sumCongr_apply,
      Sum.map_inl]
    exact (l.symm i).property
  have hr : σ (j.natAdd m) ∉ s := by
    simp only [σ,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_apply,
      Sum.map_inr]
    exact (f (r.symm j)).property
  simp only [s,t,Finset.mem_filter,Finset.mem_univ,true_and] at hl hr
  exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le hl (le_of_not_gt hr))


open scoped unitInterval
abbrev Win (m n : ℕ) := ↥(window m n)

def forget (u : Win m n) : gap m n := ⟨π u.val,u.val,u.property,rfl⟩

lemma forget_q (m n : ℕ) : IsQuotientMap (forget (m := m) (n := n)) := by
  have ho : IsOpenMap (forget (m := m) (n := n)) := by
    intro S hS
    have e : forget '' S = Subtype.val ⁻¹' (π '' (Subtype.val '' S)) := by
      ext x
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨_,⟨u,hu,rfl⟩,rfl⟩
      · rintro ⟨_,⟨u,hu,rfl⟩,he⟩
        exact ⟨u,hu,Subtype.ext he⟩
    rw [e]
    exact (open_projection _ ((window_open m n).isOpenEmbedding_subtypeVal.isOpenMap _ hS)).preimage
      continuous_subtype_val
  exact ho.isQuotientMap (quotient.continuous.comp continuous_subtype_val |>.subtype_mk _)
    (by rintro ⟨_,u,hu,rfl⟩; exact ⟨⟨u,hu⟩,rfl⟩)

def Lft (u : Win m n) : Block m 1 :=
  (⟨fun i => (-(u.val.1.val (i.castAdd n)).1,(u.val.1.val (i.castAdd n)).2),by
    intro i j he
    apply Fin.castAdd_injective m n
    apply u.val.1.property
    simpa [Prod.ext_iff] using he⟩,fun i => u.val.2 (i.castAdd n))

def Rgt (u : Win m n) : Block n 1 :=
  (⟨fun j => u.val.1.val (j.natAdd m),by
    intro i j he
    have := u.val.1.property he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val this))⟩,fun j => u.val.2 (j.natAdd m))

lemma within {u v : Win m n} (e : forget u = forget v) :
    ∃ permL : Equiv.Perm (Fin m), ∃ τ : Equiv.Perm (Fin n),
      act (Product.perm permL τ) u.val = v.val := by
  obtain ⟨ρ,hρ⟩ := fiber.mp (show π u.val = π v.val from congrArg Subtype.val e)
  have sep (i : Fin m) (j : Fin n) :
      (u.val.1.val (ρ (i.castAdd n))).1 < (u.val.1.val (ρ (j.natAdd m))).1 := by
    change ((act ρ u.val).1.val (i.castAdd n)).1 < ((act ρ u.val).1.val (j.natAdd m)).1
    rw [hρ]
    exact v.property i j
  let A := Finset.univ.image (@Fin.castAdd m n)
  have memA (i : Fin m) : i.castAdd n ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have sub : A.image ρ ⊆ A := by
    intro x hx
    by_contra bad
    have miss : ¬ A ⊆ A.image ρ := by
      intro hs
      have eq := Finset.eq_of_subset_of_card_le hs
        (by rw [Finset.card_image_of_injective _ ρ.injective])
      exact bad (eq.symm ▸ hx)
    obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp miss
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z,hz⟩ := ρ.surjective (i.castAdd n)
    cases z using Fin.addCases with
    | left t => exact hy' (Finset.mem_image.mpr ⟨_,memA t,hz⟩)
    | right j =>
      have h := sep l j
      rw [hz] at h
      generalize ρ (l.castAdd n) = w at bad h
      cases w using Fin.addCases with
      | left t => exact bad (memA t)
      | right r => exact (u.property i r).not_ge h.le
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injective _ ρ.injective])
  have L (i : Fin m) : ∃ j : Fin m, ρ (i.castAdd n) = j.castAdd n := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (sub (Finset.mem_image.mpr ⟨_,memA i,rfl⟩))
    exact ⟨j,hj.symm⟩
  have R (j : Fin n) : ∃ i : Fin n, ρ (j.natAdd m) = i.natAdd m := by
    have nh : ρ (j.natAdd m) ∉ A := by
      intro h
      obtain ⟨x,hx,hx'⟩ := Finset.mem_image.mp (show ρ (j.natAdd m) ∈ A.image ρ by rwa [eq])
      have eqx : x = j.natAdd m := ρ.injective hx'
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
      have hval := congrArg Fin.val (hi.trans eqx)
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hval
      omega
    generalize ρ (j.natAdd m) = w at nh
    cases w using Fin.addCases with
    | left i => exact (nh (memA i)).elim
    | right i => exact ⟨i,rfl⟩
  choose f hf using L
  choose g hg using R
  have fi : Function.Injective f := by
    intro i j h
    have := ρ.injective ((hf i).trans ((congrArg (Fin.castAdd n) h).trans (hf j).symm))
    exact Fin.castAdd_injective m n this
  have gi : Function.Injective g := by
    intro i j h
    have := ρ.injective ((hg i).trans ((congrArg (Fin.natAdd m) h).trans (hg j).symm))
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val this))
  let permL := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
  let τ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi)
  have he : Product.perm permL τ = ρ := by
    ext i
    cases i using Fin.addCases <;> simp [Product.perm,permL,τ,hf,hg]
  exact ⟨permL,τ,he.symm ▸ hρ⟩

def split (u : Win m n) : smash (power m 1) (power n 1) :=
  SpaceBridge.smashPoint _ _ (label (Lft u)) (label (Rgt u))

lemma split_eq {u v : Win m n} (e : forget u = forget v) : split u = split v := by
  obtain ⟨permL,τ,h⟩ := within e
  have hl : act permL (Lft u) = Lft v := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp [act,Lft,reindex,← h,Product.perm]
    · funext i
      simp [act,Lft,← h,Product.perm]
  have hr : act τ (Rgt u) = Rgt v := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp [act,Rgt,reindex,← h,Product.perm]
    · funext i
      simp [act,Rgt,← h,Product.perm]
  unfold split
  rw [label_act permL (Lft u),label_act τ (Rgt u),hl,hr]

lemma xy_cont (i : Fin (m+n)) :
    Continuous (fun u : Win m n => u.val.1.val i) :=
  (continuous_apply i).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

lemma split_cont : Continuous (split (m := m) (n := n)) := by
  haveI := blockLC (m+n) 1
  letI : LocallyCompactSpace (Win m n) := (window_open m n).locallyCompactSpace
  letI : T2Space (Spaces.sphere 1) := inferInstanceAs (T2Space (P202.Cellular.Sphere 2))
  letI : T2Space (Win m n) := inferInstanceAs (T2Space ↥(window m n))
  have hL : Continuous (Lft (m := m) (n := n)) :=
    (Continuous.subtype_mk (continuous_pi fun i : Fin m =>
      (xy_cont (i.castAdd n)).fst.neg.prodMk (xy_cont (i.castAdd n)).snd) _).prodMk
      (continuous_pi fun i : Fin m => (continuous_apply (i.castAdd n)).comp
        (continuous_snd.comp continuous_subtype_val))
  have hR : Continuous (Rgt (m := m) (n := n)) :=
    (Continuous.subtype_mk (continuous_pi fun j : Fin n => xy_cont (j.natAdd m)) _).prodMk
      (continuous_pi fun j : Fin n => (continuous_apply (j.natAdd m)).comp
        (continuous_snd.comp continuous_subtype_val))
  have hl (a : ℕ) : Continuous (label (n := a) (r := 1)) :=
    continuous_quot_mk.comp continuous_inl
  let F : Win m n → SmashComparison.kp (power m 1) (power n 1) :=
    fun u => (label (Lft u),label (Rgt u))
  have hc : Continuous F := SmashComparison.toK
    (((hl m).comp hL).prodMk ((hl n).comp hR))
  exact (SmashComparison.quot (power m 1) (power n 1)).continuous.comp hc

def blend (t : I) (x y : ℝ) := (1-t.val)*x + t.val*y

lemma blend_lt (t : I) {a b c d : ℝ} (h : a < b) (g : c < d) :
    blend t a c < blend t b d := by
  unfold blend
  rcases t.property.1.eq_or_lt with he|ht
  · simpa [← he] using h
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr t.property.2))
    (mul_lt_mul_of_pos_left g ht)

def move (m n : ℕ) (t : I) (i : Fin (m+n)) (z : ℝ × ℝ) : ℝ × ℝ :=
  (blend t z.1 (if i.val < m then -Real.exp (-z.1) else Real.exp z.1), z.2)

lemma same_side (t : I) (i j : Fin (m+n)) (h : i.val < m ↔ j.val < m)
    (a b : ℝ × ℝ) (e : move m n t i a = move m n t j b) : a = b := by
  have strict : StrictMono (fun x : ℝ =>
      blend t x (if j.val < m then -Real.exp (-x) else Real.exp x)) := by
    intro x y lt
    apply blend_lt t lt
    split
    · exact neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg lt))
    · exact Real.exp_lt_exp.mpr lt
  unfold move at e
  rw [if_congr h rfl rfl] at e
  exact Prod.ext (strict.injective (congrArg Prod.fst e)) (Prod.mk.inj e).2

lemma moves_lt (u : Win m n) (t : I) (i : Fin m) (j : Fin n) :
    (move m n t (i.castAdd n) (u.val.1.val (i.castAdd n))).1 <
    (move m n t (j.natAdd m) (u.val.1.val (j.natAdd m))).1 := by
  apply blend_lt t (u.property i j)
  simp only [Fin.val_castAdd,Fin.val_natAdd,ite_eq_left i.isLt,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right m j.val))]
  exact (neg_neg_of_pos (Real.exp_pos _)).trans (Real.exp_pos _)

def deform (t : I) (u : Win m n) : Block (m+n) 1 :=
  (⟨fun i => move m n t i (u.val.1.val i),by
    intro i j h
    cases i using Fin.addCases <;> cases j using Fin.addCases
    · exact u.val.1.property (same_side t _ _ (by simp) _ _ h)
    · exact ((moves_lt u t _ _).ne (congrArg Prod.fst h)).elim
    · exact ((moves_lt u t _ _).ne (congrArg Prod.fst h.symm)).elim
    · exact u.val.1.property (same_side t _ _ (by simp) _ _ h)⟩,u.val.2)

lemma deform_eq (t : I) {u v : Win m n} (e : forget u = forget v) :
    label (deform t u) = label (deform t v) := by
  obtain ⟨permL,τ,h⟩ := within e
  rw [label_act (Product.perm permL τ) (deform t u)]
  apply congrArg label
  apply Prod.ext
  · apply Subtype.ext
    funext i
    cases i using Fin.addCases <;> simp [act,reindex,deform,move,← h,Product.perm]
  · have hh := congrArg Prod.snd h
    exact hh

lemma deform_cont :
    Continuous (fun z : I × Win m n => label (deform z.1 z.2)) := by
  apply continuous_quot_mk.comp
  apply continuous_inl.comp
  apply Continuous.prodMk _ (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have h := (xy_cont (m := m) (n := n) i).comp (continuous_snd (X := I))
  unfold move blend
  split <;> fun_prop

lemma deform_start (u : Win m n) : label (deform 0 u) = label u.val := by
  apply congrArg label
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  funext i
  simp [deform,move,blend]

lemma deform_end (u : Win m n) : label (deform 1 u) = multiply m n 1 (split u) := by
  change label _ = label (join (Lft u).1 (Rgt u).1,Fin.append (Lft u).2 (Rgt u).2)
  apply congrArg label
  apply Prod.ext
  · apply Subtype.ext
    funext i
    cases i using Fin.addCases <;> simp [deform,move,blend,join,left,right,Lft,Rgt]
  · funext i
    cases i using Fin.addCases <;> simp [deform,Lft,Rgt]

open private smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

lemma split_base (u : Win m n) (hu : label u.val = (power (m+n) 1).point) :
    split u = (smash (power m 1) (power n 1)).point := by
  apply smashBase
  obtain ⟨i,hi⟩ := (fat_iff u.val).mp hu
  cases i using Fin.addCases with
  | left i => exact Or.inl ((fat_iff (Lft u)).mpr ⟨i,hi⟩)
  | right j => exact Or.inr ((fat_iff (Rgt u)).mpr ⟨j,hi⟩)

def pick (x : gap m n) := ((forget_q m n).surjective x).choose
lemma pick_eq (x : gap m n) : forget (pick x) = x := ((forget_q m n).surjective x).choose_spec

abbrev Plus (m n : ℕ) := ↥(gap m n) ⊕ Unit

def cut : Plus m n → smash (power m 1) (power n 1) :=
  Sum.elim (fun x => split (pick x)) (fun _ => (smash (power m 1) (power n 1)).point)

lemma cut_cont : Continuous (cut (m := m) (n := n)) := by
  apply Continuous.sumElim _ continuous_const
  apply (forget_q m n).continuous_iff.mpr
  exact split_cont.congr (fun u => split_eq (pick_eq _).symm)

def track (t : I) : Plus m n → power (m+n) 1 :=
  Sum.elim (fun x => label (deform t (pick x))) (fun _ => (power (m+n) 1).point)

lemma track_cont : Continuous (fun z : I × Plus m n => track z.1 z.2) := by
  have h : Continuous (fun z : I × gap m n => label (deform z.1 (pick z.2))) := by
    apply (forget_q m n).continuous_lift_prod_right
    exact deform_cont.congr (fun z => deform_eq z.1 (pick_eq _).symm)
  apply (Homeomorph.prodSumDistrib (X := I) (Y := ↥(gap m n)) (Z := Unit)).symm.isQuotientMap.continuous_iff.mpr
  exact continuous_sum_dom.mpr ⟨h,continuous_const⟩

def aug : ((region m n).P k).space → Plus m n
  | ⟨.inl x,h⟩ => .inl ⟨x.val,h⟩
  | ⟨.inr x,_⟩ => .inr x

lemma aug_cont : Continuous (aug (m := m) (n := n) (k := k)) := by
  let j : Plus m n → Total (m+n) 1 ⊕ Unit := Sum.map Subtype.val id
  have hj : IsOpenEmbedding j := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_subtype_val.sumMap continuous_id)
    (Sum.map_injective.mpr ⟨Subtype.val_injective,Function.injective_id⟩)
    ((open_projection _ (window_open m n)).isOpenEmbedding_subtypeVal.isOpenMap.sumMap IsOpenMap.id)
  apply hj.toIsEmbedding.continuous_iff.mpr
  have h : Continuous (Sum.map (@Subtype.val _ (U (m+n) k 1)) (@id Unit)) :=
    continuous_subtype_val.sumMap continuous_id
  exact (h.comp (region m n |>.incl k).map.hom.continuous).congr (by
    rintro ⟨x,hx⟩
    cases x <;> rfl)

open P202Specs.RelativeSingularChains P202Specs.PrismHomotopy OrdinarySpec
open SmashSpec (pointed pt)
abbrev target (m n k : ℕ) : (region m n).P k ⟶ pt (power (m+n) 1) :=
  (region m n).incl k ≫ Shrink.Squeeze.projection _ _ ≫ pointed (into _ _ _)

lemma at_start (x : ((region m n).P k).space) :
    track 0 (aug x) = (target m n k).map x := by
  obtain ⟨x,h⟩ := x
  cases x with
  | inl x =>
    let z : gap m n := ⟨x.val,h⟩
    exact (deform_start (pick z)).trans
      (congrArg (fun w : gap m n => collapse w.val) (pick_eq z))
  | inr x => rfl

lemma at_base (x : ((region m n).P k).space) (h : x ∈ ((region m n).P k).subspace) :
    cut (aug x) = (smash (power m 1) (power n 1)).point ∧
      ∀ t, track t (aug x) = (power (m+n) 1).point := by
  have eq : track 0 (aug x) = (power (m+n) 1).point :=
    (at_start x).trans ((target m n k).mapsTo h)
  generalize aug x = z at *
  cases z with
  | inr => exact ⟨rfl,fun _ => rfl⟩
  | inl z =>
    have hz := (deform_start (pick z)).symm.trans eq
    obtain ⟨i,hi⟩ := (fat_iff (pick z).val).mp hz
    exact ⟨split_base _ hz,fun t => (fat_iff (deform t (pick z))).mpr ⟨i,hi⟩⟩

def sectionMap (m n k : ℕ) : (region m n).P k ⟶ pt (smash (power m 1) (power n 1)) :=
  ⟨TopCat.ofHom (X := ((region m n).P k).space)
    (Y := (smash (power m 1) (power n 1)).space)
    ⟨fun x => cut (aug x),cut_cont.comp aug_cont⟩,fun x h => (at_base x h).1⟩

def homotopy (m n k : ℕ) : PairHomotopy (target m n k)
    (sectionMap m n k ≫ pointed (multiply m n 1)) := by
  refine ⟨⟨⟨fun z => track z.1 (aug z.2),
    track_cont.comp (continuous_fst.prodMk (aug_cont.comp continuous_snd))⟩,at_start,?_⟩,
    fun t x => (at_base x.val x.property).2 t⟩
  intro x
  change track 1 (aug x) = multiply m n 1 (cut (aug x))
  cases aug x with
  | inl z => exact deform_end (pick z)
  | inr => exact (multiply m n 1).point_eq.symm

lemma detects_at {p r N : ℕ} (hp : p.Prime) (eq : N = p*(r+1))
    (D : Region N) (h : ∀ b : Shape N (2*(r+1)),
      Columns.weight (b.word.take (2*r)) = p*r → D.good b) :
    Function.Injective (res (ZMod p) (deg N (2*(r+1))) (D.totalMap (2*(r+1)))) := by
  subst N
  exact Region.detects hp D h

lemma multiply_inj {p r : ℕ} (hp : p.Prime) (m n : ℕ)
    (hm : m = p*r) (hn : m+n = p*(r+1)) (d : ℕ)
    (hd : deg (m+n) (2*(r+1)) = (d : ℤ)) :
    Function.Injective (EMRepresentSpec.pullH (multiply m n 1) (ZMod p) d) := by
  let k := 2*(r+1)
  let G := ZMod p
  have hi := detects_at hp hn (region m n) (fun b h => prefix_gap b (2*r) (h.trans hm.symm))
  rw [hd] at hi
  have e : res G d ((region m n).totalMap k) =
      res G d (R.map (sectionMap m n k) ≫ push (multiply m n 1)) := by
    have eq : (region m n).totalMap k = R.map (target m n k) := by
      unfold Region.totalMap Region.absMap target
      rw [R.map_comp,R.map_comp,Category.assoc]
      rfl
    rw [eq,show push (multiply m n 1) = R.map (pointed (multiply m n 1)) from rfl,← R.map_comp]
    exact ((Ordinary.homotopy G).2 (homotopy m n k) d).2
  intro x y h
  apply hi
  change res G d ((region m n).totalMap k) x = res G d ((region m n).totalMap k) y
  rw [e,res_comp,res_comp]
  exact congrArg (res G d (R.map (sectionMap m n k))) h

end IndexGeometry.TOP05.JamesColumnProduct.Gap

namespace IndexGeometry.TOP05.JamesColumnProduct
open JamesBonds JamesBonds.Action JamesSplittingSpec
set_option backward.isDefEq.respectTransparency false

lemma cast_inj {m n N p d : ℕ} (e : N = m+n)
    (h : Function.Injective (EMRepresentSpec.pullH (Product.multiply m n 1) (ZMod p) d)) :
    Function.Injective (EMRepresentSpec.pullH (Action.castProduct m n N e) (ZMod p) d) := by
  subst N
  exact h

theorem result : JamesColumnProductSpec.result := by
  apply ofOrdinaryDetection
  intro p hp n
  have h : arity p n + arity p 0 = p*((n+1)+1) := by
    unfold arity
    rw [Nat.mul_succ p (n+1),Nat.mul_one]
  refine cast_inj (m := arity p n) (n := arity p 0) (N := arity p (n+1)) h.symm ?_
  refine Gap.multiply_inj hp (arity p n) (arity p 0) rfl h _ ?_
  rw [h,Charts.Relative.degree_eq hp]
  unfold dim
  rw [Nat.succ_mul (n+1),Nat.one_mul]

end IndexGeometry.TOP05.JamesColumnProduct
