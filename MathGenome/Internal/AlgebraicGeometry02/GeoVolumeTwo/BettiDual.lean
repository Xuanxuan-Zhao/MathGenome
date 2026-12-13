import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiDual
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiFundamental
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.PoincareDuality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry HomologicalComplex Topology Set
open scoped TensorProduct
open P202Specs P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.LocalOrientation P202Specs.RelativeFundamentalClass
open P202Specs.CohomologyPairs P202Specs.CompactSupport P202Specs.PoincareDuality
open GeoVolumeTwo.Analytification
namespace GeoVolumeTwo.Betti.Dual
open Fundamental
variable {X Y Z : Variety} {P Q : Pair.{0}} {M : Model X P} {N : Model Y Q} {n m : ℕ}

theorem pushforwardThm : pushforward := by
  intro X Y P Q M N n m D E f j
  refine ⟨(E.atDegree j).symm.toLinearMap.comp
    ((Betti.push f j).comp (D.atDegree j).toLinearMap), ?_, ?_⟩
  · intro a
    exact (E.atDegree j).apply_symm_apply _
  · intro g hg
    apply LinearMap.ext
    intro a
    exact (E.atDegree j).injective ((hg a).trans ((E.atDegree j).apply_symm_apply _).symm)

theorem classes_of_cycles (hc : cycles) : cycleClass := by
  intro X P M n D d I F
  obtain ⟨c,hc,hu⟩ := hc P d I F
  let e := D.atDegree (2*d : ℕ)
  refine ⟨e.symm.toLinearMap.comp c, ?_, ?_⟩
  · intro i a
    obtain ⟨z,hz,he⟩ := hc i a
    exact ⟨z,hz,(e.apply_symm_apply _).trans he⟩
  · intro g hg
    have he := hu (e.toLinearMap.comp g) hg
    apply LinearMap.ext
    intro a
    apply e.injective
    exact (DFunLike.congr_fun he a).trans (e.apply_symm_apply _).symm

abbrev pr (P : Pair.{0}) := RelativeSingularChains.projection (ordinaryFunctor ℚ ℚ) P

lemma local_projection (h : IsEmpty P.sub)
    (u : SingularChains.homology ℚ ℚ P.space (2*n : ℕ)) (t : Points X) :
    absoluteLocalValues ℚ (2*n) u (M.incl t) =
      valueAt M n (homologyMap (pr P) _ u) t := by
  cases P with
  | mk T B =>
    have e : B = (univ : Set T)ᶜ := by
      ext x
      exact iff_of_false (fun hx => h.false ⟨x,hx⟩) (fun hx => hx trivial)
    subst B
    rfl

lemma build (M : Model X P) (n : ℕ) (h : IsEmpty P.sub)
    (A : Manifold (2*n) P.space) (z : H P (2*n : ℕ)) (hz : Positive M n z)
    (gen : ∀ t, IsGenerator ℚ (valueAt M n z t)) : Nonempty (PD M n) := by
  have : CompactSpace P.space := M.compact
  let e := fun j => (P202.LocalOrientation.emptySubspaceHomologyIso ℚ P j).toLinearEquiv
  let u := (e (2*n : ℕ)).symm z
  have hu : homologyMap (pr P) _ u = z := (e _).apply_symm_apply z
  have loc (t : Points X) : absoluteLocalValues ℚ (2*n) u (M.incl t) = valueAt M n z t := by
    rw [local_projection (M := M) h,hu]
  have ho : IsOrientation ℚ A (absoluteLocalValues ℚ (2*n) u) := by
    apply (P202.RelativeFundamentalClass.absoluteLocalValues_isOrientation_iff ℚ A u).mpr
    intro x
    have hx : x ∈ range M.incl := M.image.symm ▸
      (show x ∈ P.subspaceᶜ from fun a => h.false ⟨x,a⟩)
    obtain ⟨t,rfl⟩ := hx
    rw [loc]
    exact gen t
  let o : Orientation ℚ A := ⟨_,ho⟩
  obtain ⟨d⟩ := P202.CompactSupport.construction.{0,0} ℚ
  obtain ⟨hf,μ,hμ,rep⟩ :=
    P202.PoincareDuality.compactIdentification ℚ d _ P.space A o isCompact_univ
  have eq : μ = u := P202.RelativeFundamentalClass.absolute_eq_of_local_eq ℚ A
    isCompact_univ (fun x => hμ x trivial)
  subst μ
  let f := fun p => LinearEquiv.ofBijective _ (hf p)
  let g := fun p => LinearEquiv.ofBijective _ (P202.PoincareDuality.duality ℚ d _ P.space A o p)
  refine ⟨⟨h,z,hz,A,o,loc,d,fun p => (f p).symm.trans ((g p).trans (e _)),?_,?_⟩⟩
  · intro p a
    exact congrArg ((g p).trans (e _)) ((f p).symm_apply_apply a)
  intro B p a
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective
    ((ordinaryCochains ℚ ℚ P.space).homologyπ (p : ℤ))).mp inferInstance a
  obtain ⟨c,hc⟩ := (ModuleCat.epi_iff_surjective
    ((ordinaryComplex ℚ ℚ P.space).homologyπ (2*n : ℕ))).mp inferInstance u
  obtain ⟨w,hw,ew⟩ := rep p a c hc
  have hz' : z = (ordinary ℚ ℚ P).homologyπ _ (cyclesMap (pr P) _ c) := by
    rw [← hu,← hc]
    exact congrArg (fun l => l c) (homologyπ_naturality (pr P) _)
  obtain ⟨v,hv,ev⟩ := B.absolute_represents P p (2*n : ℕ) a (cyclesMap (pr P) _ c)
    _ (congrArg (fun l => l c) (cyclesMap_i (pr P) _)).symm
  refine (congrArg (e _) ew).trans ?_
  rw [hz',ev]
  refine (congrArg (fun l => l w) (homologyπ_naturality (pr P) _)).trans ?_
  apply congrArg (fun y => (ordinary ℚ ℚ P).homologyπ _ y)
  apply (ModuleCat.mono_iff_injective ((ordinary ℚ ℚ P).iCycles _)).mp inferInstance
  exact (congrArg (fun l => l w) (cyclesMap_i (pr P) _)).trans
    ((congrArg ((pr P).f _) hw).trans hv.symm)

open P202Specs.AlexanderWhitney

lemma shift_act (A : CapProducts.PairProducts.{0,0} ℚ) (P : Pair.{0})
    (p k : ℕ) (a : Co P p) (x : H P (p+k : ℕ)) :
    shift P (show ((p+k : ℕ) : ℤ)-p = k by omega)
      (A.absolute P p (p+k : ℕ) (a ⊗ₜ[ℚ] x)) = act A P p k a x := by
  unfold act
  exact shift_apply P (show ((p+k : ℕ) : ℤ)-p = k by omega) _
where
  shift_apply (T : Pair.{0}) {i j : ℤ} (h : i = j) (x : H T i) :
      shift T h x = (h ▸ x : H T j) := by subst j; rfl

lemma cap_product (A : CapProducts.PairProducts.{0,0} ℚ)
    (R : CupProduct.NaturalCohomologyRing.{0,0} ℚ) (C : Cross.{0}) (P Q : Pair.{0})
    (r s t p q k l : ℕ) (hr : p+k = r) (hs : q+l = s) (ht : r+s = t)
    (x : H P r) (y : H Q s) (z : H (box P Q).unionPair t)
    (hz : HEq (cross C P Q r s x y) z) (a : Co P p) (b : Co Q q) :
    HEq (A.absolute (box P Q).unionPair (p+q) t
      ((R.ring (productSpace P.space Q.space)).product p q
        (CupProduct.hPullback ℚ (firstProjection P.space Q.space) p a)
        (CupProduct.hPullback ℚ (secondProjection P.space Q.space) q b) ⊗ₜ[ℚ] z))
      (((-1 : ℚ)^(q*k)) • cross C P Q k l
        (shift P (by omega) (A.absolute P p r (a ⊗ₜ[ℚ] x)))
        (shift Q (by omega) (A.absolute Q q s (b ⊗ₜ[ℚ] y)))) := by
  subst t r s
  rw [← eq_of_heq hz,shift_act,shift_act]
  exact capCrossThm A R C P Q p q k l a b x y

lemma models_of_realization (hr : realization) : models := by
  intro X hx
  have : IsProper X.hom :=
    SchemeFoundations.ProjectiveMorphismCalculus.isProper_of_classicallyProjective _ hx
  refine ⟨⟨inferInstance,inferInstance,inferInstance⟩,?_⟩
  obtain ⟨n,f,hf,he⟩ := hx
  let i : X ⟶ projectiveSpace base n := Over.homMk f he
  have : IsClosedImmersion i.left := hf
  let K := range i.left.base
  have hK : IsClosed K := i.left.isClosedEmbedding.isClosed_range
  obtain ⟨M,_⟩ := hr X n i inferInstance K ∅ hK isClosed_empty (by simp [K])
  have sur : Function.Surjective M.incl := by
    intro t
    change t ∈ range M.incl
    rw [M.image]
    exact fun h => h
  have : CompactSpace (Supports.algebraicPair K ∅).space := M.compact
  have : T2Space (Supports.algebraicPair K ∅).space := M.separated
  let e := M.embedding.toIsEmbedding.toHomeomorphOfSurjective sur
  obtain ⟨r,L,B,a,ha⟩ := M.finite
  have hp : Polyhedral (full X) := by
    refine ⟨r,L,B,e.trans a,?_⟩
    ext x
    change x ∈ (univ : Set (Points X))ᶜ ↔ e x ∈ a ⁻¹' B.carrier L
    rw [← ha]
    exact iff_of_false (fun h => h trivial) (fun h => h)
  exact ⟨⟨e.symm.compactSpace, e.isEmbedding.t2Space, hp, id, IsOpenEmbedding.id,
    by simp [supportedPair]⟩,fun _ => rfl⟩

open ComplexPoints ComplexPoints.Holomorphic ComplexPoints.Holomorphic.Descent

def manifoldOfCharts (M : Model X P) (d : ℕ) (h : IsEmpty P.sub)
    (hx : good X) (hs : SmoothOfRelativeDimension d X.hom)
    (r : Fundamental.E d ≃ₜ Coordinate (2*d)) : Manifold (2*d) P.space := by
  have : Fact (good X) := ⟨hx⟩
  have : SecondCountableTopology (Points X) := (smoothCharts X d hx hs).2.1
  let e := M.embedding.toIsEmbedding.toHomeomorphOfSurjective (by
    intro t
    change t ∈ range M.incl
    rw [M.image]
    exact fun a => h.false ⟨t,a⟩)
  refine ⟨M.separated,e.symm.isEmbedding.secondCountableTopology,univ,?_⟩
  intro y
  obtain ⟨c,_,hc⟩ := Analytic.adapted_cover functor affine_sheaf etale_comparison X d hs (e.symm y)
  exact ⟨e.symm.toOpenPartialHomeomorph.trans (c.trans r.toOpenPartialHomeomorph),
    trivial,trivial,hc,trivial⟩

lemma products_of_orientation (orient :
    ∀ {X Y Z : Variety} (f : Z ⟶ X) (g : Z ⟶ Y) {P Q : Pair.{0}}
    {M : Model X P} {N : Model Y Q} {L : Model Z (box P Q).unionPair}
    {n m : ℕ} (D : PD M n) (E : PD N m) (F : PD L (n+m)),
    good X → good Y → good Z → SmoothOfRelativeDimension n X.hom →
    SmoothOfRelativeDimension m Y.hom → SmoothOfRelativeDimension (n+m) Z.hom →
    IsPullback f.left g.left X.hom Y.hom →
    (∀ t, L.incl t = (M.incl (Analytification.push f t),N.incl (Analytification.push g t))) →
    ∀ C : Cross.{0}, HEq (cross C P Q (2*n) (2*m) D.top E.top) F.top) : products := by
  intro X Y Z f g P Q M N L n m D E F hx hy hz sx sy sz h hl C
  have ht := orient f g D E F hx hy hz sx sy sz h hl C
  refine ⟨ht,?_⟩
  intro R p q k l hp hq a b
  obtain ⟨A⟩ := P202.CapProducts.pairProducts.{0,0} ℚ
  rw [F.cap A,D.cap A,E.cap A]
  exact cap_product A R C P Q _ _ _ p q k l hp hq (by omega) D.top E.top F.top ht a b

theorem modelsThm : models := models_of_realization realizationThm
theorem cycleClassThm : cycleClass := classes_of_cycles cyclesThm

open ComplexOrientation SimplexLocal ProductOrientation

lemma positive_generator (M : Model X P) (d : ℕ) (hx : good X)
    (hs : SmoothOfRelativeDimension d X.hom)
    {z : H P (2*d : ℕ)} (hz : Positive M d z) (t : Points X) :
    IsGenerator ℚ (valueAt M d z t) := by
  have : T2Space P.space := M.separated
  obtain ⟨U,j,p,hu,hj,⟨x,rfl⟩,hp⟩ := (smoothCharts X d hx hs).2.2 t
  obtain ⟨V,ho,hxv,hg⟩ := coord_patch p hu hp x
  let y : V := ⟨x,hxv⟩
  have hf := M.embedding.comp ((openMaps j hj).comp ho.isOpenEmbedding_subtypeVal)
  obtain ⟨w,hw,hr⟩ := hz U j p hj hp V y hf hg
  rw [← hw]
  apply (generator_of_iso _ _ _ (at_bijective hf y _ rfl (2*d))).mpr
  apply (generator_of_iso _ _ w (at_bijective hg y _ rfl (2*d))).mp
  exact (Relative.cls_rep hr) ▸ standard_generator d _

theorem dualityThm : duality := by
  intro X P M n hx hs h
  obtain ⟨z,hz,_⟩ := smoothThm X P M n hx hs
  exact build M n h (manifoldOfCharts M n h hx hs (realModel n)) z hz
    (positive_generator M n hx hs hz)

open RegularOpen
open private makeProduct mapBoth productCoordinates from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiRegularOpen

theorem productsThm : products := by
  apply products_of_orientation
  intro X Y Z f g P Q M N L n m D E F hx hy hz sx sy sz h hl C
  refine (reindex_heq (P := (box P Q).unionPair) (show 2*n+2*m = 2*(n+m) by omega)
    (cross C P Q (2*n) (2*m) D.top E.top)).trans (heq_of_eq ?_)
  apply smooth_detection L _ hz sz
  intro w
  obtain ⟨U,a,p,hu,ha,⟨x,hx'⟩,hp⟩ := (smoothCharts X n hx sx).2.2 (Analytification.push f w)
  obtain ⟨V,b,q,hv,hb,⟨y,hy'⟩,hq⟩ := (smoothCharts Y m hy sy).2.2 (Analytification.push g w)
  obtain ⟨T,u,v,ht⟩ := makeProduct U V
  obtain ⟨c,hc,cf,cg⟩ := mapBoth @IsOpenImmersion u v f g ht h a b ha hb
  obtain ⟨r,hr,coords⟩ := productCoordinates u v ht p q hp hq
  obtain ⟨t,he⟩ := (product_bijective u v ht).surjective (x,y)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hw : Analytification.push c t = w := by
    apply (product_bijective f g h).injective
    apply Prod.ext
    · exact (ComplexPoints.push_comp c f t).symm.trans
        (by rw [cf, ComplexPoints.push_comp]; exact hx')
    · exact (ComplexPoints.push_comp c g t).symm.trans
        (by rw [cg, ComplexPoints.push_comp]; exact hy')
  rw [← hw]
  exact chart_product f g M N L hl C D.positive E.positive F.positive a b c u v p q r
    hu hv ha hb hc ht cf cg hp hq hr coords t

/-- The empty boundary of a projective model allows all analytified morphisms. -/
lemma full_empty (X : Variety) : IsEmpty (full X).sub :=
  ⟨fun x => x.property trivial⟩

def onPoints (f : X ⟶ Y) : full X ⟶ full Y :=
  ⟨TopCat.ofHom ⟨Analytification.push f,ComplexPoints.continuousMaps f⟩,
    fun _ h => (h trivial).elim⟩

theorem projectiveDuality (hx : projective X) (hs : SmoothOfRelativeDimension n X.hom) :
    ∃ M : Model X (full X), (∀ t, M.incl t = t) ∧ Nonempty (PD M n) := by
  obtain ⟨h,M,hm⟩ := modelsThm X hx
  exact ⟨M,hm,dualityThm X _ M n h hs (full_empty X)⟩

/-- Specialize the cycle generators to projective integral subvarieties. -/
theorem projectiveCycleClass {B : Model Y (full Y)} (D : PD B m)
    (I : Type) (V : I → Variety) (f : ∀ i, V i ⟶ Y)
    (hp : ∀ i, projective (V i)) (hd : ∀ i, IntegralDim (V i) n) :
    ∃ (T : ∀ i, Model (V i) (full (V i))), (∀ i t, (T i).incl t = t) ∧
      ∃! cl : (I →₀ ℚ) →ₗ[ℚ] Co (full Y) (((2*m : ℕ) : ℤ)-(2*n : ℕ)),
        ∀ i a, ∃ z, Positive (T i) n z ∧
          D.atDegree (2*n : ℕ) (cl (Finsupp.single i a)) =
            a • Betti.push (onPoints (f i)) (2*n : ℕ) z := by
  choose T ht using fun i => (modelsThm _ (hp i)).2
  exact ⟨T,ht,cycleClassThm D n I (fun i => ⟨V i,hd i,_,T i,onPoints (f i)⟩)⟩

/-- The product used by the external product formula itself carries duality. -/
theorem productDuality (f : Z ⟶ X) (g : Z ⟶ Y) (D : PD M n) (E : PD N m)
    (hx : good X) (hy : good Y) (sx : SmoothOfRelativeDimension n X.hom)
    (sy : SmoothOfRelativeDimension m Y.hom) (h : IsPullback f.left g.left X.hom Y.hom) :
    ∃ (L : Model Z (box P Q).unionPair) (F : PD L (n+m)),
      (∀ t, L.incl t = (M.incl (Analytification.push f t),N.incl (Analytification.push g t))) ∧
      ∀ C : Cross.{0}, HEq (cross C P Q (2*n) (2*m) D.top E.top) F.top := by
  obtain ⟨L,hl⟩ := productModelThm X Y Z f g P Q M N hx hy h
  have hz := AffineJointProduct.productGood f g hx hy h
  have sz : SmoothOfRelativeDimension (n+m) Z.hom := by
    have : SmoothOfRelativeDimension n g.left := MorphismProperty.of_isPullback h sx
    rw [← Over.w g]
    infer_instance
  have he : IsEmpty (box P Q).unionPair.sub :=
    ⟨fun x => x.property.elim (fun a => D.empty.false ⟨_,a⟩) (fun b => E.empty.false ⟨_,b⟩)⟩
  obtain ⟨F⟩ := dualityThm Z _ L _ hz sz he
  exact ⟨L,F,hl,fun C => (productsThm f g D E F hx hy hz sx sy sz h hl C).1⟩

end GeoVolumeTwo.Betti.Dual
