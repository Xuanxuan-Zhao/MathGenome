import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_7

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2600000
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.AlexanderWhitney
open Top03Specs.LocalSingular (postcompose vertex)
open scoped TensorProduct Simplicial
namespace JointTopology.SelfIntersection
open EmbeddingSpec ThomClassSpec ThomSpec LocalSystems BundleOrientationSpec BOrientationSpec
open SmoothManifolds
open ModelData AtlasData BundleOperationsData AbstractTubularData TubeContracts
open GysinTubeEquality ThomIso CupCapSpec
open EmbeddingGysin (toImage)
universe u v w
attribute [local instance] normalTopology
variable {R : Type u} [CommRing R] {m n : ℕ} {P M : Type w}
  [TopologicalSpace P] [TopologicalSpace M]
  {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
  {i : C(P,M)} (N : NormalBundle T S i)
  (D : Comparison.Presentation (normalBundle N)) (O : Orientation D.V)
  (L : System.{u,v} R M)

def zeroPair (V : VBundle ℝ P) : absPair (TopCat.of P) ⟶ punctured V :=
  ⟨(EulerSpec.sectionMap V).map, fun _ h => h.elim⟩

lemma tubeZero (A : TubularNeighborhood N)
    (j : (tubePair i N A).space ⟶ (punctured D.V).space)
    (hj : ∀ z : A.domain, j z = ⟨z.val.proj, D.e z.val.proj z.val.snd⟩) :
    ∃ r : absPair (TopCat.of P) ⟶ tubePair i N A,
      r ≫ chartPair N A = toImage i ∧ r ≫ normalMap N D A j hj = zeroPair D.V ∧
      ∀ t x, radialHomotopy N D A j hj (t,r.map x) = i x := by
  let z : P → A.domain := fun x => ⟨normalZero N x,A.zero_mem x⟩
  have cz : Continuous z := by
    have h : z = fun x => A.homeomorph.symm ⟨i x,A.inclusion_mem ⟨x,rfl⟩⟩ := by
      funext x
      apply A.homeomorph.injective
      rw [Homeomorph.apply_symm_apply]
      exact Subtype.ext (A.zero_eq x)
    rw [h]
    exact A.homeomorph.symm.continuous.comp (i.continuous.subtype_mk _)
  let r : absPair (TopCat.of P) ⟶ tubePair i N A :=
    ⟨TopCat.ofHom ⟨z,cz⟩,fun _ h => h.elim⟩
  refine ⟨r,?_,?_,?_⟩
  · apply PairMap.ext
    ext x
    exact A.zero_eq x
  · apply PairMap.ext
    apply TopCat.ext
    intro x
    change j (z x) = (⟨x,0⟩ : D.V.Total)
    rw [hj]
    exact congrArg (fun v => (⟨x,v⟩ : D.V.Total)) ((D.e x).map_zero)
  · intro t x
    refine Eq.trans ?_ (A.zero_eq x)
    apply congrArg (fun y => (A.homeomorph y).val)
    apply Subtype.ext
    change normalScale N t.val (normalZero N x) = normalZero N x
    simp [normalScale,normalZero]

lemma atZero (f : absPair (TopCat.of P) ⟶ punctured D.V)
    (hf : f = zeroPair D.V)
    (G : ContinuousMap.Homotopy (f.map ≫ foot N D).hom (toImage i).map.hom)
    (hg : ∀ t x, G (t,x) = i x)
    {k : ℕ} (d : cycles R (punctured D.V) (plain N D L) k) :
    ∃ p : Z (res i L) k, p.val.val = restrictAlong (zeroPair D.V).map
        (A := plain N D L) d.val.val ∧
      onH f (K := plain N D L) (radial N D L f (toImage i) G) k
        (Submodule.Quotient.mk d) = Submodule.Quotient.mk p := by
  subst f
  refine ⟨onCycles (zeroPair D.V) (K := plain N D L)
    (radial N D L (zeroPair D.V) (toImage i) G) k d,?_,rfl⟩
  funext s
  let x := vertex s 0
  let y := d.val.val (postcompose (zeroPair D.V).map s)
  have hp : G.evalAt x = Path.refl (i x) := by ext t; exact hg t x
  change transport (X := TopCat.of M) L (.mk (G.evalAt x)) y = y
  rw [hp]
  exact ConcreteCategory.congr_hom (L.map_id ⟨i x⟩) y

section Euler
open EulerSpec
attribute [-instance] AddCommGroup.toIntModule
lemma reducedSection (V : VBundle ℝ P) (W : Orientation V) (hr : 0 < V.rank)
    (l : Lift V) (hl : ∀ x, LiftCompatible V x (l x))
    (a : cycles ℤ (punctured V) (coeff V W) V.rank)
    (b : cycles R (punctured V) (twist V R W.system) V.rank)
    (ha : normalized V W l (Submodule.Quotient.mk a))
    (hb : ThomIsoSpec.reduces V W R a b) :
    ∃ c : Z (X := TopCat.of P) (line V W R) V.rank,
      Submodule.Quotient.mk c = euler V W R hr ∧
      c.val.val = restrictAlong (zeroPair V).map (A := twist V R W.system) b.val.val := by
  obtain ⟨d,hd,ed⟩ := (Euler.restriction V W hr).1 l hl _ ha
    (dropCycles ℤ _ _ _ a) rfl
  obtain ⟨c,hc,ec⟩ := (Euler.images V W R hr).1 d hd
  refine ⟨c,hc,?_⟩
  funext s
  rw [ec,ed]
  obtain ⟨z,hz,hz'⟩ := hb (postcompose (sectionMap V).map s)
  change scalarMap R _ (collapse.hom.app _ (a.val.val (postcompose (sectionMap V).map s))) =
    b.val.val (postcompose (sectionMap V).map s)
  rw [hz,hz']
  let B := W.system.obj ⟨vertex s 0⟩
  let y : B := W.fiber (vertex s 0) z
  change scalarMap R B (collapse.hom.app B (scalarMap ℤ B y)) = scalarMap R B y
  rw [EulerLaws.scalarInv]
  exact congrArg (scalarMap R B) (Iso.inv_hom_id_apply (collapse.app B) y)
end Euler

/-- The first face in the product with a degree-zero class is the whole simplex.
Allow the coefficient modules to live in a different universe from the ring. -/
lemma wholeFace {X : TopCat.{w}} {K : System.{u,v} R X} {q : ℕ} (a : Cochain K q)
    (s : P202Specs.SingularChains.Simplex X q) (h : 0+q ≤ q) :
    readFace a (intervalInclusion 0 q q h) s = a s := by
  have hi : intervalInclusion 0 q q h = 𝟙 _ := by ext j; exact Nat.zero_add _
  rw [hi,readFace,LinearEquiv.symm_apply_eq]
  have step (t : P202Specs.SingularChains.Simplex X q)
      (p : FundamentalGroupoid.mk (vertex s 0) ⟶ FundamentalGroupoid.mk (vertex t 0))
      (ht : t = s) (hp : HEq p (𝟙 (FundamentalGroupoid.mk (vertex s 0)))) :
      a t = K.map p (a s) := by
    subst t
    rw [eq_of_heq hp,K.map_id]
    rfl
  exact step _ (Top03Specs.LocalSingular.simplexArrow (𝟙 _) s)
    (congrArg (fun f : (TopCat.toSSet.obj X).obj (Opposite.op ⦋q⦌) ⟶ _ => f s)
      ((TopCat.toSSet.obj X).map_id _)) (Top03Specs.LocalSingular.simplexArrow_id s)

set_option maxHeartbeats 9500000 in
/-- TOP06-2.7, for every Gysin map constructed as in TOP06-2.6. -/
theorem selfIntersection : SelfIntersectionSpec.selfIntersectionType.{u,v,w} := by
  intro m n P M _ _ T S i hi hc
  refine (EmbeddingGysin.gysin.{u,v,w} T S i hi hc).elim fun N hN => ?_
  refine ⟨N,hN.1,hN.2.1,?_⟩
  intro R _ L D
  have H := hN.2.2 R L
  have hD := H.2 D
  refine ⟨hD.1,?_,?_⟩
  · intro hr
    obtain ⟨hcl,G,hform,hG⟩ := H.1 (hD.1.symm.trans hr)
    refine ⟨⟨G,hcl,hform,hG⟩,?_⟩
    rintro F ⟨_,_,hf⟩ q a
    obtain ⟨c,hc',y,hy,he⟩ := hf q a
    obtain ⟨b,hb,hu⟩ := (EulerLaws.zero D.V hr R).2.1
    refine ⟨y,a,b,he,?_,hb,?_⟩
    · rw [hy,hc']
    intro s
    rw [wholeFace]
    change _ = (show R from b.val.val _) • a.val.val s
    rw [hu,one_smul]
  intro hr O
  constructor
  · obtain ⟨l,hl,U,b,hu,hb,G,hg⟩ := hD.2 hr O
    exact ⟨G,l,hl,U,b,hu,hb,hg⟩
  refine hN.1.elim fun A hA => ?_
  rintro F ⟨l',hl',U',b',hu',hb',_,hf⟩ q a e he
  refine (hf q).elim fun Φ hΦ => hΦ.elim fun E hE => ?_
  refine (hE.2.1 A hA).elim fun j hjm => ?_
  have hj := hjm.1
  have hm := hjm.2
  refine (hE.1 a).elim fun c hc => ?_
  have ec := hc.1
  -- Contract the two orientation lines before comparing the restrictions.
  refine (contractCycle N D O L e c).elim fun d hd => ?_
  refine (tubeZero N D A j hj).elim fun r hR => ?_
  have hh := hR.1
  let W := alongDisk N D r (toImage i) hh hj
  have h := match_disk N D O L e he hm hj r (toImage i) hh W (fun _ _ => rfl) c d hd
  -- The radial homotopy is stationary on the zero section.
  refine (atZero N D L _ hR.2.1 W hR.2.2 d).elim fun p hp => ?_
  refine (Submodule.Quotient.mk_surjective _ (E (Submodule.Quotient.mk c))).elim fun t ht => ?_
  refine (hE.2.2 _ t ((congrArg E hc.2).trans ht.symm)).elim fun y hy => ?_
  refine (reducedSection D.V O hr l' hl' U' b' hu' hb').elim fun b₀ hb₀ => ?_
  refine ⟨y,onCycles (toImage i) (K := L) (𝟙 _) _ t,p,b₀,hy.2,?_,hb₀.1,?_,?_⟩
  · rw [hy.1]; rfl
  · intro s
    rw [hp.1,hb₀.2]
    refine (hd (postcompose (zeroPair D.V).map s)).trans ?_
    rw [ec]
    rfl
  · exact (congrArg (restrictH (toImage i) L _) ht).trans (h.trans hp.2)

end JointTopology.SelfIntersection
