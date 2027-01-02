import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ComplexProjective
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LineClasses
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveRing
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory JointTopology JointTopology.Bundles Projective LineSpaces
open P202Specs.CupProduct P202Specs.ComplexProjectiveRing ProjectiveRingSpec P202.Cellular
open P202Specs.SingularChains P202Specs.CohomologyPairs
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation P202Specs.CompactOrientation
open scoped DirectSum
namespace IndexGeometry.TOP05.ComplexProjective
open ComplexProjectiveSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000
open private stable duality from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineSpaces
open private inc_square local_value from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveLineTransport

private lemma homStable (S : Grass.Schubert.Model ℂ 1) (n k : ℕ) (hk : k ≤ 2*n) :
    IsIso ((homologyFunctor ℤ ℤ (k : ℤ)).map (TopCat.ofHom (stage n))) :=
  stable S ℤ n k (by rw [Complex.finrank_real_complex]; omega)

open P202Specs.UniversalCoefficientsCohomology in
private lemma limitEval (S : Grass.Schubert.Model ℂ 1) (k : ℕ) :
    Function.Bijective (P202Specs.UniversalCoefficientsCohomology.evaluation ℤ ℤ
      (ordinaryComplex ℤ ℤ limitSpace) (k : ℤ)) := by
  let C := ordinaryComplex ℤ ℤ limitSpace
  let j := previousDegree k
  have : Module.Free ℤ (C.homology j) := by
    unfold j
    cases k with
    | zero =>
      have := ModuleCat.subsingleton_of_isZero
        (P202.SingularChains.ordinary_negative_homology ℤ ℤ limitSpace (-1) (by omega))
      change Module.Free ℤ (C.homology (-1))
      exact Module.Free.of_subsingleton _ _
    | succ k =>
      let F := homologyFunctor ℤ ℤ (k : ℤ)
      have := homStable S k k (by omega)
      let e := (F.mapIso (ProjectiveRing.quotientIso k)).toLinearEquiv.trans
        (asIso (F.map (TopCat.ofHom (stage k)))).toLinearEquiv
      have : Module.Free ℤ (F.obj (projectiveSpace k)) :=
        P202.ComplexProjectiveRing.homology_free k k
      exact Module.Free.of_equiv e
  let P := AlgebraicExt.resolutionFamily ℤ (C.homology j)
  have : Subsingleton (actualExt ℤ ℤ C j) :=
    P103.Ch11.VanishingAndFlatness.ext_projective ℤ (C.homology j) ℤ
      Module.Projective.of_free P.val P.property 0
  obtain ⟨α,_,_,ex,surj,_⟩ := (P202.UniversalCoefficientsCohomology.all_degrees ℤ ℤ).1 limitSpace k
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,surj⟩
  intro a ha
  obtain ⟨b,rfl⟩ := (ex a).mp ha
  rw [show b = 0 from Subsingleton.elim _ _,map_zero]

lemma stabilization (S : Grass.Schubert.Model ℂ 1) (n k : ℕ) (hk : k ≤ 2*n) :
    Function.Bijective (restrict n k) :=
  duality ℤ _ _ (TopCat.ofHom (stage n)) k (homStable S n k hk)
    (ProjectiveRing.eval_bijective ℤ n k) (limitEval S k)

private lemma pullComp {A B C : TopCat.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (k : ℕ) (x : H ℤ C k) :
    hPullback ℤ f k (hPullback ℤ g k x) = hPullback ℤ (f ≫ g) k x :=
  ConcreteCategory.congr_hom ((ordinaryCohomologyFunctor ℤ ℤ (k : ℤ)).map_comp g.op f.op).symm x

abbrev inc {n m : ℕ} (h : n ≤ m) := ProjectiveRing.DualLine.inc ℂ h

lemma pullStage {n m : ℕ} (h : n ≤ m) (k : ℕ) (x : H ℤ limitSpace k) :
    hPullback ℤ (TopCat.ofHom (inc h)) k (restrict m k x) = restrict n k x :=
  pullComp (TopCat.ofHom (inc h)) (TopCat.ofHom (stage m)) k x

private lemma odd (i : ℕ) : Subsingleton (H ℤ limitSpace (2*i+1)) := by
  obtain ⟨S,_⟩ := complexCells
  let n := i+1
  have : Subsingleton (cohomology n (2*i+1)) :=
    ModuleCat.subsingleton_of_isZero ((P202.ComplexProjectiveRing.groups n (2*i+1)).2 (by omega))
  have he : Function.Bijective (hPullback ℤ (ProjectiveRing.quotientIso n).hom (2*i+1)) := ConcreteCategory.bijective_of_isIso
    ((ordinaryCohomologyFunctor ℤ ℤ ((2*i+1 : ℕ) : ℤ)).map (ProjectiveRing.quotientIso n).hom.op)
  exact (he.injective.comp (stabilization S n (2*i+1) (by unfold n; omega)).injective).subsingleton

lemma infiniteOfFinite (S : Grass.Schubert.Model ℂ 1) (μ : NaturalCohomologyRing.{0,0} ℤ)
    (v : H ℤ limitSpace 2) (hf : ∀ n, finitePresentation μ n (restrict n 2 v)) :
    infinitePresentation μ v := by
  let := (μ.ring limitSpace).gradedRing
  let := (μ.ring limitSpace).algebra
  intro i
  let := (μ.ring (X ℂ i)).gradedRing
  let := (μ.ring (X ℂ i)).algebra
  obtain ⟨b,hb,hpow⟩ := (hf i).2.2.2 i le_rfl
  have hp : ∃ a : H ℤ limitSpace (2*i),
      (DirectSum.of _ 2 v)^i = DirectSum.of _ (2*i) a := by
    rw [DirectSum.ofPow, show 2*i = i • (2 : ℕ) by simp [smul_eq_mul,Nat.mul_comm]]
    exact ⟨_,rfl⟩
  obtain ⟨a,ha⟩ := hp
  refine ⟨odd i,a,?_,ha⟩
  have ea : restrict i (2*i) a = b := by
    apply DirectSum.of_injective (2*i)
    unfold restrict
    rw [← μ.pullback_homogeneous,← ha,map_pow,μ.pullback_homogeneous]
    exact hpow
  apply ((stabilization S i (2*i) le_rfl).of_comp_iff' _).mp
  simpa only [Function.comp_def,map_zsmul,ea] using hb

private lemma complexMap (n : ℕ) : ComplexMap n (complexEquiv n) :=
  fun v => line_span v

open DiskSpec LinearSignSpec OrientationSpec

private lemma localChartValue (G : Geometry ℂ 1 2) (s : DetData.LocalSigns G.model)
    (o : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth G.model))
    (co : ∀ v, G.coords v 0 = (v 0).re ∧ G.coords v 1 = (v 0).im)
    (pos : ∀ i p, s.sign (G.chart i) (G.smooth i) p = true)
    (matchO : Matches ℤ s o.val)
    (F : ComplexFundamentalData 1) :
    let p := complexEquiv 1 (projectiveOrigin 1)
    absoluteToRelative (localPair CP p) 2
      ((homologyFunctor ℤ ℤ 2).map (forward (complexEquiv 1)) F.fundamental) = o.val p := by
  intro p
  let e := complexEquiv 1
  let L : localPair (P202.ComplexProjective.Space 1) (projectiveOrigin 1) ⟶ localPair CP p :=
    ⟨forward e, fun _ hx eq => hx (e.injective eq)⟩
  obtain ⟨A,hA,g,hg,hl⟩ := ProjectiveRing.positive 1 F
  let c := G.chart (Fin.last 1)
  let x : c.source := ⟨p,(ProjectiveRing.chartAgreement G e (complexMap 1) 0).1⟩
  have hp : (c p).val = 0 := by
    refine (ProjectiveRing.chartAgreement G e (complexMap 1) 0).2.trans ?_
    funext j
    fin_cases j
    · exact (co 0).1
    · exact (co 0).2
  have hc (z : E 2) : e (A.map z) ∈ c.source ∧ (c (e (A.map z))).val = frame 2 z := by
    rw [hA]
    let v : Fin 1 → ℂ := fun j => (z ⟨2*j.val,by omega⟩ : ℂ) + Complex.I * z ⟨2*j.val+1,by omega⟩
    obtain ⟨h1,h2⟩ := ProjectiveRing.chartAgreement G e (complexMap 1) v
    refine ⟨h1,h2.trans ?_⟩
    funext j
    fin_cases j
    · change G.coords v 0 = z 0
      rw [(co v).1]
      simp [v]
    · change G.coords v 1 = z 1
      rw [(co v).2]
      simp [v]
  let B : DiskSpec.punctured 2 ⟶ chartLocalPair c x :=
    ⟨TopCat.ofHom ⟨fun z => ⟨e (A.map z),(hc z).1⟩,
      (e.continuous.comp A.map.hom.continuous).subtype_mk _⟩,
      fun _ h => (A ≫ L).mapsTo h⟩
  have hB : B ≫ centered c x = induced (frame 2) := by
    apply PairMap.ext
    ext z
    change (c (e (A.map z))).val - (c p).val = frame 2 z
    rw [(hc z).2,hp,sub_zero]
  let R := relativeHomologyFunctor ℤ ℤ 2
  obtain ⟨b,hb,ho⟩ := matchO c (G.smooth (Fin.last 1)) x
  rw [pos] at ho
  have eq : R.map B g = b := by
    have hi : IsIso (R.map (centered c x)) := Orientation.centered_iso c x ℤ
    apply (ConcreteCategory.bijective_of_isIso (R.map (centered c x))).injective
    rw [← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,hB]
    refine Eq.trans ?_ (DLinearSign.oriented_eq ℤ (frame 2) 1 ho).symm
    have eg : g = DLinearSign.model ℤ 2 := by
      refine (DLinearSign.oriented_eq ℤ _ _ hg).trans ?_
      change (1 : ℤ) • R.map (𝟙 _) (DLinearSign.model ℤ 2) = _
      rw [one_smul, CategoryTheory.Functor.map_id]; rfl
    rw [eg]
    exact (one_smul ℤ _).symm
  refine (local_value p L F).trans ?_
  have fac : A ≫ L = B ≫ chartInclusion c x := rfl
  change R.map L _ = _
  rw [← hl]
  change R.map L (R.map A g) = _
  rw [← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,fac,
    CategoryTheory.Functor.map_comp,ModuleCat.comp_apply,eq]
  exact hb

private lemma detect {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) {x y : M} {u : N}
    (hx : IsGenerator R x) (hu : IsGenerator R u) (h : f x = u) (k : f y = u) :
    y = x := by
  obtain ⟨z,hz⟩ := hx.2 y
  change z • x = y at hz
  have h1 : z = 1 := by
    apply hu.1
    change z • u = (1 : R) • u
    rw [one_smul,← h,← map_smul,hz,k,h]
  rw [← hz,h1,one_smul]

lemma compareFundamental {g : homology ℤ ℤ (X ℂ 1) 2} (hg : fundamental g)
    (F : ComplexFundamentalData 1) :
    (homologyFunctor ℤ ℤ 2).map (forward (complexEquiv 1)) F.fundamental = g := by
  obtain ⟨G,s,o,co,pos,ho,hg⟩ := hg
  have : CompactSpace CP := G.closed.1
  have : PathConnectedSpace CP := (complexEquiv 1).pathConnectedSpace
  let p := complexEquiv 1 (projectiveOrigin 1)
  let r := absoluteToRelative (localPair CP p) 2
  have hrg : r g = o.val p := by
    have hc : projection (ordinaryFunctor ℤ ℤ) (supportedPair CP Set.univ) ≫
        relativeMap (ordinaryFunctor ℤ ℤ) (pointMap (Set.mem_univ p)) =
        projection (ordinaryFunctor ℤ ℤ) (localPair CP p) := by
      have h := projection_map (ordinaryFunctor ℤ ℤ) (pointMap (Set.mem_univ p))
      change _ = (ordinaryFunctor ℤ ℤ).map (𝟙 (X ℂ 1)) ≫ _ at h
      rw [(ordinaryFunctor ℤ ℤ).map_id,Category.id_comp] at h
      exact h
    unfold r absoluteToRelative
    rw [← hc,HomologicalComplex.homologyMap_comp]
    exact hg p (Set.mem_univ p)
  let y := (homologyFunctor ℤ ℤ 2).map (forward (complexEquiv 1)) F.fundamental
  have hy : r y = o.val p := localChartValue G s o co pos ho F
  exact detect r (Orientation.top ℤ 2 CP (forgetSmooth G.model) o g hg)
    (o.property.1 p) hrg hy

lemma finiteOfPositive (μ : NaturalCohomologyRing.{0,0} ℤ) (v : H ℤ limitSpace 2)
    {g : homology ℤ ℤ (X ℂ 1) 2} (hg : fundamental g) (ev : eval (restrict 1 2 v) g = 1)
    (n : ℕ) : finitePresentation μ n (restrict n 2 v) := by
  let e := complexEquiv n
  obtain ⟨w,a,hw,ha,ht,hb⟩ := ProjectiveRing.complex μ n e (complexMap n)
  have eq : restrict n 2 v = w := by
    apply ProjectiveRing.complex_detection n _ w e (μ.ring _) hw
    intro h F
    rw [pullComp,← inc_square h e (complexMap n) (inc h) (fun _ => rfl),
      ← pullComp,pullStage]
    refine (ProjectiveRing.DualLine.nat_eval (forward (complexEquiv 1)) 2
      (restrict 1 2 v) F.fundamental).trans ?_
    refine (congrArg (eval (restrict 1 2 v)) (compareFundamental hg F)).trans ?_
    exact ev
  rw [eq]
  exact ⟨⟨e,complexMap n,hw⟩,⟨a,ha⟩,ht,hb⟩

theorem calculation : ComplexProjectiveSpec.calculation := by
  obtain ⟨S,_⟩ := complexCells
  obtain ⟨_,_,a,c,hc,laws,g,hg,_,ev,dual⟩ := LineClasses.classification
  refine ⟨P202.CupProduct.cohomologyRing ℤ,⟨S⟩,stabilization S,a,c,hc,laws,
    ⟨g,hg,ev⟩,?_,?_,?_⟩
  · intro T ht h
    obtain ⟨_,_,d,values,pulls,_⟩ := dual T ht h
    exact ⟨d,by intro; exact values.2,by intro n _; exact pulls (stage n)⟩
  · intro n m h
    refine ⟨inc h,fun _ => rfl,pullStage h 2 (-a),?_⟩
    intro k hk
    apply (Function.Bijective.of_comp_iff _ (stabilization S m k (by omega))).mp
    have eq : (hPullback ℤ (TopCat.ofHom (inc h)) k) ∘ (restrict m k) = restrict n k :=
      funext (pullStage h k)
    rw [eq]
    exact stabilization S n k hk
  · intro μ
    have hf := finiteOfPositive μ (-a) hg ev
    exact ⟨hf,infiniteOfFinite S μ (-a) hf⟩

end IndexGeometry.TOP05.ComplexProjective
