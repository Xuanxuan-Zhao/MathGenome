import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.RelativeSingularChains
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.RingTheory.Flat.TorsionFree
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import Mathlib.Algebra.Homology.QuasiIso
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStablePrincipal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStiefelConn
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BPrincipalRange
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
namespace JointTopology.Bundles.StablePrincipal
open Grass Frames FiniteSmooth Submodule
open scoped RealInnerProductSpace
variable {n : ℕ}
private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev O (n : ℕ) := V n ≃ₗᵢ[ℝ] V n
private abbrev coordinates (n : ℕ) : V n ≃ₗ[ℝ] Std ℝ n :=
  WithLp.linearEquiv 2 ℝ _

private lemma pair (x y : V n) : pairing x.ofLp y.ofLp = inner ℝ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private def detO : O n →* ℝˣ where
  toFun a := LinearEquiv.det a.toLinearEquiv
  map_one' := map_one LinearEquiv.det
  map_mul' a b := map_mul LinearEquiv.det a.toLinearEquiv b.toLinearEquiv

private def rot (a : O n) (h : detO a = 1) : rotationGroup n :=
  ⟨⟨(coordinates n).symm.trans (a.toLinearEquiv.trans (coordinates n)), by
      intro x y
      exact (pair (a ((coordinates n).symm x)) (a ((coordinates n).symm y))).trans
        ((a.inner_map_map _ _).trans (pair ((coordinates n).symm x) ((coordinates n).symm y)).symm)⟩,
    (LinearEquiv.det_conj a.toLinearEquiv (coordinates n)).trans h⟩

private def R (v : V n) : O n := (ℝ ∙ v)ᗮ.reflection

private lemma detR (v : V n) (h : v ≠ 0) : detO (R v) = -1 := by
  change LinearEquiv.det (ℝ ∙ v)ᗮ.reflection.toLinearEquiv = _
  rw [linearEquiv_det_reflection, orthogonal_orthogonal, finrank_span_singleton h, pow_one]

private lemma zeroR : R (0 : V n) = 1 := by
  apply LinearIsometryEquiv.ext
  intro x
  apply reflection_mem_subspace_eq_self
  simp

/-- Moving the normal of the first reflection keeps the product in SO.
Continuity is checked in the matrix topology of the frame group. -/
private lemma joinR (hn : 1 < n) (a : O n) (u v : V n) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : detO (R u * a) = 1) (h' : detO (R v * a) = 1) :
    Joined (rot _ h) (rot _ h') := by
  let S : Set (V n) := {0}ᶜ
  have H (w : S) : detO (R w.val * a) = 1 := by
    rw [map_mul, detR _ w.property]
    rwa [map_mul, detR _ hu] at h
  let f : S → rotationGroup n := fun w => rot _ (H w)
  have c : Continuous f := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    apply continuous_matrix
    intro i j
    let x := a ((coordinates n).symm (Pi.single j 1))
    change Continuous fun w : S => (R w.val x) i
    simp only [R,reflection_orthogonal_apply,reflection_singleton_apply]
    apply (PiLp.continuous_apply 2 _ i).comp
    have nz (w : S) : ‖w.val‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr w.property)
    exact (((((continuous_subtype_val.inner continuous_const).div
      (continuous_subtype_val.norm.pow 2) nz).smul continuous_subtype_val).const_smul
        (2 : ℕ)).sub continuous_const).neg
  have p : IsPathConnected S := isPathConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by simpa [V] using hn)) _
  exact (p.joinedIn u hu v hv).joined_subtype.map c

/-- Move the first two nonzero normals together and cancel the two reflections. -/
private lemma productJoined (hn : 1 < n) (l : List (V n))
    (h : detO (l.map R).prod = 1) : Joined (rot _ h) 1 := by
  match l with
  | [] => exact Joined.refl _
  | [u] =>
    by_cases hu : u = 0
    · subst u
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,zeroR,mul_one] at *
      exact Joined.refl _
    · simp [detR u hu] at h
  | u :: v :: l =>
    by_cases hu : u = 0
    · subst u
      revert h
      simp only [List.map_cons,List.prod_cons,zeroR,one_mul]
      intro h
      exact productJoined hn (v :: l) h
    by_cases hv : v = 0
    · subst v
      revert h
      simp only [List.map_cons,List.prod_cons,zeroR,one_mul]
      intro h
      exact productJoined hn (u :: l) h
    let a := R v * (l.map R).prod
    have he : R v * a = (l.map R).prod := by
      unfold a R
      rw [← mul_assoc,reflection_mul_reflection,one_mul]
    have hd : detO (R v * a) = 1 := by
      change detO (R u * a) = 1 at h
      rw [map_mul,detR v hv]
      rwa [map_mul,detR u hu] at h
    apply (joinR hn a u v hu hv h hd).trans
    revert hd
    rw [he]
    intro hd
    exact productJoined hn l hd
termination_by l.length

/-- Cartan–Dieudonné in Euclidean coordinates, transported to the group acting on frames. -/
theorem rotationConnected (hn : 1 < n) : PathConnectedSpace (rotationGroup n) := by
  have j (g : rotationGroup n) : Joined g 1 := by
    let b := ((coordinates n).trans g.val.val).trans (coordinates n).symm
    have hb (x y : V n) : inner ℝ (b x) (b y) = inner ℝ x y :=
      (pair (b x) (b y)).symm.trans ((g.val.property x.ofLp y.ofLp).trans (pair x y))
    let a := b.isometryOfInner hb
    have h : detO a = 1 :=
      (LinearEquiv.det_conj g.val.val (coordinates n).symm).trans g.property
    change Joined (rot a h) 1
    obtain ⟨l,_,e⟩ := a.reflections_generate_dim
    revert h
    rw [e]
    intro h
    exact productJoined hn l h
  exact ⟨⟨1⟩,fun x y => (j x).trans (j y).symm⟩

theorem groups : groupsType := by
  intro m hm
  let := rotationConnected (n := 2) (by decide)
  exact ⟨rotationConnected (by omega), inferInstance⟩
open P202Specs.Topology P202.Topology Specs.Geo0702.Core.Principal
open P202Specs.CohomologyPairs

private theorem finiteConn {m N : ℕ} (hm : 0 < m) (hk : 1 ≤ N - 2*m - 1) :
    PathConnectedSpace (Stiefel ℝ (2*m) ↑N) ∧
    ∀ i : ℕ, i < N - 2*m - 1 → ∀ x : Stiefel ℝ (2*m) ↑N,
      Subsingleton (HigherPi (i+1) _ x) := by
  have h : Homotopy.HSphereConn.Spec.ConnectedBelow (N-2*m) (Stages.V ℝ N (2*m)) := by
    generalize he : 2*m = r at *
    cases r with
    | zero => omega
    | succ r => exact (Stages.prove_realStages N r (by omega)).2
  obtain ⟨e,_⟩ := Stages.prove_comparison ℝ N (2*m)
  let := h.2.1 (by omega)
  refine ⟨e.symm.surjective.pathConnectedSpace e.symm.continuous,?_⟩
  intro i hi x
  let P : PointedHomotopyEquivalence _ _ x (e x) := {
    forward := ⟨⟨e,e.continuous⟩,rfl⟩
    backward := ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_apply x⟩
    left := by
      unfold PointedMap.BasedHomotopy
      simp [PointedMap.comp,PointedMap.id]
      exact ContinuousMap.HomotopyRel.refl _ _
    right := by
      unfold PointedMap.BasedHomotopy
      simp [PointedMap.comp,PointedMap.id]
      exact ContinuousMap.HomotopyRel.refl _ _ }
  obtain ⟨E,_⟩ := higherPointedEquivalence i _ _ _ _ P
  exact ⟨fun _ _ => E.injective ((h.2.2 i (by omega) (e x)).elim _ _)⟩

private def PiRange {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (k : ℕ) (f : C(X,Y)) : Prop :=
  ∀ x : X, let l : PointedMap X Y x (f x) := ⟨f,rfl⟩
           (∀ i : ℕ, i < k → Function.Bijective (higherInduced i l)) ∧
           Function.Surjective (higherInduced k l)

open JointTopology.Homotopy
open HRel.Spec HReplacements.Spec
section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {k : ℕ}

private abbrev atPi (f : C(X,Y)) (x : X) (i : ℕ) :=
  higherInduced i (⟨f,rfl⟩ : PointedMap X Y x (f x))

private lemma piComp (f : C(X,Y)) (g : C(Y,Z)) (x : X) (i : ℕ) :
    ⇑(atPi (g.comp f) x i) = (atPi g (f x) i) ∘ (atPi f x i) :=
  congrArg DFunLike.coe (higherInduced_comp i
    (⟨f,rfl⟩ : PointedMap X Y x (f x)) (⟨g,rfl⟩ : PointedMap Y Z (f x) (g (f x))))

private lemma preWeak (f : C(X,Y)) (g : C(Y,Z)) (hf : IsWeakHomotopyEquivalence f)
    (hg : PiRange k g) : PiRange k (g.comp f) := by
  intro x
  refine ⟨fun i hi => ?_,?_⟩
  · change Function.Bijective (atPi (g.comp f) x i)
    rw [piComp]
    exact ((hg _).1 i hi).comp (hf.2 i x)
  · change Function.Surjective (atPi (g.comp f) x k)
    rw [piComp]
    exact (hg _).2.comp (hf.2 k x).surjective

private lemma cancelWeak (f : C(X,Y)) (g : C(Y,Z)) (hg : IsWeakHomotopyEquivalence g)
    (h : PiRange k (g.comp f)) : PiRange k f := by
  intro x
  refine ⟨fun i hi => ?_,?_⟩
  · apply ((hg.2 i (f x)).of_comp_iff' _).mp
    exact (piComp f g x i) ▸ (show Function.Bijective (atPi (g.comp f) x i) from (h x).1 i hi)
  · apply Function.Surjective.of_comp_left _ (hg.2 k (f x)).injective
    exact (piComp f g x k) ▸ (show Function.Surjective (atPi (g.comp f) x k) from (h x).2)

private lemma simpleOfWeak (f : C(X,Y)) (hf : IsWeakHomotopyEquivalence f)
    (hy : Simple Y) : Simple X := by
  let := hy.1
  refine ⟨pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨?_,⟨fun _ _ => hf.1.injective (Subsingleton.elim _ _)⟩⟩,
    fun x => ⟨fun _ _ => (hf.2 0 x).injective ((hy.2 _).elim _ _)⟩⟩
  exact ⟨(hf.1.surjective (ZerothHomotopy.mk (Classical.arbitrary Y))).choose⟩

/-- Exactness uses surjectivity in degree i+1 and injectivity one degree lower.
For relative paths the lower term consists of path components. -/
private lemma relConn (A : Set X) (ha : PathConnectedSpace A) (hx : PathConnectedSpace X)
    (hp : PiRange k (⟨Subtype.val,continuous_subtype_val⟩ : C(A,X))) :
    relativeConnected (k+1) A := by
  refine ⟨fun z => ⟨Classical.arbitrary A,PathConnectedSpace.joined _ _⟩,?_⟩
  intro i hi a
  have sur : Function.Surjective (higherInduced i (C1_4.Spec.incl a)) := by
    rcases (show i ≤ k by omega).eq_or_lt with h|h
    · subst i; exact (hp a).2
    exact ((hp a).1 i h).surjective
  have all (r : relativePi i A a) : r = constantClass i A a := by
    have hr : r ∈ Set.range (C1_2.inc i A a) := by
      cases i with
      | zero => exact (HPairLow.exact_relative _ C1_2.incFormula r).mpr (Subsingleton.elim _ _)
      | succ j =>
        apply ((C1_4.exactGroups X A a j).2.2 _ C1_2.incFormula r).mpr
        apply (show Function.Injective (higherInduced j (C1_4.Spec.incl a)) from
          ((hp a).1 j (by omega)).injective)
        rw [map_one]
        exact (C1_4.atSubspace _).mp ⟨r,rfl⟩
    obtain ⟨b,rfl⟩ := hr
    exact ((C1_4.exactGroups X A a i).2.1 _ C1_2.incFormula b).mp (sur b)
  exact ⟨fun r s => (all r).trans (all s).symm⟩
end
open CategoryTheory CategoryTheory.Limits HomologicalComplex P202Specs.SingularChains
open AlgebraicTopology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private abbrev extR : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℝ :=
  ModuleCat.extendScalars (Int.castRingHom ℝ)

private instance flatR : PreservesFiniteLimits extR :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (show (algebraMap ℤ ℝ).Flat from RingHom.flat_algebraMap_iff.mpr inferInstance)

private instance addR : extR.Additive := Functor.additive_of_preserves_binary_products _

/- Free modules commute with extension of scalars by uniqueness of left adjoints.
Whisker the resulting natural isomorphism with the singular simplicial set. -/
open SimplicialObject Functor in
private def extChains :
    chainFunctor.{0,0,0} ℤ ℤ ⋙ extR.mapHomologicalComplex (.down ℕ) ≅ chainFunctor ℝ ℝ := by
  have e : finsuppFunctor.{0,0,0} ℤ ℤ ⋙ extR ≅ finsuppFunctor ℝ ℝ :=
    Adjunction.leftAdjointUniq
      ((ModuleCat.adj ℤ).comp (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℝ)))
      (ModuleCat.adj ℝ)
  let W := (whiskering _ _).obj (finsuppFunctor.{0,0,0} ℤ ℤ)
  let A := alternatingFaceMapComplex (ModuleCat.{0} ℤ)
  let B := alternatingFaceMapComplex (ModuleCat.{0} ℝ)
  exact isoWhiskerLeft TopCat.toSSet (calc
    (W ⋙ A) ⋙ extR.mapHomologicalComplex _ ≅ W ⋙ A ⋙ extR.mapHomologicalComplex _ :=
      CategoryTheory.Functor.associator ..
    _ ≅ W ⋙ (whiskering ..).obj extR ⋙ B :=
      isoWhiskerLeft W (alternatingFaceMapComplexCompMapHomologicalComplexIso extR)
    _ ≅ (W ⋙ (whiskering ..).obj extR) ⋙ B := (CategoryTheory.Functor.associator ..).symm
    _ ≅ (whiskering ..).obj (finsuppFunctor ℤ ℤ ⋙ extR) ⋙ B :=
      isoWhiskerRight (whiskeringRightObjCompIso ..) _
    _ ≅ (whiskering ..).obj (finsuppFunctor ℝ ℝ) ⋙ B :=
      isoWhiskerRight ((whiskering ..).mapIso e) _)

private lemma changeRing {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ)
    (h : QuasiIsoAt ((ordinaryFunctor ℤ ℤ).map f) (q : ℤ)) :
    QuasiIsoAt ((ordinaryFunctor ℝ ℝ).map f) (q : ℤ) := by
  have hi : QuasiIsoAt (chainMap ℤ ℤ f) q :=
    (quasiIsoAt_extendMap_iff _ (degreeEmbedding 0) (j := q) (j' := (q : ℤ)) (zero_add _)).mp h
  apply (quasiIsoAt_extendMap_iff (chainMap ℝ ℝ f) (degreeEmbedding 0) (j := q) (j' := (q : ℤ)) (zero_add _)).mpr
  apply (quasiIsoAt_iff_comp_left (extChains.hom.app X) _ q).mp
  rw [← extChains.hom.naturality f]
  apply (quasiIsoAt_iff_comp_right _ _ _).mpr
  exact quasiIsoAt_map_of_preservesHomology _ extR _

private lemma dual {C D : ChainComplex (ModuleCat.{0} ℝ) ℤ} (f : D ⟶ C) (q : ℤ)
    (h : QuasiIsoAt f q) :
    Function.Bijective (homologyMap ((dualComplexFunctor ℝ ℝ (.down ℤ)).map f.op) q) := by
  have := (quasiIsoAt_iff_isIso_homologyMap f q).mp h
  let e := (asIso (homologyMap f q)).toLinearEquiv
  let l : (C.homology q →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (D.homology q →ₗ[ℝ] ℝ) := LinearEquiv.arrowCongr e.symm (LinearEquiv.refl ℝ ℝ)
  apply ((P202.UniversalCoefficients.evaluation_bijective ℝ D q).of_comp_iff' _).mp
  convert l.bijective.comp (P202.UniversalCoefficients.evaluation_bijective ℝ C q) using 1
  funext a
  apply LinearMap.ext
  intro z
  have eq := P202.UniversalCoefficientsCohomology.evaluation_natural ℝ ℝ ℝ f LinearMap.id q a z
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at eq
  exact eq

open P202Specs.RelativeSingularChains
private abbrev FZ := ordinaryFunctor.{0,0,0} ℤ ℤ

private lemma inclusionIso (P : Pair.{0}) (q : ℕ)
    (h : ∀ i : ℕ, i ≤ q+1 → Subsingleton ((relativeHomologyFunctor ℤ ℤ (i : ℤ)).obj P)) :
    QuasiIsoAt (inclusion FZ P) (q : ℤ) := by
  have hs : (sequence FZ P).ShortExact :=
    (shortExact_iff_degreewise_shortExact _).mpr (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)
  have z (i : ℕ) (hi : i ≤ q+1) : IsZero ((sequence FZ P).X₃.homology (i : ℤ)) :=
    ModuleCat.isZero_iff_subsingleton.mpr (h i hi)
  have hm : Mono (homologyMap (sequence FZ P).f (q : ℤ)) :=
    (hs.homology_exact₁ ((q+1 : ℕ) : ℤ) q (by change (q : ℤ) + 1 = _; simp)).mono_g
      ((z (q+1) le_rfl).eq_of_src _ _)
  have he : Epi (homologyMap (sequence FZ P).f (q : ℤ)) :=
    (hs.homology_exact₂ q).epi_f ((z q (by omega)).eq_of_tgt _ _)
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    (isIso_of_mono_of_epi (homologyMap (sequence FZ P).f (q : ℤ)))

open private embedding genCyl proj from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder
open private projWeak from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWStep
open private chainWeak from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8

private lemma weakAt {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactlyGeneratedSpace X] (f : C(X,Y)) (hf : IsWeakHomotopyEquivalence f) (q : ℤ) :
    QuasiIsoAt (FZ.map (TopCat.ofHom f)) q :=
  (chainWeak C2_4.weakHomology f hf).quasiIsoAt q

/-- Apply relative Hurewicz with first possible nonvanishing degree k+2.
The vanishing in degrees q and q+1 gives the required absolute isomorphism. -/
private lemma cylinderIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactlyGeneratedSpace X] [CompactlyGeneratedSpace Y]
    {k : ℕ} (f : C(X,Y)) (hx : Simple X) (hy : Simple Y) (hp : PiRange k f)
    (q : ℕ) (hq : q ≤ k) : QuasiIsoAt (FZ.map (TopCat.ofHom f)) (q : ℤ) := by
  let := genCyl f
  let A := Set.range (cylinderIn f)
  let e : X ≃ₜ A := (embedding f).toHomeomorph
  let j : C(X,A) := ⟨e,e.continuous⟩
  let i : C(A,cylinder f) := ⟨Subtype.val,continuous_subtype_val⟩
  let p : C(cylinder f,Y) := ⟨_,proj f⟩
  have wp : IsWeakHomotopyEquivalence p := projWeak f
  have wj : IsWeakHomotopyEquivalence j := homeomorph_weakHomotopyEquivalence e
  have we : IsWeakHomotopyEquivalence (e.symm : C(A,X)) :=
    homeomorph_weakHomotopyEquivalence e.symm
  have sa := simpleOfWeak _ we hx
  have pi : PiRange k i := by
    apply cancelWeak i p wp
    have he : p.comp i = f.comp (e.symm : C(A,X)) := by
      apply ContinuousMap.ext
      intro a
      obtain ⟨x,rfl⟩ := e.surjective a
      rw [ContinuousMap.comp_apply,ContinuousMap.comp_apply]
      change f x = f (e.symm (e x))
      rw [e.symm_apply_apply]
    rw [he]
    exact preWeak _ _ we hp
  have rc := relConn A sa.1 (simpleOfWeak _ wp hy).1 pi
  let := sa.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rel,_⟩ := C2_8.hurewicz.{0}
  have van := (rel k (cylinder f) A (Classical.arbitrary A)
    (fun _ _ => PathConnectedSpace.joined _ _) sa.2 rc).2
  have qi : QuasiIsoAt (FZ.map (TopCat.ofHom i)) (q : ℤ) :=
    inclusionIso ⟨TopCat.of (cylinder f),A⟩ q (fun r hr => van r (by omega))
  have qj := weakAt j wj (q : ℤ)
  have qp := weakAt p wp (q : ℤ)
  change QuasiIsoAt (FZ.map (TopCat.ofHom j ≫ TopCat.ofHom i ≫ TopCat.ofHom p)) (q : ℤ)
  rw [Functor.map_comp,Functor.map_comp]
  exact (quasiIsoAt_iff_comp_left _ _ _).mpr ((quasiIsoAt_iff_comp_right _ _ _).mpr qi)

/-- Pass to compactly generated replacements on both sides. This avoids
any compact generation assumption on the chosen Milnor model of BG. -/
private lemma integralIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} (f : C(X,Y)) (hx : Simple X) (hy : Simple Y) (hp : PiRange k f)
    (q : ℕ) (hq : q ≤ k) : QuasiIsoAt (FZ.map (TopCat.ofHom f)) (q : ℤ) := by
  obtain ⟨cx,wx⟩ := HCGMaps.weak X
  obtain ⟨cy,wy⟩ := HCGMaps.weak Y
  let a : C(HCG.K X,X) := ⟨_,cx⟩
  let b : C(HCG.K Y,Y) := ⟨_,cy⟩
  let g : C(HCG.K X,HCG.K Y) := ⟨_,HCGMaps.liftContinuous (f.comp a).continuous⟩
  have pg : PiRange k g := cancelWeak g b wy (preWeak a f wx hp)
  have qg := cylinderIso g (simpleOfWeak a wx hx) (simpleOfWeak b wy hy) pg q hq
  have qa := weakAt a wx (q : ℤ)
  have qb := weakAt b wy (q : ℤ)
  apply (quasiIsoAt_iff_comp_left (FZ.map (TopCat.ofHom a)) _ _).mp
  rw [← Functor.map_comp]
  change QuasiIsoAt (FZ.map (TopCat.ofHom g ≫ TopCat.ofHom b)) (q : ℤ)
  rw [Functor.map_comp]
  exact (quasiIsoAt_iff_comp_right _ _ _).mpr qg

private theorem cohom {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} (_hk : 1 ≤ k) (f : C(X,Y)) (hx : Simple X) (hy : Simple Y)
    (hp : PiRange k f) (q : ℕ) (hq : q ≤ k) :
    Function.Bijective ((ordinaryCohomologyFunctor ℝ ℝ (q : ℤ)).map (TopCat.ofHom f).op) := by
  exact dual _ _ (changeRing _ q (integralIso f hx hy hp q hq))

attribute [local instance] Homotopy.HPi.Spec.componentGroup
private theorem forBundle {m N d t : ℕ} (hm : 0 < m) (hk : 1 ≤ N - 2*m - 1)
    {X G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    (S : Manifold d .euclidean X) (L : Manifold t .euclidean G) (lie : LieStructure L)
    (conn : PathConnectedSpace G) (P : PrincipalBundle G X (Stiefel ℝ (2*m) ↑N)) :
    Stable (N - 2*m - 1) P := by
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  let := SmoothManifolds.TopologicalManifold.locallyCompactSpace S.topologicalManifold
  let := L.topologicalManifold.hausdorff
  let := P.group_topology
  have num : NumerablePrincipal P := by
    choose c _ hc using P.covers
    exact ⟨X,fun x => (c x).baseSet,
      paracompactNumerable _ (fun x => (c x).isOpen_baseSet) (fun x => ⟨x,hc x⟩),
      fun x => ⟨c x,rfl⟩⟩
  obtain ⟨U,pr,ac,nu,_,bg,piBG⟩ := classificationAndGroups G L lie
  obtain ⟨_,_,_,ct,_⟩ := milnor.{0,0} G L lie
  obtain ⟨g,a,_⟩ := (Classification.classification G U pr ac nu X).2.2.1 P num
  refine ⟨num,U,pr,ac,nu,⟨g,⟨a⟩⟩,?_⟩
  intro f b
  obtain ⟨tot,van⟩ := finiteConn hm hk
  obtain ⟨comp,hp⟩ := BPrincipalRange.comparison P U num nu f b _ hk tot van
    (BFibration.weak_of_contractible _)
  have hy : Simple (BG G) := by
    refine ⟨bg,fun y => ?_⟩
    obtain ⟨e⟩ := (piBG y).2
    exact ⟨fun _ _ => e.injective (Subsingleton.elim _ _)⟩
  have hx : Simple X := by
    refine ⟨(Classification.surj P).pathConnectedSpace P.continuous_proj,fun x => ?_⟩
    exact ⟨fun _ _ => ((hp x).1 0 hk).injective ((hy.2 (f x)).elim _ _)⟩
  exact ⟨hx,hy,comp,hp,cohom hk f hx hy hp⟩

/-- The common total space supplies the same range for the two classifying maps. -/
theorem stable : stableType := by
  intro m N hm hk D A
  obtain ⟨g,t⟩ := groups m hm
  exact ⟨forBundle hm hk A.model _ A.charts.groupModel.H g _,
    fun T => forBundle hm hk T.model _ T.groupModel.H t _⟩

end JointTopology.Bundles.StablePrincipal
