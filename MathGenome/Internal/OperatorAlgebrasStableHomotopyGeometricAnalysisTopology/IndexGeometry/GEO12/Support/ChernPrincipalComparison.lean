import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ChernPrincipalComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ChernLocalFrames
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ChernSmoothLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernForm
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BHopfCurvature
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FrameMatrixModels
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.AutomaticSmoothness
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieFunctor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DeRhamCompare
import Mathlib.Geometry.Manifold.PartitionOfUnity
noncomputable section
open scoped _root_.Manifold ContDiff Matrix.Norms.Operator Specs.GeoEleven.MatrixGL Matrix
open SmoothManifolds SmoothManifolds.ModelData JointTopology.Bundles
open GeoEleven GeoEleven.GenomeAtlas GeoEleven.GenomeTangent
open Specs.GeoEleven.IsometryMatrices Specs.GeoEleven.MatrixModels
open Specs.Geo0702.Core.Principal
namespace IndexGeometry.GEO12.ChernPrincipalComparison.Unitary
open ChernForm Frames
set_option linter.overlappingInstances false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] LieRing.ofAssociativeRing
variable {r : ℕ}
local notation "Mtx" n => Matrix (Fin n) (Fin n) ℂ

def entryMatrix (g : U r) : Mtx r := LinearMap.toMatrix' g.val.toLinearMap

/-- Transport the Lie algebra of the embedded unitary subgroup to the frame group. -/
theorem smoothMatrices {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E (U r)] [IsManifold 𝓘(ℝ,E) ∞ (U r)]
    [LieGroup 𝓘(ℝ,E) ∞ (U r)] [T2Space (U r)] [SecondCountableTopology (U r)] :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Mtx r) ∞ (entryMatrix (r := r)) ∧
    Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Mtx r) (entryMatrix (r := r)) 1) ∧
    Set.range (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Mtx r) (entryMatrix (r := r)) 1) =
      {z : Mtx r | zᴴ = -z} ∧
    ∃ D : GroupLieAlgebra 𝓘(ℝ,E) (U r) →ₗ⁅ℝ⁆ Mtx r,
      ∀ v, D v = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Mtx r) (entryMatrix (r := r)) 1 v := by
  let : StarModule ℝ (Mtx r) := realStarModule ℂ _
  let H := unitarySubgroup (Mtx r)ˣ
  obtain ⟨m,hm,ha,hs⟩ := BClassical.frames r ℂ
  let b : H ≃ₜ U r := (IsHomeomorph.homeomorph m hm).subtype
    (p := fun x => x ∈ H) (q := fun y => y ∈ U r) hs
  let f : H ≃* U r := { b.toEquiv with map_mul' x y := Subtype.ext (map_mul m x.val y.val) }
  obtain ⟨c,_,hman,hemb,hl,hr,D,hD⟩ := IsometryMatrices.isometryMatricesGeometry r ℂ
  let := c
  let := hman
  let := hl
  let : T2Space H := hemb.2.t2Space
  let : SecondCountableTopology H := hemb.2.secondCountableTopology
  let F := IsometryModel (Mtx r)
  have hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f :=
    continuousHomomorphism_smooth f.toMonoidHom b.continuous
  have hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f.symm :=
    continuousHomomorphism_smooth f.symm.toMonoidHom b.symm.continuous
  let i : H → Mtx r := fun g => g.val.val
  have eq : entryMatrix = i ∘ f.symm := by
    funext g
    obtain ⟨x,rfl⟩ := f.surjective g
    rw [Function.comp_apply, f.symm_apply_apply]
    ext j k : 2
    change m x.val (Pi.single k 1) j = x.val.val j k
    rw [ha]
    simp [matrixValValue]
  obtain ⟨J,hJ,_⟩ := exists_lieEquivDifferential f.symm hi hf
  rw [eq]
  have ee (v : GroupLieAlgebra 𝓘(ℝ,E) (U r)) :
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Mtx r) (i ∘ f.symm) 1 v = D (J v) := by
    rw [hD,hJ]
    erw [groupHomDifferential_apply (E := E) (F := F) f.symm.toMonoidHom v]
    exact mfderiv_comp_apply_of_eq _ (hemb.1.1.mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp)) f.symm.map_one v
  refine ⟨hemb.1.1.comp hi,?_,?_,D.comp J.toLieHom,fun v => (ee v).symm⟩
  · intro v w e
    apply J.injective
    apply hemb.1.2 1
    exact (hD (J v)).symm.trans ((ee v).symm.trans (e.trans ((ee w).trans (hD (J w)))))
  · refine Eq.trans ?_ hr
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨J v,(hD _).symm.trans (ee v).symm⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨v,rfl⟩ := J.surjective w
      exact ⟨v,(ee v).trans (hD _)⟩

open private smooth_conjugation castTangent from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
open private transport from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMaurer

/-- The standard representation identifies the intrinsic Lie algebra with the skew-Hermitian matrices, carrying the intrinsic bracket to the commutator. -/
theorem standardLaws {C : ChernForm.Model r} {ρ : PrincipalLieAlgebra C.L →ₗ[ℝ] Chern.Mat r}
    (hρ : Standard C ρ) :
    Function.Injective ρ ∧ Set.range ρ = {z | zᴴ = -z} ∧
    ∀ x y, ρ (principalLieBracket C.H x y) = ρ x * ρ y - ρ y * ρ x := by
  let E := ModelData.Euclidean C.dim
  let a := ContinuousLinearEquiv.refl ℝ (ModelData.Euclidean C.dim)
  obtain ⟨ht,hc,c,hm,hl,he,_⟩ := GenomeGroup.fromGenome a C.L C.H
  obtain ⟨K,hK,_⟩ := GenomeTangent.fiberComparison a C.L he
  obtain ⟨hs,hi,hr,D,hD⟩ := smoothMatrices (E := E) (r := r)
  let I := 𝓘(ℝ,E)
  have eq (v : GroupLieAlgebra I (U r)) : ρ (K 1 v) = D v := by
    ext i j : 2
    obtain ⟨p,q,hp,hq,h⟩ := hρ i j
    rw [h,hK 1 v p _ hp.symm,hK 1 v q _ hq.symm,hD]
    let z : (Mtx r) →ₗ[ℝ] ℂ := {
      toFun := fun Z => Z i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    have part (l : ℂ →L[ℝ] ℝ) :
        @id ℝ (mfderiv I 𝓘(ℝ,ℝ) (fun g => l (entry i j g)) 1 v) =
          l (mfderiv I 𝓘(ℝ,Mtx r) entryMatrix 1 v i j) := by
      let L := l.comp z.toContinuousLinearMap
      change @id ℝ (mfderiv I 𝓘(ℝ,ℝ) (L ∘ entryMatrix) 1 v) = _
      rw [mfderiv_comp _ ((L.contMDiff (n := ∞)).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp)),mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      rfl
    refine (congrArg₂ (fun a b : ℝ => (a : ℂ) + Complex.I * b)
      (part Complex.reCLM) (part Complex.imCLM)).trans ?_
    rw [mul_comm Complex.I]; exact Complex.re_add_im _
  refine ⟨?_,?_,?_⟩
  · intro x y h
    obtain ⟨u,rfl⟩ := (K 1).surjective x
    obtain ⟨v,rfl⟩ := (K 1).surjective y
    rw [eq,eq,hD,hD] at h
    exact congrArg (K 1) (hi h)
  · refine Eq.trans ?_ hr
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨u,rfl⟩ := (K 1).surjective x
      exact ⟨u,((eq u).trans (hD u)).symm⟩
    · rintro ⟨u,rfl⟩
      exact ⟨K 1 u,(eq u).trans (hD u)⟩
  intro x y
  obtain ⟨u,rfl⟩ := (K 1).surjective x
  obtain ⟨v,rfl⟩ := (K 1).surjective y
  obtain ⟨A,_,hA,hB⟩ := (BMaurer.groupTheorem C.H a K he hK).2.2.2.2
  have had (g : U r) : (A g : E →L[ℝ] E) = Specs.GeoEleven.Adjoint.adjointLinearValue g := by
    ext w : 1
    apply (K 1).injective
    rw [hA]
    have hs' := (GenomeAtlas.smoothMaps he he _).1.mpr (smooth_conjugation C.H g)
    unfold principalAdjoint
    rw [LinearMap.comp_apply, GenomeTangent.naturality a a C.L C.L he he K K hK hK _ hs'
      1 _ (differential_spec _ _ _ _ _) w]
    exact transport K _ _
  rw [← hB,adjointDifferential_eq_ad A had,eq,eq,eq]
  exact D.map_lie u v
end IndexGeometry.GEO12.ChernPrincipalComparison.Unitary
end
noncomputable section
namespace IndexGeometry.GEO12.ChernPrincipalComparison
open TOP05 Characteristic JointTopology.Bundles InvariantData
open Specs.Geo0702.Core.Principal FormData SmoothManifolds
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.DeRhamBridge (comparisonValue)
open Geo0702.Cohomology.Spec P202Specs.CohomologyPairs
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
open CategoryTheory
open ChernSmoothLift ChernLocalFrames ChernWeil
open Geo0702.Euler.EulerFrameComparison
open private smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
set_option synthInstance.maxHeartbeats 300000
variable {M : Manifold} {W : SmoothBundle M ℂ} {V : PlaneBundle ℂ M}
    {u : Forget.Underlying W V} {h : W.Metric} (P : Presentation u h)

/-- Pull a closed form back along the change to the Euclidean presentation. -/
def transport {q : ℕ} (w : ClosedForm P.S q) : (canonicalCalculusValue M.presentation).val.closed q :=
  (Geo06.DeRhamComplex.pullback (canonicalCalculusValue M.presentation)
    (canonicalCalculusValue P.S) id P.forward).closed q w

private theorem idPull (X : TopCat.{0}) (q : ℤ) (a : Absolute ℝ X q) :
    Geo0702.Cohomology.Spec.pullback ℝ (𝟙 X) q a = a := by
  unfold Geo0702.Cohomology.Spec.pullback
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

theorem compare_transport {q : ℕ} (w : ClosedForm P.S q) :
    comparisonValue M.presentation q (deRhamClassValue M.presentation q (transport P w)) =
    comparisonValue P.S q (deRhamClassValue P.S q w) := by
  let R := Geo06.DeRhamComplex.pullback (canonicalCalculusValue M.presentation)
    (canonicalCalculusValue P.S) id P.forward
  have he : deRhamPullbackValue id P.forward q (deRhamClassValue P.S q w) =
      deRhamClassValue M.presentation q (transport P w) :=
    Geo06.DeRhamComplex.pullback_class R q w
  rw [← he]
  refine (BDeRham.comparisonLaws.2.1 id P.forward q _).trans ?_
  exact idPull (TopCat.of M) q (comparisonValue P.S q (deRhamClassValue P.S q w))

variable {U : Set M} (s : Local P.toData U)

abbrev patch := openManifold P.S U s.opened

theorem inclSmooth : MapData.IsSmoothMap (patch P s) P.S Subtype.val :=
  (exists_openSubset_smoothManifold P.S U s.opened).choose_spec.2.2

theorem patchSmooth : MapData.IsSmoothMap (patch P s) M.presentation Subtype.val :=
  smooth_comp (g := id) (f := Subtype.val) (inclSmooth P s) P.backward

theorem local_transport {q : ℕ} (w : ClosedForm P.S q) :
    pullbackValue Subtype.val (patchSmooth P s) q (transport P w).val =
    restrictForm s.opened w.val :=
  pullback_comp_equality Subtype.val id (patchSmooth P s) P.forward (inclSmooth P s) q w.val

/-- Lift tangent vectors through the open inclusion and change of presentation. -/
theorem liftExists (x : U) :
    ∃ t : Tangent M x.val →ₗ[ℝ] TangentData.TangentSpace (patch P s) x,
      ∀ v, differential (patch P s) M.presentation Subtype.val (patchSmooth P s) x (t v) =
        Atlas.tangentEquiv M x.val v := by
  obtain ⟨e,he⟩ := OrientedTopDegreeResults.LocalTransport.open_inclusion_differential_equiv
    P.S U s.opened (patch P s)
    (exists_openSubset_smoothManifold P.S U s.opened).choose_spec.2.1 (inclSmooth P s) x
  let a := differential M.presentation P.S id P.forward x.val
  let b := differential P.S M.presentation id P.backward x.val
  have ab : b.comp a = LinearMap.id :=
    (differential_exists M.presentation M.presentation id
      (smooth_comp P.forward P.backward) x.val).unique
      (differential_comp M.presentation P.S M.presentation id id P.forward P.backward x.val
        a b (differential_spec _ _ _ P.forward _) (differential_spec _ _ _ P.backward _))
      (differential_id M.presentation x.val)
  have eb : differential (patch P s) M.presentation Subtype.val (patchSmooth P s) x =
      b.comp e.toLinearMap :=
    (differential_exists _ _ _ (patchSmooth P s) x).unique
      (differential_spec _ _ _ (patchSmooth P s) x)
      (differential_comp (patch P s) P.S M.presentation Subtype.val id (inclSmooth P s)
        P.backward x e.toLinearMap b he (differential_spec _ _ _ P.backward _))
  refine ⟨e.symm.toLinearMap.comp (a.comp (Atlas.tangentEquiv M x.val).toLinearMap), fun v => ?_⟩
  rw [eb]
  change b (e (e.symm (a _))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun ab _

open scoped Matrix
open JointTopology.Bundles.Frames

def unitaryFrame (f : ∀ x, (Fin W.rank → ℂ) ≃ₗ[ℂ] W.fiber x)
    (ho : IsOpen U) (hc : ∀ v, W.SectionOn U (fun x => f x v))
    (hh : ∀ x ∈ U, ∀ v w, h.h x (f x v) (f x w) = JointTopology.Bundles.Frames.pairing w v) :
    ChernLocalFrames.FrameOn W U where
  opened := ho
  coord x := (f x).symm
  smooth i := hc (Pi.single i 1)
  inverse T hT ht a ha i := by
    have hs : W.SectionOn T (fun x => f x (Pi.single i 1)) :=
      fun p j => (hc (Pi.single i 1) p j).mono (fun _ hx => ⟨ht hx.1,hx.2⟩)
    apply ContMDiffOn.congr (h.smooth T hT _ _ ha hs)
    intro x hx
    have eq := hh x (ht hx) ((f x).symm (a x)) (Pi.single i 1)
    rw [LinearEquiv.apply_symm_apply] at eq
    simpa [JointTopology.Bundles.Frames.pairing, Pi.single_apply] using eq.symm

def resize (r n : ℕ) (e : r = n) : (Fin n → ℂ) ≃ₗ[ℂ] (Fin r → ℂ) :=
  e ▸ (LinearEquiv.refl ℂ (Fin r → ℂ))

theorem resize_pair {r n : ℕ} (e : r = n) (v w) :
    JointTopology.Bundles.Frames.pairing (resize r n e v) (resize r n e w) = JointTopology.Bundles.Frames.pairing v w := by
  subst n
  rfl

def frame : ChernLocalFrames.FrameOn W U :=
  unitaryFrame (h := h) (fun x => (resize _ _ P.rank).trans (P.frame s x))
    s.opened (fun v => P.columns s (resize _ _ P.rank v)) (fun x hx v w =>
      (P.orthonormal s x hx _ _).trans (resize_pair P.rank w v))

theorem skew (D : W.Connection) (hc : Integration.Compatible D h)
    (x : M) (hx : x ∈ U) (v : Tangent M x) :
    (A D (frame P s) x v)ᴴ = -A D (frame P s) x v := by
  apply (frameLaws D (frame P s)).skew h hc _ x hx v
  intro y hy i j
  change h.h y (P.frame s y (resize _ _ P.rank (Pi.single i 1)))
    (P.frame s y (resize _ _ P.rank (Pi.single j 1))) = _
  rw [P.orthonormal s y hy,resize_pair]
  simp [JointTopology.Bundles.Frames.pairing, Pi.single_apply, eq_comm]

def gauge (x : M) : (Mat W.rank)ˣ where
  val := change (original W x) (frame P s) x
  inv := change (frame P s) (original W x) x
  val_inv := inverseChange _ _ _
  inv_val := inverseChange _ _ _

open ConnectionCharts

abbrev Sections := Σ U, Local P.toData U

def sectionOf : LocalSection P.B U s.opened := ⟨s.s,s.proj,s.smooth⟩

def atlasCover : Cover P.B (Sections P) where
  U i := i.1
  op i := i.2.opened
  covers x := by
    obtain ⟨T,hx,⟨a⟩⟩ := P.cover x
    exact ⟨⟨T,a⟩,hx⟩
  s i := sectionOf P i.2

def lift (x : U) := (liftExists P s x).choose

def rep {r n : ℕ} (e : r = n) {E : Type} [AddCommMonoid E] [Module ℝ E]
    (ρ : E →ₗ[ℝ] Mat r) : E →ₗ[ℝ] Mat n := e ▸ ρ

theorem coeff_rep {r n : ℕ} (e : r = n) {E : Type} [AddCommMonoid E] [Module ℝ E]
    (ρ : E →ₗ[ℝ] Mat r) (z : E) :
    Chern.total (rep e ρ z) = Chern.total (ρ z) := by
  subst n
  rfl

def readCurvature (a : LieForm (patch P s) P.C.L 1) (x : U)
    (v w : Tangent M x.val) : PrincipalLieAlgebra P.C.L :=
  ∑ l, ExteriorData.evaluate _ 2 (((localCurvature P.C.H a) l).val x)
    ![lift P s x v, lift P s x w] • lieBasisVector P.C.L l

abbrev Representation := PrincipalLieAlgebra P.C.L →ₗ[ℝ] Mat (ChernForms.fixed u).rank

def Matches (D : W.Connection) (ρ : Representation P) (a : Family (atlasCover P)) : Prop :=
  ∀ (T : Set M) (b : Local P.toData T) (x : T) (v w : Tangent M x.val),
    F D (frame P b) x.val v w =
      rep (E := PrincipalLieAlgebra P.C.L) P.rank ρ (readCurvature P b (a ⟨T,b⟩) x v w)

theorem fromLocal (D : W.Connection) (ρ : Representation P)
    (a : Family (atlasCover P))
    (hm : Matches P D ρ a)
    (k : ℕ) (Q : homogeneous P.C.H k)
    (hq : ∀ z, (Q.val z : ℂ) = (Chern.total (ρ z)).coeff k)
    (ω : PrincipalConnection P.B)
    (hw : ∀ i, localForm P.B ω ((atlasCover P).s i) = a i)
    (Z : Assignment P.B) (x : M) :
    AtPoint D k (transport P (Z.form k Q ω)).val x := by
  obtain ⟨T,hx,⟨b⟩⟩ := P.cover x
  let y : T := ⟨x,hx⟩
  refine ⟨M.dim,T,inferInstance,patch P b,Subtype.val,patchSmooth P b,y,rfl,
    lift P b y,(liftExists P b y).choose_spec,P.C.dim,ChernForm.U (ChernForms.fixed u).rank,
    inferInstance,inferInstance,P.C.L,P.C.H,a ⟨T,b⟩,Q,rep (E := PrincipalLieAlgebra P.C.L) P.rank ρ,gauge P b x,?_,?_,?_⟩
  · intro z
    rw [coeff_rep]
    exact hq z
  · have e := Z.glues k Q ω ((atlasCover P).s ⟨T,b⟩)
    rw [hw] at e
    exact (local_transport P b (Z.form k Q ω)).trans e
  · intro i j
    have e := (frameLaws D (frame P b)).comparison x hx
      (Geometry.basis x i) (Geometry.basis x j)
    have he : F D (frame P b) x (Geometry.basis x i) (Geometry.basis x j) = _ :=
      hm T b y (Geometry.basis x i) (Geometry.basis x j)
    rw [he] at e
    exact e

/-- Local construction needed for gluing. The final theorem supplies this from the given metric connection. -/
def LocalProblem : Prop :=
  ∀ {M : Manifold} [CompactSpace M] {W : SmoothBundle M ℂ} {V : PlaneBundle ℂ M}
    {u : Forget.Underlying W V} {h : W.Metric} (P : Presentation u h)
    (D : W.Connection), Integration.Compatible D h →
    ∀ ρ : Representation P, ChernForm.Standard P.C ρ →
    ∃ a : Family (atlasCover P), Compatible (atlasCover P) 1 a ∧ Matches P D ρ a

set_option maxHeartbeats 6000000 in
theorem assemble (build : LocalProblem) : realizeType := by
  intro M hM μ W V u D h hc k
  let : CompactSpace M := hM.1
  obtain ⟨P⟩ := existsPresentation hM u h
  obtain ⟨Q,ρ,hρ,hq⟩ := ChernForm.normalized_exists P.C k
  obtain ⟨a,ha,hm⟩ := build P D hc ρ hρ
  obtain ⟨ω,hw,_⟩ := (ConnectionCharts.connection P.B (atlasCover P)).2 a ha
  obtain ⟨Z⟩ := (ChernWeil.result P.B).1
  let G : CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom := Geo0702.Cohomology.coefficientMaps (Int.castRingHom ℝ).toAddMonoidHom
  refine ⟨transport P (Z.form k Q ω),G,?_,fromLocal P D ρ a hm k Q hq ω hw Z⟩
  exact (compare_transport P (Z.form k Q ω)).trans
    ((ChernForm.comparison (ChernForms.fixed u).rank P.C k).2 Q ⟨ρ,hρ,hq⟩ P.A P.m P.B P.J P.evaluates ω Z μ G)

def resizeMatrix {r n : ℕ} (e : r = n) (m : Mat r) : Mat n := e ▸ m

theorem resize_mul {r n : ℕ} (e : r = n) (a b : Mat r) :
    resizeMatrix e (a*b) = resizeMatrix e a * resizeMatrix e b := by
  subst n
  rfl

def matrix {r : ℕ} (g : ChernForm.U r) : Mat r := LinearMap.toMatrix' g.val.toLinearMap

theorem resize_entry {r n : ℕ} (e : r = n) (g : ChernForm.U r) (i j : Fin n) :
    (resize r n e).symm (g.val (resize r n e (Pi.single j 1))) i =
      resizeMatrix e (matrix g) i j := by
  subst n
  rfl

theorem transition {T : Set M} (b : Local P.toData T) (x : M)
    (hx : x ∈ U) (hy : x ∈ T) (g : ChernForm.U (ChernForms.fixed u).rank)
    (hg : P.B.action.act (s.s ⟨x,hx⟩) g = b.s ⟨x,hy⟩) :
    change (frame P s) (frame P b) x = resizeMatrix P.rank (matrix g) := by
  ext i j : 2
  change (resize _ _ P.rank).symm ((P.frame s x).symm
    (P.frame b x (resize _ _ P.rank (Pi.single j 1)))) i = _
  rw [P.change s b x hx hy g hg]
  exact resize_entry P.rank g i j

section Adjoint
open ChernForm
open private CD CD.const CD.ad Standard.deriv matrixProd matRep
  from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernForm
open private adComparison from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInvariantRules

/-- Here the conjugating matrix must be the specific transition matrix. -/
theorem adjointMatrix {r : ℕ} {C : ChernForm.Model r}
    {ρ : PrincipalLieAlgebra C.L →ₗ[ℝ] Mat r} (hρ : Standard C ρ)
    (g : ChernForm.U r) (v : PrincipalLieAlgebra C.L) :
    ρ (principalAdjoint C.H g v) = matrix g * ρ v * matrix g⁻¹ := by
  rw [← adComparison]
  have c (z : ChernForm.U r) (i j : Fin r) :
      CD v (fun _ => matRep r z i j) ((0 : Mat r) i j) := CD.const v _
  have d (i j : Fin r) :
      CD v (fun x => matRep r (x*g⁻¹) i j) ((ρ v * matRep r g⁻¹) i j) := by
    simpa only [map_mul, map_one, mul_zero, add_zero] using
      (matrixProd (A := matRep r) (B := fun _ => matRep r g⁻¹) (Standard.deriv hρ v) (c g⁻¹) i j)
  ext i j : 2
  refine CD.ad g (Standard.deriv hρ _ i j) ?_
  change CD v (fun x => matRep r (g*x*g⁻¹) i j) ((matRep r g * ρ v * matRep r g⁻¹) i j)
  simpa only [map_mul, zero_mul, zero_add, mul_assoc] using
    (matrixProd (A := fun _ => matRep r g) (B := fun x => matRep r (x*g⁻¹)) (c g) d i j)
end Adjoint

theorem rep_apply {r n : ℕ} (e : r = n) {E : Type} [AddCommMonoid E] [Module ℝ E]
    (ρ : E →ₗ[ℝ] Mat r) (z : E) : rep e ρ z = resizeMatrix e (ρ z) := by
  subst n
  rfl

theorem overlap {T : Set M} (b : Local P.toData T) (D : W.Connection)
    {ρ : Representation P} (hρ : ChernForm.Standard P.C ρ) (x : M)
    (hx : x ∈ U) (hy : x ∈ T) (g : ChernForm.U (ChernForms.fixed u).rank)
    (hg : P.B.action.act (s.s ⟨x,hx⟩) g = b.s ⟨x,hy⟩)
    (v : Tangent M x) (z : PrincipalLieAlgebra P.C.L)
    (hz : rep P.rank ρ z = A D (frame P s) x v) :
    A D (frame P b) x v = rep P.rank ρ (principalAdjoint P.C.H g⁻¹ z) +
      resizeMatrix P.rank (matrix g⁻¹) * dm (change (frame P s) (frame P b)) x v := by
  have rev : P.B.action.act (b.s ⟨x,hy⟩) g⁻¹ = s.s ⟨x,hx⟩ := by
    rw [← hg, P.B.action.act_mul, mul_inv_cancel, P.B.action.act_one]
  have e := ((frameLaws D (frame P s)).overlap (frame P b) x hx hy).2.2.1 v
  rw [transition P s b x hx hy g hg,transition P b s x hy hx _ rev,← hz] at e
  rw [rep_apply,adjointMatrix hρ,inv_inv,resize_mul,resize_mul]
  rw [rep_apply] at e
  exact e

section Germ
open Atlas Filter
open scoped _root_.Manifold ContDiff Topology
open private component_deriv from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration

theorem entryGerm (ho : IsOpen U) (f : M → ℂ) (hf : ScalarOn M U f)
    (x : M) (hx : x ∈ U) (L : ℂ →L[ℝ] ℝ) :
    ∃ b : TangentData.SmoothGerm M.presentation x,
      b.val = Germ.ofFun (L ∘ f) ∧
      ∀ v, (tangentEquiv M x v).val b = L (diff f x v) := by
  have ha := (Support.AtlasComparison.scalars M U ho (L ∘ f)).mp
    (L.contMDiff.comp_contMDiffOn hf) x hx
  let b : TangentData.SmoothGerm M.presentation x :=
    ⟨Germ.ofFun (L ∘ f), (mem_smoothGermAlgebra_iff M.presentation x _).mpr ⟨_,ha,rfl⟩⟩
  refine ⟨b,rfl,fun v => ?_⟩
  have hm := M.compatible (chart_mem_atlas _ x)
  obtain ⟨_,hd⟩ := (scalarContDiffAt_iff _ _ _ _).mp ha
  obtain ⟨T,hT,ht,H,hH,he⟩ := hd (chart M x) hm (mem_chart_source _ _)
  have hg : TangentData.GermChartExtension M.presentation x (chart M x) b H :=
    ⟨⟨T,hT,ht,hH⟩, Germ.coe_eq.mpr he⟩
  refine (derivation_coordinate_formula M.presentation x (chart M x) hm
    (mem_chart_source _ _) (tangentEquiv M x v) b H hg).trans ?_
  refine Eq.trans ?_ (component_deriv L x f (hf.contMDiffAt (ho.mem_nhds hx)) H
    ((hH.contDiffAt (hT.mem_nhds ht)).differentiableAt (by simp)) he v)
  change (∑ i, coords M x (tangentEquiv M x v) i *
    fderiv ℝ H (chart M x x).val (Pi.single i 1)) = _
  rw [Geometry.components,mfderiv_extChartAt_self]
  let w := tangentSpaceCastModel M.model x v
  have hw : (∑ i, w i • (Pi.single i 1 : Geometry.Model M)) = w := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have eq := congrArg (fderiv ℝ H (chart M x x).val) hw
  simp only [map_sum,map_smul,smul_eq_mul] at eq
  simp only [tangentEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact eq
end Germ

section Plot
open Filter
open private chain from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMaurer
open private theta_cast from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts
open private castTangent from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
variable {m r : ℕ} {X : Type} [TopologicalSpace X] {R : SmoothManifold m .euclidean X}

theorem plotDiff {f : X → M} (hf : MapData.IsSmoothMap R M.presentation f)
    {C : ChernForm.Model r} {ρ : PrincipalLieAlgebra C.L →ₗ[ℝ] Mat r}
    (hρ : ChernForm.Standard C ρ) {g : X → ChernForm.U r} (hg : MapData.IsSmoothMap R C.L g)
    (i j : Fin r) {a : M → ℂ} (ho : IsOpen U) (ha : ScalarOn M U a)
    (he : ∀ x, ChernForm.entry i j (g x) = a (f x))
    (x : X) (hx : f x ∈ U) (h1 : g x = 1) (v : TangentData.TangentSpace R x)
    (w : Tangent M (f x))
    (hw : differential R M.presentation f hf x v = Atlas.tangentEquiv M (f x) w) :
    ρ (castTangent (T := C.L) h1 (differential R C.L g hg x v)) i j = diff a (f x) w := by
  have aux (y : ChernForm.U r) (e : y = 1) (t : TangentData.TangentSpace C.L y)
      (H : ∀ (L : ℂ →L[ℝ] ℝ) (p : TangentData.SmoothGerm C.L y),
        p.val = Germ.ofFun (L ∘ ChernForm.entry i j) → t.val p = L (diff a (f x) w)) :
      ρ (castTangent (T := C.L) e t) i j = diff a (f x) w := by
    subst y
    obtain ⟨p,q,hp,hq,h⟩ := hρ i j
    change ρ t i j = _
    rw [h, H Complex.reCLM p hp, H Complex.imCLM q hq]
    simpa [mul_comm] using Complex.re_add_im (diff a (f x) w)
  refine aux _ h1 _ ?_
  intro L p hp
  obtain ⟨b,hb,db⟩ := entryGerm ho a ha (f x) hx L
  rw [← db w,← hw]
  change v.val _ = v.val _
  apply congrArg v.val
  apply Subtype.ext
  change p.val.compTendsto g (hg x).1 = b.val.compTendsto f (hf x).1
  rw [hp,hb]
  exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun z => congrArg L (he z))

theorem leftDiff {n : ℕ} (N : Mat n) (A : M → Mat n)
    (ho : IsOpen U) (ha : ∀ i j, ScalarOn M U (fun y => A y i j))
    (i j : Fin n) (x : M) (hx : x ∈ U) (v : Tangent M x) :
    ScalarOn M U (fun y => (N * A y) i j) ∧
    diff (fun y => (N * A y) i j) x v = (N * dm A x v) i j := by
  simp only [Matrix.mul_apply]
  have ht (l : Fin n) : ScalarOn M U (fun y => N i l * A y l j) :=
    ((N i l) • (ContinuousLinearMap.id ℝ ℂ)).contMDiff.comp_contMDiffOn (ha l j)
  constructor
  · generalize (Finset.univ : Finset (Fin n)) = t
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact contMDiffOn_const
    | @insert l t hl ih =>
      simp only [Finset.sum_insert hl]
      exact (ht l).add ih
  · rw [csum _ (fun l y => N i l * A y l j) (fun l => cdOf ho hx (ht l))]
    apply Finset.sum_congr rfl
    intro l _
    rw [cmul (mdifferentiableAt_const (c := N i l)) (cdOf ho hx (ha l j))]
    simp only [diff, mfderiv_const, zero_apply, zero_mul, zero_add]
    rfl

open private matRep from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernForm
/-- Differentiate the transition after left translation by its fixed inverse at x. -/
theorem thetaDiff {f : X → M} (hf : MapData.IsSmoothMap R M.presentation f)
    {C : ChernForm.Model r} {ρ : PrincipalLieAlgebra C.L →ₗ[ℝ] Mat r}
    (hρ : ChernForm.Standard C ρ) {g : X → ChernForm.U r} (hg : MapData.IsSmoothMap R C.L g)
    {n : ℕ} (e : r = n) (A : M → Mat n) (ho : IsOpen U)
    (ha : ∀ i j, ScalarOn M U (fun y => A y i j))
    (he : ∀ x, A (f x) = resizeMatrix e (matrix (g x)))
    (x : X) (hx : f x ∈ U) (v : TangentData.TangentSpace R x)
    (w : Tangent M (f x))
    (hw : differential R M.presentation f hf x v = Atlas.tangentEquiv M (f x) w) :
    rep e ρ (theta C.H (g x) (differential R C.L g hg x v)) =
      resizeMatrix e (matrix (g x)⁻¹) * dm A (f x) w := by
  subst n
  change ρ _ = matrix (g x)⁻¹ * _
  have hl := LieBrackets.left_translation_smooth C.H (g x)⁻¹
  rw [theta_cast, chain hg hl]
  ext i j : 2
  obtain ⟨hs,hd⟩ := leftDiff (matrix (g x)⁻¹) A ho ha i j (f x) hx w
  refine Eq.trans ?_ hd
  refine plotDiff hf hρ (smooth_comp hg hl) i j ho hs ?_ x hx (inv_mul_cancel (g x)) v w hw
  intro y
  rw [he y]
  change matRep r ((g x)⁻¹ * g y) i j = (matRep r (g x)⁻¹ * matRep r (g y)) i j
  rw [map_mul]

end Plot

open private chain from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMaurer

def Reads (D : W.Connection) (ρ : Representation P) (a : Family (atlasCover P)) : Prop :=
  ∀ (T : Set M) (b : Local P.toData T) (x : T) (v : TangentData.TangentSpace (patch P b) x),
    rep P.rank ρ (ev (L := P.C.L) (a ⟨T,b⟩) x v) =
    A D (frame P b) x.val ((Atlas.tangentEquiv M x.val).symm
      (differential (patch P b) M.presentation Subtype.val (patchSmooth P b) x v))

theorem patchChain {k : ℕ} {X : Type} [TopologicalSpace X]
    {R : SmoothManifold k .euclidean X} {p : X → U} (hp : MapData.IsSmoothMap R (patch P s) p)
    (x : X) (v : TangentData.TangentSpace R x) :
    differential (patch P s) M.presentation Subtype.val (patchSmooth P s) (p x)
      (differential R (patch P s) p hp x v) =
      differential R M.presentation (fun z => (p z).val) (smooth_comp hp (patchSmooth P s)) x v :=
  LinearMap.congr_fun ((differential_exists R M.presentation _ (smooth_comp hp (patchSmooth P s)) x).unique
    (differential_comp R (patch P s) M.presentation p Subtype.val hp (patchSmooth P s)
      x _ _ (differential_spec _ _ _ hp _) (differential_spec _ _ _ (patchSmooth P s) _))
    (differential_spec _ _ _ _ _)) v

/-- Test the gauge identity on arbitrary plots of the overlap, using the common projected tangent vector. -/
theorem compatible {D : W.Connection} {ρ : Representation P} (hρ : ChernForm.Standard P.C ρ)
    (hinj : Function.Injective (rep P.rank ρ))
    {a : Family (atlasCover P)} (ha : Reads P D ρ a) : Compatible (atlasCover P) 1 a := by
  rintro ⟨U,s⟩ ⟨T,b⟩ k X _ R p q g hp hq hg he x v
  have eq (z : X) : (p z).val = (q z).val :=
    (s.proj (p z)).symm.trans (by
      rw [← b.proj (q z)]
      exact (congrArg P.B.proj (he z)).trans (P.B.proj_act _ _) |>.symm)
  have hit (z : X) : (p z).val ∈ T := (eq z).symm ▸ (q z).property
  have step (z : X) : P.B.action.act (s.s ⟨(p z).val,(p z).property⟩) (g z) =
      b.s ⟨(p z).val,hit z⟩ := by
    refine (he z).symm.trans (congrArg b.s ?_)
    exact Subtype.ext (eq z).symm
  let f := fun z => (p z).val
  have hf := smooth_comp hp (patchSmooth P s)
  let w := (Atlas.tangentEquiv M (f x)).symm (differential R M.presentation f hf x v)
  have H : ∀ i j, ScalarOn M (U ∩ T) (fun y => change (frame P s) (frame P b) y i j) :=
    fun i j => (frame P s).inverse _ (s.opened.inter b.opened) Set.inter_subset_left _
      (colSm (frame P b) Set.inter_subset_right j) i
  have td := thetaDiff hf hρ hg P.rank (change (frame P s) (frame P b))
    (s.opened.inter b.opened) H (fun z => transition P s b _ _ _ _ (step z))
    x ⟨(p x).property,hit x⟩ v w (LinearEquiv.apply_symm_apply _ _).symm
  apply hinj
  rw [one_smul,map_add,td]
  have hz := ha U s (p x) (differential R _ p hp x v)
  erw [patchChain P s hp x v] at hz
  refine Eq.trans (ha T b (q x) (differential R _ q hq x v)) ?_
  refine Eq.trans ?_ (overlap P s b D hρ (f x) (p x).property (hit x) (g x)
    (step x) w _ hz)
  erw [patchChain P b hq x v]
  let test := fun (l : X → M) (hl : MapData.IsSmoothMap R M.presentation l) =>
    A D (frame P b) (l x) ((Atlas.tangentEquiv M (l x)).symm
      (differential R M.presentation l hl x v))
  have test_eq (l l' : X → M) (hl : MapData.IsSmoothMap R M.presentation l)
      (hl' : MapData.IsSmoothMap R M.presentation l') (e : l = l') :
      test l hl = test l' hl' := by subst l'; rfl
  exact test_eq _ _ (smooth_comp hq (patchSmooth P b)) hf (funext eq).symm

section Curvature
open HopfCurvature (atVector atPair)
open private coord lieLaws from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFormRules
variable {m d : ℕ} {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G]
    {S : SmoothManifold m .euclidean X} {L : SmoothManifold d .euclidean G}
    (H : LieStructure L) (a : LieForm S L 1)
    (x : X) (v w : TangentData.TangentSpace S x)

theorem evalWedge (b c : smoothFormValue S 1) :
    atPair x ![v,w] (wedgeValue b c) =
      atVector x v b * atVector x w c - atVector x w b * atVector x v c := by
  let e := exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentData.TangentSpace S x))
  have h := HopfCurvature.wedge_eval (e (b.val x)) (e (c.val x)) ![v,w]
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at h
  simp only [atVector,LinearMap.coe_mk,AddHom.coe_mk,CartanResults.evaluate_degree_one]
  exact h

theorem evCoord (i : Fin d) :
    principalLieCoordinates L (ev a x v) i = atVector x v (a i) := by
  change principalLieCoordinates L ((principalLieCoordinates L).symm
    (fun l => atVector x v (a l))) i = _
  rw [LinearEquiv.apply_symm_apply]

theorem evalCurvature (i : Fin d) :
    atPair x ![v,w] (localCurvature H a i) =
      atPair x ![v,w] (exteriorDerivativeValue S 1 (a i)) +
      principalLieCoordinates L (principalLieBracket H (ev a x v) (ev a x w)) i := by
  have step : atPair x ![v,w] (formBracket H a a i) =
      principalLieCoordinates L (principalLieBracket H (ev a x v) (ev a x w)) i -
      principalLieCoordinates L (principalLieBracket H (ev a x w) (ev a x v)) i := by
    rw [coord H (ev a x v) (ev a x w),coord H (ev a x w) (ev a x v)]
    simp only [formBracket,map_sum,map_smul,smul_eq_mul,evCoord,evalWedge,
      mul_sub,Finset.sum_sub_distrib]
  rw [localCurvature,map_add,map_smul,step,(lieLaws H).2.1 (ev a x w) (ev a x v),
    map_neg (principalLieCoordinates L),Pi.neg_apply,smul_eq_mul]
  ring
end Curvature

def derivativePart (a : LieForm (patch P s) P.C.L 1) (x : U) (v w : Tangent M x.val) :=
  (principalLieCoordinates P.C.L).symm (fun i =>
    HopfCurvature.atPair x ![lift P s x v, lift P s x w]
      (exteriorDerivativeValue (patch P s) 1 (a i)))

theorem read_eq (a : LieForm (patch P s) P.C.L 1) (x : U) (v w : Tangent M x.val) :
    readCurvature P s a x v w = derivativePart P s a x v w +
      principalLieBracket P.C.H (ev a x (lift P s x v)) (ev a x (lift P s x w)) := by
  apply (principalLieCoordinates P.C.L).injective
  rw [map_add,derivativePart,LinearEquiv.apply_symm_apply]
  funext i
  simp only [readCurvature,map_sum,map_smul,lieBasisVector,LinearEquiv.apply_symm_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Pi.add_apply]
  exact evalCurvature P.C.H a x (lift P s x v) (lift P s x w) i

theorem readsLift {D : W.Connection} {ρ : Representation P} {a : Family (atlasCover P)}
    (ha : Reads P D ρ a) (x : U) (v : Tangent M x.val) :
    rep P.rank ρ (ev (L := P.C.L) (a ⟨U,s⟩) x (lift P s x v)) =
      A D (frame P s) x.val v := by
  have e := ha U s x (lift P s x v)
  rw [show differential _ _ _ (patchSmooth P s) x (lift P s x v) =
      Atlas.tangentEquiv M x.val v from (liftExists P s x).choose_spec v,
    LinearEquiv.symm_apply_apply] at e
  exact e

def BracketLaw (ρ : Representation P) :=
  ∀ z t, rep P.rank ρ (principalLieBracket P.C.H z t) =
    rep P.rank ρ z * rep P.rank ρ t - rep P.rank ρ t * rep P.rank ρ z

def ExteriorLaw (D : W.Connection) (ρ : Representation P) (a : Family (atlasCover P)) :=
  ∀ (T : Set M) (b : Local P.toData T) (x : T) (v w : Tangent M x.val),
    rep P.rank ρ (derivativePart P b (a ⟨T,b⟩) x v w) = dA D (frame P b) x.val v w

theorem matches_of_reads {D : W.Connection} {ρ : Representation P} {a : Family (atlasCover P)}
    (ha : Reads P D ρ a) (hb : BracketLaw P ρ) (hd : ExteriorLaw P D ρ a) :
    Matches P D ρ a := by
  intro T b x v w
  rw [read_eq,map_add,hd,hb]
  exact congrArg₂ (fun X Y : Mat W.rank => dA D (frame P b) x.val v w + (X * Y - Y * X))
    (readsLift P b ha x v).symm (readsLift P b ha x w).symm

theorem repLaws {ρ : Representation P} (hs : ChernForm.Standard P.C ρ) :
    Function.Injective (rep P.rank ρ) ∧
    Set.range (rep P.rank ρ) = {z | zᴴ = -z} ∧ BracketLaw P ρ := by
  have h := Unitary.standardLaws hs
  suffices ∀ n (e : (ChernForms.fixed u).rank = n),
      Function.Injective (rep e ρ) ∧ Set.range (rep e ρ) = {z | zᴴ = -z} ∧
      ∀ x y, rep e ρ (principalLieBracket P.C.H x y) =
        rep e ρ x * rep e ρ y - rep e ρ y * rep e ρ x from this _ P.rank
  intro n e
  subst n
  exact h

open HopfCurvature (atVector atPair)
open ChernBlockConnection (scalar ev_scalar)

def down (x : U) (v : TangentData.TangentSpace (patch P s) x) :=
  (Atlas.tangentEquiv M x.val).symm
    (differential (patch P s) M.presentation Subtype.val (patchSmooth P s) x v)

def Component (D : W.Connection) (l : Mat W.rank →ₗ[ℝ] ℝ) : Prop :=
  ∃ a : smoothFormValue (patch P s) 1,
    (∀ x v, atVector x v a = l (A D (frame P s) x.val (down P s x v))) ∧
    ∀ x v w, atPair x ![lift P s x v,lift P s x w] (exteriorDerivativeValue (patch P s) 1 a) =
      l (dA D (frame P s) x.val v w)

/-- Split the standard representation in real coordinates and apply the splitting to the connection components. -/
theorem readForms (D : W.Connection) (hc : Integration.Compatible D h)
    (ρ : Representation P) (hρ : ChernForm.Standard P.C ρ)
    (build : ∀ (T : Set M) (b : Local P.toData T) l, Component P b D l) :
    ∃ a, Reads P D ρ a := by
  obtain ⟨hi,hr,_⟩ := repLaws P hρ
  let E := principalLieCoordinates P.C.L
  let R : (Fin P.C.dim → ℝ) →ₗ[ℝ] Mat W.rank := (rep P.rank ρ).comp E.symm.toLinearMap
  have hin : Function.Injective R := hi.comp E.symm.injective
  obtain ⟨q,hq⟩ := R.exists_leftInverse_of_injective (LinearMap.ker_eq_bot_of_injective hin)
  let σ := E.symm.toLinearMap.comp q
  have hσ (v : PrincipalLieAlgebra P.C.L) : σ (rep P.rank ρ v) = v := by
    have eq : q (rep P.rank ρ (E.symm (E v))) = E v := LinearMap.congr_fun hq (E v)
    rw [LinearEquiv.symm_apply_apply] at eq
    exact (congrArg E.symm eq).trans (E.symm_apply_apply v)
  let l (i : Fin P.C.dim) := (LinearMap.proj i).comp ((principalLieCoordinates P.C.L).toLinearMap.comp σ)
  choose a ha _ using fun T b i => build T b (l i)
  refine ⟨fun j => a j.1 j.2,?_⟩
  intro T b x v
  let z := A D (frame P b) x.val (down P b x v)
  have hz : z ∈ Set.range (rep P.rank ρ) := hr.symm ▸
    (show z ∈ {m : Mat W.rank | mᴴ = -m} from skew P b D hc x.val x.property _)
  have he : ev (L := P.C.L) (a T b) x v = σ z := by
    apply (principalLieCoordinates P.C.L).injective
    funext i
    rw [evCoord]
    exact ha T b i x v
  refine (congrArg (rep P.rank ρ) he).trans ?_
  change rep P.rank ρ (σ z) = z
  obtain ⟨t,ht⟩ := hz
  rw [← ht]
  exact congrArg (rep P.rank ρ) (hσ t)

theorem dScalar (a : LieForm (patch P s) P.C.L 1) (x : U) (v w : Tangent M x.val)
    (l : PrincipalLieAlgebra P.C.L →ₗ[ℝ] ℝ) :
    l (derivativePart P s a x v w) =
      atPair x ![lift P s x v, lift P s x w]
        (exteriorDerivativeValue (patch P s) 1 (scalar l a)) := by
  let z := derivativePart P s a x v w
  have e : z = ∑ i, principalLieCoordinates P.C.L z i • lieBasisVector P.C.L i := by
    apply (principalLieCoordinates P.C.L).injective
    simp only [map_sum,map_smul,lieBasisVector,LinearEquiv.apply_symm_apply]
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change l z = _
  rw [e]
  simp only [ChernBlockConnection.scalar,map_sum,map_smul,z,derivativePart,LinearEquiv.apply_symm_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Test against each real functional on matrices to recover the full matrix exterior derivative. -/
theorem exterior_of_reads (D : W.Connection) (ρ : Representation P)
    (build : ∀ (T : Set M) (b : Local P.toData T) l, Component P b D l)
    (a : Family (atlasCover P)) (ha : Reads P D ρ a) : ExteriorLaw P D ρ a := by
  intro T b x v w
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro l
  rw [map_sub,sub_eq_zero]
  obtain ⟨α,hα,dα⟩ := build T b l
  let m := l.comp (rep P.rank ρ)
  have he : scalar (L := P.C.L) m (a ⟨T,b⟩) = α := by
    apply HopfCurvature.one_ext
    intro y t
    refine (ev_scalar m (a ⟨T,b⟩) y t).trans ?_
    exact (congrArg l (ha T b y t)).trans (hα y t).symm
  refine (dScalar P b (a ⟨T,b⟩) x v w m).trans ?_
  erw [he]
  exact dα x v w
end IndexGeometry.GEO12.ChernPrincipalComparison
end
noncomputable section
open SmoothManifolds JointTopology.Bundles
open Specs.Geo0702.Euler.ExteriorCalculus
open HopfCurvature (atVector atPair)
open scoped Manifold ContDiff Topology Matrix.Norms.Operator Specs.GeoEleven.MatrixGL
namespace IndexGeometry.GEO12.ChernPrincipalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Filter
section Glue
variable {m : ℕ} {X : Type} [TopologicalSpace X] (S : SmoothManifold m .euclidean X)
    (F : ∀ x : X, TangentData.TangentSpace S x → ℝ)

theorem glueOne (a : X → smoothFormValue S 1)
    (ha : ∀ x, ∀ᶠ y in 𝓝 x, ∀ v, atVector y v (a x) = F y v) :
    ∃ b : smoothFormValue S 1, (∀ y v, atVector y v b = F y v) ∧
      ∀ x, (exteriorDerivativeValue S 1 b).val x =
        (exteriorDerivativeValue S 1 (a x)).val x := by
  let w : ExteriorData.Field S 1 := fun x => (a x).val x
  have same (x : X) : ∀ᶠ y in 𝓝 x, (a x).val y = w y := by
    filter_upwards [ha x] with y hy
    apply (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentData.TangentSpace S y))).injective
    apply LinearMap.ext
    intro v
    have h := (hy v).trans ((ha y).self_of_nhds v).symm
    change ExteriorData.evaluate _ 1 ((a x).val y) (fun _ => v) =
      ExteriorData.evaluate _ 1 (w y) (fun _ => v) at h
    rw [CartanResults.evaluate_degree_one,CartanResults.evaluate_degree_one] at h
    exact h
  let C := cotangentValue S
  let K := (canonicalCalculusValue S).val
  have hw : w ∈ K.forms 1 := by
    apply (K.mem_forms 1 w).mpr
    apply (Geo06.DifferentialForms.smooth_iff_regular _ _ _ _).mpr
    intro c hc
    apply (ExteriorDerivativeResults.locallySmoothAlong_chart_iff c hc _).mpr
    intro p
    have h := (Geo06.DifferentialForms.smooth_iff_regular C 1 _ _).mp
      ((K.mem_forms _ _).mp (a p.val).property) c hc
    refine FrameData.VectorSmoothAt.congr
      ((ExteriorDerivativeResults.locallySmoothAlong_chart_iff c hc _).mp h p) ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually (same p.val)] with y hy
    unfold ExteriorData.coefficients
    rw [hy]
  refine ⟨⟨w,hw⟩,fun y v => (ha y).self_of_nhds v,fun x => ?_⟩
  exact (ExteriorDerivativeResults.derivative_locality C 1 _ _ _ _
    (K.coordinates _ _ ((K.mem_forms _ _).mp (a x).property))
    (K.coordinates _ _ ((K.mem_forms _ _).mp hw)) x (same x)).symm
end Glue

open Forms IndexGeometry.GEO12.Geometry ChernLocalFrames Characteristic
variable {M : Manifold} {r : ℕ} {U : Set M}

theorem matSmooth (B : M → Mat r)
    (hb : ∀ i j, ScalarOn M U (fun x => B x i j)) :
    ContMDiffOn M.model 𝓘(ℝ,Mat r) ∞ B U := by
  let L : (Fin r → Fin r → ℂ) →ₗ[ℝ] Mat r := {
    toFun := Matrix.of
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have h : ContMDiffOn M.model 𝓘(ℝ,Fin r → Fin r → ℂ) ∞
      (fun x i j => B x i j) U :=
    contMDiffOn_pi_module_iff.mpr fun i => contMDiffOn_pi_module_iff.mpr fun j => hb i j
  exact L.toContinuousLinearMap.contMDiff.comp_contMDiffOn h

theorem matDiff (B : M → Mat r) (x : M) (v : Tangent M x)
    (h : ContMDiffAt M.model 𝓘(ℝ,Mat r) ∞ B x) (l : Mat r →ₗ[ℝ] ℝ) :
    @id ℝ (mfderiv M.model 𝓘(ℝ,ℝ) (l ∘ B) x v) = l (dm B x v) := by
  have eq : @id (Mat r) (mfderiv M.model 𝓘(ℝ,Mat r) B x v) = dm B x v := by
    ext i j : 2
    let e : Mat r →ₗ[ℝ] ℂ := {
      toFun := fun m => m i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    let E := e.toContinuousLinearMap
    change _ = @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (E ∘ B) x v)
    rw [mfderiv_comp x ((E.contMDiff (n := ∞)).mdifferentiableAt (by simp))
      (h.mdifferentiableAt (by simp)),mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  let L := l.toContinuousLinearMap
  change @id ℝ (mfderiv M.model 𝓘(ℝ,ℝ) (L ∘ B) x v) = _
  rw [mfderiv_comp x ((L.contMDiff (n := ∞)).mdifferentiableAt (by simp))
    (h.mdifferentiableAt (by simp)),mfderiv_eq_fderiv, ContinuousLinearMap.fderiv,← eq]
  rfl

/-- Extend a scalar one-form from a neighborhood of x using a smooth cutoff equal to one there. -/
theorem cutOne [CompactSpace M] (ho : IsOpen U) (x : M) (hx : x ∈ U)
    (b : ∀ y : M, Tangent M y →ₗ[ℝ] ℝ)
    (hb : ∀ (T : Set M), IsOpen T → T ⊆ U → ∀ X, VectorFieldOn M T X →
      ScalarOn M T (fun y => b y (X y))) :
    ∃ α : ScalarForm M ℝ 1, SmoothScalar α ∧
      ∀ᶠ y in 𝓝 x, ∀ t, α y t = b y (t 0) := by
  obtain ⟨f,hf,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model
    (n := ⊤) ho.isClosed_compl (isClosed_singleton (x := x)) (by simpa using hx)
  let α : ScalarForm M ℝ 1 := fun y =>
    AlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (f y • b y)
  refine ⟨α,?_,?_⟩
  · intro T ht X hX y hy
    change ContMDiffWithinAt _ _ _ (fun z => f z * b z (X 0 z)) T y
    by_cases hu : y ∈ U
    · have h := (hb (T ∩ U) (ht.inter ho) Set.inter_subset_right (X 0)
        ((hX 0).mono Set.inter_subset_left)).contMDiffAt ((ht.inter ho).mem_nhds ⟨hy,hu⟩)
      exact ((f.contMDiff y).mul h).contMDiffWithinAt
    · apply ContMDiffAt.contMDiffWithinAt
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hf.filter_mono (nhds_le_nhdsSet (show y ∈ Uᶜ from hu))] with z hz
      rw [hz,zero_mul]
  · filter_upwards [h1.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x))] with y hy
    intro t
    change f y * b y (t 0) = _
    rw [hy,one_mul]

open ChernSmoothLift
variable {W : SmoothBundle M ℂ} {V : TOP05.PlaneBundle ℂ M}
    {u : Forget.Underlying W V} {h : W.Metric} (P : Presentation u h)
    (s : Local P.toData U) (D : W.Connection) (l : Mat W.rank →ₗ[ℝ] ℝ)

def connectionLinear (b : ChernLocalFrames.FrameOn W U) (x : M) :
    Tangent M x →ₗ[ℝ] Mat W.rank where
  toFun := A D b x
  map_add' v w := Matrix.ext fun i j => (entryL D b x i j).map_add v w
  map_smul' r v := Matrix.ext fun i j => (entryL D b x i j).map_smul r v

theorem cutA [CompactSpace M] (b : ChernLocalFrames.FrameOn W U) (x : M) (hx : x ∈ U) :
    ∃ α : ScalarForm M ℝ 1, SmoothScalar α ∧
      ∀ᶠ y in 𝓝 x, ∀ t, α y t = l (A D b y (t 0)) := by
  refine cutOne b.opened x hx (fun y => l.comp (connectionLinear D b y)) ?_
  intro T ht hu X hX
  exact l.toContinuousLinearMap.contMDiff.comp_contMDiffOn
    (matSmooth (fun y => A D b y (X y)) ((frameLaws D b).smooth T ht hu X hX))

theorem diffCut (b : ChernLocalFrames.FrameOn W U) (x : M) (hx : x ∈ U)
    (α : ScalarForm M ℝ 1) (he : ∀ᶠ y in 𝓝 x, ∀ t, α y t = l (A D b y (t 0)))
    (v w : Tangent M x) :
    @id ℝ (mfderiv M.model 𝓘(ℝ,ℝ) (fun y => α y (fun _ => Geometry.extend x w y)) x v) =
      l (dm (fun y => A D b y (Geometry.extend x w y)) x v) := by
  let T := U ∩ (extChartAt M.model x).source
  have ht : IsOpen T := b.opened.inter (isOpen_extChartAt_source x)
  have hx' : x ∈ T := ⟨hx,mem_extChartAt_source _⟩
  let B := fun y => A D b y (Geometry.extend x w y)
  have hs := matSmooth B ((frameLaws D b).smooth T ht Set.inter_subset_left _
    ((Transport.Native.extend_smooth x w).mono Set.inter_subset_right))
  have eq : (fun y => α y (fun _ => Geometry.extend x w y)) =ᶠ[𝓝 x] l ∘ B := by
    filter_upwards [he] with y hy
    exact hy _
  rw [eq.mfderiv_eq]
  exact matDiff B x v (hs.contMDiffAt (ht.mem_nhds hx')) l

theorem intrinsicCut (b : ChernLocalFrames.FrameOn W U) (x : M) (hx : x ∈ U)
    (α : ScalarForm M ℝ 1) (hα : SmoothScalar α)
    (he : ∀ᶠ y in 𝓝 x, ∀ t, α y t = l (A D b y (t 0))) :
    ∃ a : smoothFormValue M.presentation 1,
      (∀ y t, ExteriorData.evaluate _ 1 (a.val y) t =
        α y (fun i => (Atlas.tangentEquiv M y).symm (t i))) ∧
      ∀ v w, ExteriorData.evaluate _ 2 ((exteriorDerivativeValue M.presentation 1 a).val x)
        (fun i => Atlas.tangentEquiv M x (![v,w] i)) = l (dA D b x v w) := by
  let C := cotangentValue M.presentation
  let K := (canonicalCalculusValue M.presentation).val
  obtain ⟨a,_,_,ha,hd⟩ := Support.Integration.formTransport M C 1 ℝ
    (ContinuousLinearMap.id ℝ ℝ) α hα
  have hread : DeRhamCompare.readsAs a α := by
    intro y t
    simpa using ha y (fun i => Atlas.tangentEquiv M y (t i))
  have mem := DeRhamCompare.readsAs_smooth hread hα
  refine ⟨⟨a,mem⟩,ha,fun v w => ?_⟩
  refine (hd (K.D 1 a) (K.coordinates 1 a ((K.mem_forms 1 a).mp mem)) x ![v,w]).trans ?_
  rw [Fin.sum_univ_two]
  have e₀ : (0 : Fin 2).removeNth ![v,w] = fun _ => w := by
    funext j; rw [Subsingleton.elim j 0]; rfl
  have e₁ : (1 : Fin 2).removeNth ![v,w] = fun _ => v := by
    funext j; rw [Subsingleton.elim j 0]; rfl
  erw [e₀,e₁]
  simp only [Fin.val_zero, Fin.val_one,pow_zero,pow_one,one_smul,neg_smul,
    ContinuousLinearMap.id_apply, dA, map_add, map_neg, sub_eq_add_neg]
  exact congrArg₂ (fun a b : ℝ => a + -b) (diffCut D l b x hx α he v w)
    (diffCut D l b x hx α he w v)

/-- The global cutoff agrees locally with the original component, including its derivative at the center. -/
theorem componentAt [CompactSpace M] (x : U) :
    ∃ a : smoothFormValue (patch P s) 1,
      (∀ᶠ y in 𝓝 x, ∀ t, atVector y t a =
        l (A D (frame P s) y.val (down P s y t))) ∧
      ∀ v w, atPair x ![lift P s x v,lift P s x w] (exteriorDerivativeValue (patch P s) 1 a) =
        l (dA D (frame P s) x.val v w) := by
  obtain ⟨α,hα,he⟩ := cutA D l (frame P s) x.val x.property
  obtain ⟨a,ha,hd⟩ := intrinsicCut D l (frame P s) x.val x.property α hα he
  let f : U → M := Subtype.val
  let R := Geo06.DeRhamComplex.pullback (canonicalCalculusValue (patch P s))
    (canonicalCalculusValue M.presentation) f (patchSmooth P s)
  refine ⟨pullbackValue f (patchSmooth P s) 1 a,?_,?_⟩
  · filter_upwards [continuous_subtype_val.continuousAt.eventually he] with y hy
    intro t
    refine (FormPullbackResults.pullback_apply (patch P s) M.presentation f
      (differential _ _ _ (patchSmooth P s)) 1 a.val y (fun _ => t)).trans ?_
    exact (ha y.val _).trans (hy _)
  · intro v w
    have ec : exteriorDerivativeValue (patch P s) 1 (pullbackValue f (patchSmooth P s) 1 a) =
        pullbackValue f (patchSmooth P s) 2 (exteriorDerivativeValue M.presentation 1 a) :=
      (R.comm 1 a).symm
    rw [ec]
    refine (FormPullbackResults.pullback_apply (patch P s) M.presentation f
      (differential _ _ _ (patchSmooth P s)) 2 (exteriorDerivativeValue M.presentation 1 a).val
      x ![lift P s x v,lift P s x w]).trans ?_
    have tup : (fun i : Fin 2 => differential (patch P s) M.presentation Subtype.val
        (patchSmooth P s) x (![lift P s x v,lift P s x w] i)) =
        (fun i => Atlas.tangentEquiv M x.val (![v,w] i)) := by
      funext i
      fin_cases i
      · exact (liftExists P s x).choose_spec v
      · exact (liftExists P s x).choose_spec w
    let eval := ExteriorData.evaluate (TangentData.TangentSpace M.presentation x.val) 2
      ((exteriorDerivativeValue M.presentation 1 a).val x.val)
    exact (congrArg (fun t => eval t) tup).trans (hd v w)

theorem component [CompactSpace M] : Component P s D l := by
  choose a ha hd using componentAt P s D l
  obtain ⟨b,hb,he⟩ := glueOne (patch P s)
    (fun y t => l (A D (frame P s) y.val (down P s y t))) a ha
  refine ⟨b,hb,fun x v w => ?_⟩
  refine Eq.trans ?_ (hd x v w)
  exact congrArg (fun z => ExteriorData.evaluate _ 2 z ![lift P s x v,lift P s x w]) (he x)

theorem realize : realizeType := by
  apply assemble
  intro M _ W V u h P D hc ρ hρ
  have build := fun (T : Set M) (b : Local P.toData T) l => component P b D l
  obtain ⟨a,ha⟩ := readForms P D hc ρ hρ build
  obtain ⟨hi,_,hb⟩ := repLaws P hρ
  exact ⟨a,compatible P hρ hi ha,matches_of_reads P ha hb (exterior_of_reads P D ρ build a ha)⟩

end IndexGeometry.GEO12.ChernPrincipalComparison
