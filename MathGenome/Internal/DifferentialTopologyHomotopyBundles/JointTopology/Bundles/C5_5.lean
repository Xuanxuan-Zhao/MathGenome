import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C3_4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C3_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSmoothClassify
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStablePrincipal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFiniteSmooth
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTorusLines
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_16

noncomputable section
namespace JointTopology.Bundles.FiniteClassification
open Frames Grass SmoothGrass FiniteSmooth StablePrincipal Specs.Geo0702.Core.Principal
open P202Specs.CohomologyPairs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section
open P202Specs.CohomologyPairs P202Specs.CupProduct CategoryTheory
set_option backward.isDefEq.respectTransparency false

section Cohomology
variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

private lemma composite (f : C(X,Y)) (g : C(Y,Z)) (q : ℕ) (a : H ℝ (TopCat.of Z) q) :
    hPullback ℝ (TopCat.ofHom f) q (hPullback ℝ (TopCat.ofHom g) q a) =
      hPullback ℝ (TopCat.ofHom (g.comp f)) q a := by
  let F := ordinaryCohomologyFunctor ℝ ℝ (q : ℤ)
  exact congrArg (fun m : F.obj (Opposite.op (TopCat.of Z)) ⟶ F.obj (Opposite.op (TopCat.of X)) =>
    m.hom a) (F.map_comp (TopCat.ofHom g).op (TopCat.ofHom f).op).symm

theorem descendInjectivity (π : C(X,Y)) (f : C(X,Z)) (g : C(Y,W)) (j : C(Z,W))
    (sq : (j.comp f).Homotopic (g.comp π)) (q : ℕ)
    (hf : Function.Injective (hPullback ℝ (TopCat.ofHom f) q))
    (hg : Function.Surjective (hPullback ℝ (TopCat.ofHom g) q))
    (hj : Function.Injective (hPullback ℝ (TopCat.ofHom j) q)) :
    Function.Injective (hPullback ℝ (TopCat.ofHom π) q) := by
  obtain ⟨p⟩ := sq
  have eq (a : H ℝ (TopCat.of W) q) :
      hPullback ℝ (TopCat.ofHom (j.comp f)) q a =
      hPullback ℝ (TopCat.ofHom (g.comp π)) q a := by
    unfold hPullback
    rw [(P202.CohomologyPairs.homotopy_invariant ℝ ℝ).1
      (f := TopCat.ofHom (j.comp f)) (g := TopCat.ofHom (g.comp π)) p q]
  intro x y e
  obtain ⟨u,rfl⟩ := hg x
  obtain ⟨v,rfl⟩ := hg y
  rw [composite,composite,← eq,← eq,← composite,← composite] at e
  rw [hj (hf e)]

theorem injectiveOfTest (ν : NaturalCohomologyRing.{0,0} ℝ)
    (f : C(X,Y)) (g : C(Y,Z)) (inj : Function.Injective (ν.pullback (TopCat.ofHom (g.comp f))))
    (q : ℕ) : Function.Injective (hPullback ℝ (TopCat.ofHom g) q) := by
  intro x y h
  have eq : hPullback ℝ (TopCat.ofHom (g.comp f)) q x =
      hPullback ℝ (TopCat.ofHom (g.comp f)) q y := by
    rw [← composite,← composite,h]
  apply DirectSum.of_injective (β := H ℝ (TopCat.of Z)) q
  apply inj
  rw [ν.pullback_homogeneous,ν.pullback_homogeneous]
  exact congrArg (DirectSum.of _ q) eq

end Cohomology
end

theorem classification_conditional : classificationType :=
  ⟨SmoothClassify.real, SmoothClassify.complex, SmoothClassify.strata⟩

theorem splitting_conditional : splittingType := by
  intro m N hm
  obtain ⟨_,D,⟨O⟩⟩ := SmoothGrass.models N (2*m)
  exact ⟨D,O,realFlags hm O⟩

/-- Both composites classify the extension of the smaller principal bundle.
The same total space is used with the restricted and the original action. -/
theorem comparisonSquare {G H X Y P : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace P]
    (B : PrincipalBundle G X P) (A : PrincipalBundle H Y P)
    (φ : ContinuousMonoidHom G H) (π : C(X,Y))
    (pr : ∀ p, A.proj p = π (B.proj p))
    (act : ∀ p g, B.action.act p g = A.action.act p (φ g))
    {k : ℕ} (sB : Stable k B) (sA : Stable k A) :
    ∃ (f : C(X,BG G)) (g : C(Y,BG H)), RangeResult k f ∧ RangeResult k g ∧
      ((BG.map φ).comp f).Homotopic (g.comp π) := by
  obtain ⟨_,U,pu,au,_,⟨f,⟨a⟩⟩,rf⟩ := sB
  obtain ⟨_,V,pv,av,_,⟨g,⟨b⟩⟩,rg⟩ := sA
  let := A.group_topology
  obtain ⟨D⟩ := Change.extension B φ.toMonoidHom φ.continuous
  obtain ⟨e,_⟩ := Classification.change U V pu au pv av φ B D f a
  obtain ⟨w,_⟩ := Change.identify B φ.toMonoidHom D V (g.comp π) b.toFun
    (fun p => (b.over_base p).trans (congrArg g (pr p)))
    (fun p h => by rw [act,b.equivariant]; rfl)
  exact ⟨f,g,rf f a,rg g b,Classification.uniqueBase D.bundle V av _ _
    (Comparison.coverMap _ _ _ e) (Comparison.coverMap _ _ _ w)⟩

def inclusion (m : ℕ) : ContinuousMonoidHom (Torus m) (rotationGroup (2*m)) :=
  ⟨rotations m,rotations_continuous⟩

def UniversalInjective (m : ℕ) : Prop :=
  ∀ q : ℕ, Function.Injective
    ((ordinaryCohomologyFunctor ℝ ℝ (q : ℤ)).map (TopCat.ofHom (BG.map (inclusion m))).op)

theorem finiteOfUniversal (univ : ∀ m : ℕ, 0 < m → UniversalInjective m) :
    injectivityType := by
  intro m hm d
  refine ⟨2*m+d+2,?_⟩
  intro N hN D O Q _ T
  have hk : 1 ≤ N - 2*m - 1 := by omega
  obtain ⟨s,t⟩ := stable hm hk O
  have hπ := smoothContinuous T.bundle.1
  let π : C(Q,Oriented (2*m) ↑N) := ⟨T.proj,hπ⟩
  have hr (g : Torus m) : T.rho g = inclusion m g := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    funext k
    obtain ⟨⟨i,j⟩,rfl⟩ := (slots m).surjective k
    exact (T.blocks g v i j).trans (diagonal_apply g v i j).symm
  obtain ⟨f,g,rf,rg,sq⟩ := comparisonSquare T.principal.toPrincipalBundle
    O.charts.bundle.toPrincipalBundle (inclusion m) π
    (fun p => (congrFun O.charts.projection p).trans (T.over p).symm)
    (fun p a => (T.action p a).trans ((congrArg (fun r : rotationGroup (2*m) => Grass.right p r.val) (hr a)).trans (O.charts.action p (inclusion m a)).symm))
    (t T) s
  refine ⟨hπ,?_⟩
  intro q hq
  have h : q ≤ N - 2*m - 1 := by omega
  exact descendInjectivity π f g (BG.map (inclusion m)) sq q
    (rf.2.2.2.2 q h).1 (rg.2.2.2.2 q h).2 (univ m hm q)

section
open Grass Frames
def phase (v : Std ℝ 2) : ℂ := ⟨v 0,v 1⟩

lemma phase_ext {v w : Std ℝ 2} (e : phase v = phase w) : v = w := by
  funext i
  fin_cases i
  · exact congrArg Complex.re e
  · exact congrArg Complex.im e

def rotatePair (z : ℂ) (v : Std ℝ 2) : Std ℝ 2 :=
  ![(z * phase v).re, (z * phase v).im]

lemma phase_rotate (z : ℂ) (v : Std ℝ 2) :
    phase (rotatePair z v) = z * phase v := rfl

def rotate (z : ℂ) (hz : star z * z = 1) : GeneralLinear ℝ 2 where
  toFun := rotatePair z
  invFun := rotatePair (star z)
  left_inv v := by apply phase_ext; rw [phase_rotate,phase_rotate,← mul_assoc,hz,one_mul]
  right_inv v := by apply phase_ext; rw [phase_rotate,phase_rotate,← mul_assoc,mul_comm z,hz,one_mul]
  map_add' v w := by
    apply phase_ext
    change z * (phase v + phase w) = z * phase v + z * phase w
    exact mul_add _ _ _
  map_smul' c v := by
    funext i
    fin_cases i <;> simp [rotatePair,phase,Complex.mul_re,Complex.mul_im] <;> ring

lemma unit_eq (z : ℂ) (hz : star z * z = 1) : z.re*z.re + z.im*z.im = 1 := by
  simpa [Complex.mul_re] using congrArg Complex.re hz

def pairRotation (z : ℂ) (hz : star z * z = 1) : rotationGroup 2 := by
  refine ⟨⟨rotate z hz,?_⟩,?_⟩
  · intro v w
    change pairing (rotatePair z v) (rotatePair z w) = pairing v w
    simp [pairing,Fin.sum_univ_two,rotatePair,phase,Complex.mul_re,Complex.mul_im]
    linear_combination (v 0 * w 0 + v 1 * w 1) * unit_eq z hz
  · change LinearEquiv.det (rotate z hz) = 1
    apply Units.ext
    rw [LinearEquiv.coe_det,← LinearMap.det_toMatrix',Matrix.det_fin_two]
    simp [LinearMap.toMatrix'_apply,rotate,rotatePair,phase,Complex.mul_re,Complex.mul_im]
    all_goals linarith [unit_eq z hz]


def complexRotations {G : Type} [Group G] [TopologicalSpace G] (s : G →* ℂ)
    (unit : ∀ g, star (s g) * s g = 1) (hs : Continuous s) :
    ContinuousMonoidHom G (rotationGroup 2) where
  toFun g := pairRotation (s g) (unit g)
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    apply phase_ext
    change s 1 * phase v = phase v
    rw [map_one,one_mul]
  map_mul' g h := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    apply phase_ext
    change s (g*h) * phase v = s g * (s h * phase v)
    rw [map_mul,mul_assoc]
  continuous_toFun := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    apply continuous_induced_rng.mpr
    apply continuous_matrix
    intro i j
    change Continuous (fun g => rotatePair (s g) (Pi.single j 1) i)
    fin_cases i
    · exact Complex.continuous_re.comp (hs.mul (continuous_const (y := phase (Pi.single j 1))))
    · exact Complex.continuous_im.comp (hs.mul (continuous_const (y := phase (Pi.single j 1))))

end

section AssociatedMetric
open Frames FrameEquivalence

/-- Restrict the evaluation of the orthogonal extension to the original
principal bundle. This does not require all orthogonal frames to be positive. -/
theorem metricLink {X P G : Type} [TopologicalSpace X] [TopologicalSpace P]
    [Group G] [TopologicalSpace G] {K : Type} [RCLike K] {n : ℕ}
    [IsTopologicalGroup (isometryGroup K n)]
    (B : PrincipalBundle G X P) (ρ : G →* isometryGroup K n) (hc : Continuous ρ) :
    ∃ (V : VBundle K X) (g : V.Metric),
      Nonempty (Link ((isometryGroup K n).subtype.comp ρ) B V (some g)) := by
  obtain ⟨A⟩ := Change.extension B ρ hc
  obtain ⟨u,hu,eu⟩ := Change.unitMap B ρ A
  obtain ⟨V,m,hm,⟨l⟩⟩ := ((frameEquivalence K).1 n).2.1 A.bundle
  cases m with
  | none => contradiction
  | some g =>
    refine ⟨V,g,⟨⟨l.rank,fun p => l.ev (u p),?_,?_,?_⟩⟩⟩
    · exact l.cont.comp ((u.continuous.comp continuous_fst).prodMk continuous_snd)
    · intro p h v
      rw [eu,l.act]; rfl
    · intro x p hp
      exact l.linear x (u p) (by rw [hu,A.proj,hp])

theorem milnorMetric (m : ℕ) :
    ∃ (B : PrincipalBundle (rotationGroup (2*m)) (BG (rotationGroup (2*m)))
          (EG (rotationGroup (2*m)))),
      B.proj = EG.proj ∧ B.action = EG.action _ ∧ NumerablePrincipal B ∧
      ∃ (V : VBundle ℝ (BG (rotationGroup (2*m)))) (g : V.Metric),
        Nonempty (Link ((isometryGroup ℝ (2*m)).subtype.comp
          (rotationGroup (2*m)).subtype) B V (some g)) := by
  obtain ⟨D,⟨O⟩⟩ := (SmoothGrass.models (2*m) (2*m)).2
  let M := O.charts.groupModel
  obtain ⟨_,_,⟨B,p,a,num⟩,_⟩ := milnor.{0,0} _ M.L M.H
  let := D.charts.bundle.toPrincipalBundle.group_topology
  exact ⟨B,p,a,num,metricLink B (rotationGroup (2*m)).subtype continuous_subtype_val⟩

end AssociatedMetric

section TestMap
open Frames

def phaseHom : isometryGroup ℂ 1 →* ℂ where
  toFun := TorusLines.scalar
  map_one' := rfl
  map_mul' := TorusLines.scalar_mul

def unitaryRotation : ContinuousMonoidHom (isometryGroup ℂ 1) (rotationGroup 2) :=
  complexRotations phaseHom TorusLines.scalar_norm
    ((continuous_apply (0 : Fin 1)).comp
      (gl_eval (g := fun a : isometryGroup ℂ 1 => a.val) continuous_subtype_val
        (continuous_const (y := (fun _ => 1 : Std ℂ 1)))))

def realBlocks (m : ℕ) : ContinuousMonoidHom (TorusLines.T ℂ m) (Torus m) where
  toFun g i := unitaryRotation (g i)
  map_one' := funext fun _ => map_one unitaryRotation
  map_mul' g h := funext fun i => map_mul unitaryRotation (g i) (h i)
  continuous_toFun := continuous_pi fun i => unitaryRotation.continuous.comp (continuous_apply i)

lemma realBlocks_apply {m : ℕ} (g : TorusLines.T ℂ m) (i : Fin m) (v : Std ℝ 2) :
    phase ((realBlocks m g i).val.val v) = TorusLines.scalar (g i) * phase v := rfl

/-- Classify the standard product of unitary line frame bundles after
realifying each circle. The lift over the composite has the ordered
real block action on its labels. -/
theorem productTestMap {m : ℕ}
    (Q : PrincipalBundle (TorusLines.T ℂ m) (OrientedTorus.BT m) (TorusLines.Total ℂ m))
    (num : NumerablePrincipal Q) :
    ∃ (f : C(OrientedTorus.BT m,BG (Torus m)))
      (a : C(TorusLines.Total ℂ m,EG (rotationGroup (2*m)))),
      (∀ p, EG.proj (a p) = BG.map (inclusion m) (f (Q.proj p))) ∧
      ∀ p g, a (Q.action.act p g) =
        (EG.action _).act (a p) (inclusion m (realBlocks m g)) := by
  obtain ⟨D,⟨O⟩⟩ := (SmoothGrass.models (2*m) (2*m)).2
  obtain ⟨M⟩ := torusModel O
  obtain ⟨_,_,⟨U,pu,au,nu⟩,_⟩ := milnor.{0,0} _ M.L M.H
  let := U.group_topology
  let := M.L.topologicalManifold.hausdorff
  let := Schubert.union_t2 ℂ 1
  let φ := realBlocks m
  obtain ⟨A⟩ := Change.extension Q φ.toMonoidHom φ.continuous
  obtain ⟨f,c,_⟩ := (Classification.classification _ U pu au nu
    (OrientedTorus.BT m)).2.2.1 A.bundle (Change.preserve Q _ A num)
  obtain ⟨u,hu,eu⟩ := Change.unitMap Q φ.toMonoidHom A
  refine ⟨f,(EG.map (inclusion m)).comp (c.toFun.comp u),?_,?_⟩
  · intro p
    have h := c.over_base (u p)
    rw [pu,hu,A.proj] at h
    rw [← h]
    change EG.proj (EG.map (inclusion m) (c.toFun (u p))) = _
    rw [hu]
    rfl
  · intro p g
    simp only [ContinuousMap.comp_apply,eu,c.equivariant,au,EG.map_act]
    rfl
end TestMap

/-- It suffices to test the Milnor map on a single product of complex
projective spaces. No comparison isomorphism on that product is needed. -/
def Realization (m : ℕ) : Prop :=
  ∃ (U : SphereRank.Plane (BG (rotationGroup (2*m))))
    (_ : SphereRank.Model U (2*m) (EG (rotationGroup (2*m))))
    (L : VBundle ℂ (ProjectiveProducts.Line ℂ)), LineClass.Taut L ∧
      ∃ f : C(OrientedTorus.BT m,BG (Torus m)),
        Nonempty (OrientedTorus.Block U L ((BG.map (inclusion m)).comp f))

attribute [-instance] AddCommGroup.toIntModule

theorem injectiveOfRealization (res : OrientedTorus.restrictionType)
    {m : ℕ} (hm : 0 < m) (model : Realization m) : UniversalInjective m := by
  obtain ⟨U,B,L,hl,f,⟨b⟩⟩ := model
  obtain ⟨D,⟨O⟩⟩ := (SmoothGrass.models (2*m) (2*m)).2
  let := O.charts.groupModel.L.topologicalManifold.hausdorff
  let : IsTopologicalGroup (rotationGroup (2*m)) := B.B.group_topology
  let : T2Space (BG (rotationGroup (2*m))) := BG.hausdorff
  let := API.contractibleJoin (rotationGroup (2*m))
  have hL : L.rank = 1 := by
    obtain ⟨_,_,_,_,⟨l⟩⟩ := hl
    exact l.rank
  obtain ⟨A⟩ := Characteristic.complexificationExists U.V
  obtain ⟨μ⟩ := DCup.products.{0,0}.2.1 ℤ
  obtain ⟨ν⟩ := DCup.products.{0,0}.2.1 ℝ
  let g := BG.map (inclusion m)
  let := (ν.ring (TopCat.of (BG (rotationGroup (2*m))))).gradedRing
  let := (ν.ring (TopCat.of (BG (rotationGroup (2*m))))).algebra
  let := (ν.ring (TopCat.of (OrientedTorus.BT m))).gradedRing
  let := (ν.ring (TopCat.of (OrientedTorus.BT m))).algebra
  have inj := (res (K := ℝ) (by norm_num) μ ν m hm U B A L hl hL (g.comp f) b).1
  exact injectiveOfTest ν f g inj

theorem finiteOfRealizations (res : OrientedTorus.restrictionType)
    (models : ∀ m : ℕ, 0 < m → Realization m) : injectivityType :=
  finiteOfUniversal fun m hm => injectiveOfRealization res hm (models m hm)

section SplitLines
open Frames FrameEquivalence TorusLines OrientedTorus ProjectiveProducts

theorem splitLines {m : ℕ}
    {P : PrincipalBundle (isometryGroup ℂ 1) (B ℂ 1) (E ℂ 1)}
    {Q : PrincipalBundle (T ℂ m) (BT m) (TorusLines.Total ℂ m)}
    (prod : ProductModel P Q)
    {L : VBundle ℂ (Line ℂ)} {l : L.Metric}
    (J : Link (isometryGroup ℂ 1).subtype P L (some l))
    {W : VBundle ℂ (BT m)} {w : W.Metric}
    {ρ : T ℂ m →* GeneralLinear ℂ m}
    (A : Link ρ Q W (some w))
    (diag : ∀ g v i, ρ g v i = (g i).val (fun _ => v i) 0) :
    Nonempty (Characteristic.LineSplitting W (fun i => factor L (Fin.cast A.rank i))) := by
  choose s hs using point Q
  choose a ha _ using fun x => A.linear x (s x) (hs x)
  have hp (x : BT m) (i : Fin m) : P.proj (s x i) = x i :=
    congrFun ((congrFun prod.1 (s x)).symm.trans (hs x)) i
  choose d hd _ using fun x i => J.linear _ _ (hp x i)
  let e : Std ℂ m ≃ₗ[ℂ] Std ℂ W.rank :=
    LinearEquiv.piCongrLeft ℂ (fun _ => ℂ) (finCongr A.rank.symm)
  let u := (LinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ)).symm
  let c (x : BT m) : W.E x ≃ₗ[ℂ] (∀ i : Fin W.rank, L.E (x (Fin.cast A.rank i))) :=
    ((a x).symm.trans e).trans (LinearEquiv.piCongrRight fun i =>
      u.trans (d x (Fin.cast A.rank i)))
  refine ⟨⟨fun _ => J.rank,c,?_⟩⟩
  intro i
  let j := Fin.cast A.rank i
  let f : W.Total → (factor L j).Total := fun z => ⟨z.1,c z.1 z.2 i⟩
  apply Operations.into L (ProjectiveProducts.proj (infinite ℂ) j).hom
    (t := f) (FiberBundle.continuous_proj W.F W.E)
  let t : W.Total → L.Total := fun z => ⟨z.1 j,c z.1 z.2 i⟩
  have eq (p v) : t (A.ev p v) = J.ev (p j) (fun _ => v j) := by
    obtain ⟨g,hg,_⟩ := API.uniqueAction Q _ p (hs (Q.proj p))
    let x := Q.proj p
    have he : p j = P.action.act (s x j) (g j) := by
      exact congrFun (hg.symm.trans (congrFun (congrFun prod.2.1 (s x)) g)) j
    calc
      _ = t (A.ev (s x) (ρ g v)) := by rw [← A.act,hg]
      _ = J.ev (s x j) (fun _ => ρ g v j) := by
        rw [ha,hd]
        simp only [t,c,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
        rfl
      _ = _ := by
        rw [he,J.act]
        apply congrArg
        funext k
        rw [Subsingleton.elim k (0 : Fin 1)]
        exact diag g v j
  apply A.descent t
  have hc : Continuous (fun z : TorusLines.Total ℂ m × Std ℂ m => (z.1 j,fun _ : Fin 1 => z.2 j)) :=
    ((continuous_apply j).comp continuous_fst).prodMk
      (continuous_pi fun _ => (continuous_apply j).comp continuous_snd)
  exact (J.cont.comp hc).congr fun z => (eq _ _).symm
end SplitLines

section PositiveFrames
open Frames FrameEquivalence BOrientationSpec BundleOrientationSpec LinearSignSpec
variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  {V : VBundle ℝ X} {g : V.Metric} {n : ℕ}

def readFrame {x : X} (a : Std ℝ n ≃ₗ[ℝ] V.E x) (h : V.rank = n) :
    BOrientationSpec.Frame V x := by
  subst n
  exact (EuclideanSpace.equiv _ ℝ).trans a.toContinuousLinearEquiv

lemma read_apply {x : X} (a : Std ℝ n ≃ₗ[ℝ] V.E x) (h : V.rank = n) (v : Std ℝ n) :
    readFrame (V := V) (x := x) a h (WithLp.toLp 2 (fun i => v (Fin.cast h i))) = a v := by
  subst n
  rfl

variable {B : PrincipalBundle (rotationGroup n) X P} (A : Link ((isometryGroup ℝ n).subtype.comp (rotationGroup n).subtype) B V (some g))
lemma frameAgreement {x : X} {p q : P} (hp : B.proj p = x) (hq : B.proj q = x)
    (a b : Std ℝ n ≃ₗ[ℝ] V.E x)
    (ha : ∀ v, A.ev p v = ⟨x,a v⟩) (hb : ∀ v, A.ev q v = ⟨x,b v⟩) :
    sign ((readFrame (V := V) (x := x) a A.rank).trans (readFrame (V := V) (x := x) b A.rank).symm) = 1 := by
  have h := A.rank
  subst n
  obtain ⟨u,hu,_⟩ := API.uniqueAction B q p (hq.trans hp.symm)
  let e := (EuclideanSpace.equiv (Fin V.rank) ℝ).toLinearEquiv
  let c := (readFrame (V := V) (x := x) a A.rank).trans (readFrame (V := V) (x := x) b A.rank).symm
  have eq : c.toLinearEquiv.toLinearMap =
      e.symm.toLinearMap.comp (u.val.val.toLinearMap.comp e.toLinearMap) := by
    apply LinearMap.ext
    intro z
    have hz : a (e z) = b (u.val.val (e z)) := by
      apply Bundle.TotalSpace.mk_inj (F := V.F) (E := V.E) |>.mp
      refine (ha _).symm.trans ?_
      rw [← hu,A.act,hb]
      rfl
    change e.symm (b.symm (a (e z))) = e.symm (u.val.val (e z))
    rw [hz,LinearEquiv.symm_apply_apply]
  have du : LinearEquiv.det u.val.val = 1 := u.property
  apply ite_eq_left
  rw [LinearEquiv.coe_det,eq]
  refine lt_of_lt_of_eq ?_ (LinearMap.det_conj u.val.val.toLinearMap e.symm).symm
  rw [← LinearEquiv.coe_det,du]
  exact zero_lt_one

lemma frameLocal
    (sg : ∀ {Y : Type} [TopologicalSpace Y] {k : ℕ} {s : Set Y}
      (f : Y → DiskSpec.E k ≃L[ℝ] DiskSpec.E k),
      ContinuousOn (fun y => (f y : DiskSpec.E k →L[ℝ] DiskSpec.E k)) s →
      ContinuousOn (fun y => sign (f y)) s)
    (gen : ∀ {x}, BOrientationSpec.Frame V x → BOrientationSpec.H V x)
    (oriented : ∀ {x} (b : BOrientationSpec.Frame V x), Oriented ℤ b 1 (gen b))
    (tr : BOrientationSpec.transitionType.{0})
    (z : ∀ x, BOrientationSpec.H V x)
    (agree : ∀ x p, B.proj p = x → ∀ a : Std ℝ n ≃ₗ[ℝ] V.E x,
      (∀ v, A.ev p v = ⟨x,a v⟩) → z x = gen (readFrame (V := V) (x := x) a A.rank)) :
    LocalChoice V z := by
  have h := A.rank
  subst n
  intro x
  let i : BOrientationSpec.Chart V := ⟨FiberBundle.trivializationAt V.F V.E x,inferInstance⟩
  let := i.property
  let U := i.val.baseSet ∩ (Construction.chart B x).baseSet
  have ho : IsOpen U := i.val.open_baseSet.inter (Construction.chart B x).isOpen_baseSet
  have hx : x ∈ U := ⟨FiberBundle.mem_baseSet_trivializationAt _ _ _,Construction.mem B x⟩
  choose a ha _ using fun y => A.linear y _ (Construction.proj B x y)
  let b y := readFrame (V := V) (x := y) (a y) A.rank
  classical
  let f (y : X) := if h : y ∈ U then (b y).trans (frame V i y h.1).symm
    else ContinuousLinearEquiv.refl ℝ _
  have hc : ContinuousOn (fun y => (f y : DiskSpec.E V.rank →L[ℝ] DiskSpec.E V.rank)) U := by
    rw [continuousOn_clm_apply]
    intro v
    have hs : ContinuousOn (Construction.sec B x) U :=
      continuousOn_iff_continuous_domRestrict.mpr
        (Construction.secCont B x _ continuous_subtype_val (fun y => y.property.2))
    have hv : ContinuousOn (fun y => A.ev (Construction.sec B x y) v.ofLp) U :=
      A.cont.comp_continuousOn (hs.prodMk continuousOn_const)
    have hi := i.val.continuousOn.comp hv (by
      intro y hy
      simp only [Bundle.Trivialization.mem_source,ha]
      exact hy.1)
    apply ((model V).symm.continuous.comp_continuousOn hi.snd).congr
    intro y hy
    simp only [Function.comp_apply,f,dite_eq_left hy,ha]
    rfl
  obtain ⟨s,hs⟩ : ∃ s : ℤˣ, s.val = sign (f x) := by
    unfold sign
    split
    · exact ⟨1,rfl⟩
    · exact ⟨-1,rfl⟩
  refine ⟨i,_,(sg f hc).isOpen_inter_preimage ho (isOpen_discrete {sign (f x)}),
    ⟨hx,rfl⟩,fun y hy => hy.1.1,s,?_⟩
  intro y hy
  have he : sign (f y) = sign (f x) := hy.2
  rw [show f y = _ from dite_eq_left hy.1] at he
  refine ⟨_,oriented (frame V i y hy.1.1),?_⟩
  refine (agree y _ (Construction.proj B x y) _ (ha y)).trans ?_
  refine Eq.trans ?_ (congrArg (fun r : ℤ => r • gen (frame V i y hy.1.1)) (he.trans hs.symm))
  exact tr V y _ _ _ _ (oriented (b y)) (oriented _)

include A in
theorem orientLink (num : NumerablePrincipal B)
    (sg : ∀ {Y : Type} [TopologicalSpace Y] {k : ℕ} {s : Set Y}
      (f : Y → DiskSpec.E k ≃L[ℝ] DiskSpec.E k),
      ContinuousOn (fun y => (f y : DiskSpec.E k →L[ℝ] DiskSpec.E k)) s →
      ContinuousOn (fun y => sign (f y)) s)
    (assemble : assemblyType.{0}) (tr : transitionType.{0})
    (fiber : fiberType.{0}) (orient : orientationType.{0}) :
    ∃ (U : SphereRank.Plane X) (M : SphereRank.Model U n P), M.B = B := by
  let gen {x} (b : BOrientationSpec.Frame V x) := ((fiber V x).1 b).choose
  have og {x} (b : BOrientationSpec.Frame V x) : Oriented ℤ b 1 (gen b) :=
    ((fiber V x).1 b).choose_spec.1.1
  choose s hs using point B
  choose a ha _ using fun x => A.linear x _ (hs x)
  let z (x : X) := gen (readFrame (V := V) (x := x) (a x) A.rank)
  have agree (x p) (hp : B.proj p = x) (d : Std ℝ n ≃ₗ[ℝ] V.E x)
      (hd : ∀ v, A.ev p v = ⟨x,d v⟩) :
      z x = gen (readFrame (V := V) (x := x) d A.rank) := by
    have he := tr V x _ _ _ _ (og (readFrame (V := V) (x := x) (a x) A.rank))
      (og (readFrame (V := V) (x := x) d A.rank))
    rw [frameAgreement A (hs x) hp _ _ (ha x) hd,one_smul] at he
    exact he
  obtain ⟨O⟩ := assemble V
  obtain ⟨_,t,ht⟩ := orient V O z (frameLocal A sg (@gen) (@og) tr z agree)
  refine ⟨⟨V,g,O,t⟩,⟨B,num,A,?_⟩,rfl⟩
  intro p
  obtain ⟨d,hd,_⟩ := A.linear _ p rfl
  let b := readFrame (V := V) (x := B.proj p) d A.rank
  refine ⟨b,?_,?_⟩
  · change Oriented ℤ b 1 ((O.fiber _).symm (t.hom.app ⟨B.proj p⟩ (1 : ℤ)))
    rw [ht,LinearEquiv.symm_apply_apply,agree _ _ rfl d hd]
    exact og b
  · intro v
    exact (hd v).trans (congrArg (fun w => (⟨B.proj p,w⟩ : V.Total))
      (read_apply (V := V) (x := B.proj p) d A.rank v).symm)
end PositiveFrames

section Realification
open Frames FrameEquivalence BOrientationSpec Characteristic LinearSignSpec
open P202Specs.LocalOrientation P202Specs.RelativeSingularChains

def paired (m : ℕ) : Std ℝ (2*m) ≃L[ℝ] Std ℂ m := by
  let f : Std ℝ (2*m) →ₗ[ℝ] Std ℂ m := {
    toFun v i := ⟨v (slot i 0), v (slot i 1)⟩
    map_add' := by intros; rfl
    map_smul' := by intros; funext i; apply Complex.ext <;> simp }
  have hi : Function.Injective f := by
    intro v w e
    funext k
    let i : Fin m := ⟨k.val / 2, by omega⟩
    have h : k = slot i 0 ∨ k = slot i 1 := by simp [slot,i,Fin.ext_iff]; omega
    rcases h with h|h
    · rw [h]; exact congrArg Complex.re (congrFun e i)
    · rw [h]; exact congrArg Complex.im (congrFun e i)
  have hd : Module.finrank ℝ (Std ℝ (2*m)) = Module.finrank ℝ (Std ℂ m) := by
    simp [Std,finrank_real_of_complex]
  exact (LinearEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩).toContinuousLinearEquiv

lemma directImage (act : action_type.{0}) {n k : ℕ} (h : n = k)
    {A D : Type} [TopologicalSpace A] [AddCommGroup A] [Module ℝ A]
    [TopologicalSpace D] [AddCommGroup D] [Module ℝ D]
    (b d : DiskSpec.E n ≃L[ℝ] A) (c : DiskSpec.E k ≃L[ℝ] D)
    (a : A ≃L[ℝ] D) (hs : sign (b.trans d.symm) = 1)
    (he : ∀ v : DiskSpec.E n, a (d v) =
      c (WithLp.toLp 2 (fun i => v (Fin.cast h.symm i))))
    (z : relativeHomology ℤ ℤ (localPair A 0) n)
    (w : relativeHomology ℤ ℤ (localPair D 0) k)
    (hz : Oriented ℤ b 1 z) (hw : Oriented ℤ c 1 w) :
    cast (congrArg (fun i : ℕ => ↥(relativeHomology ℤ ℤ (localPair D 0) (i : ℤ))) h)
      ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (induced a) z) = w := by
  subst k
  have eq : (b.trans a).trans c.symm = b.trans d.symm := by
    apply ContinuousLinearEquiv.ext
    funext v
    apply c.injective
    change c (c.symm (a (b v))) = c (d.symm (b v))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (congrArg a (d.apply_symm_apply (b v))).symm.trans (he _)
  have h := act ℤ n _ _ b c a 1 1 z w hz hw
  rw [eq,hs,Units.val_one,one_mul,one_mul,one_smul] at h
  exact h

variable {X Y P R : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace R] {m : ℕ}

def realBasis (W : VBundle ℂ X) (x : X) (a : Std ℂ m ≃ₗ[ℂ] W.E x) :
    Std ℂ m ≃L[ℝ] W.underlyingReal.E x where
  toFun := a
  invFun := a.symm
  left_inv := a.symm_apply_apply
  right_inv := a.apply_symm_apply
  map_add' := a.map_add
  map_smul' := fun r v => a.map_smul (r : ℂ) v
  continuous_toFun := a.toContinuousLinearEquiv.continuous
  continuous_invFun := a.symm.toContinuousLinearEquiv.continuous

theorem pairedFrame (W : VBundle ℂ X) (x : X) (r : W.rank = m)
    (h : W.underlyingReal.rank = 2 * W.rank) (a : Std ℂ m ≃ₗ[ℂ] W.E x) :
    ∃ d : BOrientationSpec.Frame W.underlyingReal x, ComplexFrame W h x d ∧
      ∀ z, d z = a (paired m (fun i => z (Fin.cast (h.trans (congrArg (2*·) r)).symm i))) := by
  subst m
  let e := LinearEquiv.piCongrLeft ℝ (fun _ => ℝ) (finCongr h)
  let d := ((EuclideanSpace.equiv _ ℝ).trans e.toContinuousLinearEquiv).trans
    ((paired W.rank).trans (realBasis W x a))
  refine ⟨d,⟨(Pi.basisFun ℂ (Fin W.rank)).map a,?_⟩,fun _ => rfl⟩
  intro z
  let v := paired W.rank (e z.ofLp)
  change a v = _
  have hv : v = ∑ j, v j • (Pi.basisFun ℂ (Fin W.rank)) j :=
    ((Pi.basisFun ℂ (Fin W.rank)).sum_repr v).symm
  conv => lhs; rw [hv,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,Module.Basis.map_apply]
  congr 1
  apply Complex.ext <;> simp [v,paired,e,slot] <;> rfl

lemma positiveAt (U : SphereRank.Plane Y) (M : SphereRank.Model U (2*m) R)
    (y : Y) (p : R) (hp : M.B.proj p = y) :
    ∃ c : BOrientationSpec.Frame U.V y, SphereRank.positive U y c ∧
    ∀ v, M.link.ev p v = ⟨y,c (WithLp.toLp 2 (fun i => v (Fin.cast M.link.rank i)))⟩ := by
  subst y
  exact M.oriented p

theorem realComparison {G : Type} [Group G] [TopologicalSpace G]
    {Q : PrincipalBundle G X P}
    {W : VBundle ℂ X} {w : W.Metric} {ρ : G →* GeneralLinear ℂ m}
    (A : Link ρ Q W (some w)) (h : W.underlyingReal.rank = 2 * W.rank)
    (U : SphereRank.Plane Y) (M : SphereRank.Model U (2*m) R)
    (f : C(X,Y)) (l : C(P,R)) (φ : G → rotationGroup (2*m))
    (pr : ∀ p, M.B.proj (l p) = f (Q.proj p))
    (eqv : ∀ p g, l (Q.action.act p g) = M.B.action.act (l p) (φ g))
    (eq : ∀ g v, paired m ((φ g).val.val v) = ρ g (paired m v))
    (act : action_type.{0})
    (sg : ∀ x b c, ComplexFrame W h x b → ComplexFrame W h x c →
      sign (b.trans c.symm) = 1) :
    ∃ (hr : W.underlyingReal.rank = U.V.rank)
      (a : ∀ x, W.underlyingReal.E x ≃L[ℝ] U.V.E (f x)),
      Continuous (fun z : W.underlyingReal.Total => (⟨f z.1,a z.1 z.2⟩ : U.V.Total)) ∧
      ∀ x b, ComplexFrame W h x b → ∀ z, Oriented ℤ b 1 z →
        ThomClassSpec.homologyMap W.underlyingReal U.V f a hr x z = SphereRank.generator U (f x) := by
  choose s hs using point Q
  choose u hu _ using fun x => A.linear x _ (hs x)
  choose c hc ec using fun x => positiveAt U M (f x) (l (s x))
    ((pr _).trans (congrArg f (hs x)))
  let t := (LinearEquiv.piCongrLeft ℝ (fun _ => ℝ) (finCongr M.link.rank.symm)).toContinuousLinearEquiv
  let k := t.trans (EuclideanSpace.equiv _ ℝ).symm
  let a x := ((realBasis W x (u x)).symm.trans (paired m).symm).trans (k.trans (c x))
  let F : W.Total → U.V.Total := fun z => ⟨f z.1,a z.1 z.2⟩
  have val (x v) : F (A.ev (s x) (paired m v)) = M.link.ev (l (s x)) v := by
    rw [hu,ec]
    change (⟨f x,c x (k ((paired m).symm ((realBasis W x (u x)).symm
      (realBasis W x (u x) (paired m v)))))⟩ : U.V.Total) = _
    rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have val' (p v) : F (A.ev p v) = M.link.ev (l p) ((paired m).symm v) := by
    obtain ⟨g,hg,_⟩ := API.uniqueAction Q _ p (hs (Q.proj p))
    obtain ⟨z,rfl⟩ := (paired m).surjective v
    rw [ContinuousLinearEquiv.symm_apply_apply]
    calc
      _ = F (A.ev (s (Q.proj p)) (paired m ((φ g).val.val z))) := by rw [eq,← A.act,hg]
      _ = _ := by rw [val,← hg]; simp only [Q.proj_act,hs,eqv,M.link.act]; rfl
  let hr := (h.trans (congrArg (2*·) A.rank)).trans M.link.rank.symm
  refine ⟨hr,a,?_,?_⟩
  · apply A.descent F
    exact (M.link.cont.comp ((l.continuous.comp continuous_fst).prodMk
      ((paired m).symm.continuous.comp continuous_snd))).congr fun z => (val' _ _).symm
  · intro x b hb z hz
    obtain ⟨d,hd,ed⟩ := pairedFrame W x A.rank h (u x)
    refine directImage act hr b d (c x) (a x) (sg x b d hb hd) ?_ z _ hz (hc x)
    intro v
    rw [ed]
    let y : Std ℝ (2*m) := fun i => v (Fin.cast (h.trans (congrArg (2*·) A.rank)).symm i)
    change c x (k ((paired m).symm ((realBasis W x (u x)).symm
      (realBasis W x (u x) (paired m y))))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
    rfl
end Realification

open Frames FrameEquivalence in
theorem realization (m : ℕ) : Realization m := by
  obtain ⟨B,pb,ab,num,V,g,⟨A⟩⟩ := milnorMetric m
  obtain ⟨U,M,hM⟩ := orientLink A num (fun f h => BOrientation.sign_cont f h)
    BOrientation.assembly BOrientation.transition BOrientation.fiber BundleOrientation.orientation
  obtain ⟨P,Q,std,prod⟩ := TorusLines.product ℂ m
  obtain ⟨L,l,hl,⟨J⟩⟩ := ((frameEquivalence ℂ).1 1).2.1 P
  cases l with
  | none => contradiction
  | some l =>
    obtain ⟨f,a,pr,ea⟩ := productTestMap Q prod.2.2.1
    refine ⟨U,M,L,⟨P,std.1,std.2.1,l,⟨J⟩⟩,f,?_⟩
    let δ := TorusLines.diagHom ℂ m
    let := model_group (orthoModel ℂ m)
    obtain ⟨W,w,⟨D⟩⟩ := metricLink Q δ.toMonoidHom δ.continuous
    obtain ⟨s⟩ := splitLines prod J D (fun t v i =>
      (TorusLines.scalar_eval (t i) (fun _ => v i)).symm)
    let φ := fun t => inclusion m (realBlocks m t)
    have eq (t : TorusLines.T ℂ m) (v : Std ℝ (2*m)) :
        paired m ((φ t).val.val v) = (δ t).val (paired m v) := by
      funext i
      have h (j : Fin 2) : (φ t).val.val v (slot i j) =
          (realBlocks m t i).val.val (fun k => v (slot i k)) j :=
        diagonal_apply (realBlocks m t) v i j
      change phase (fun j => (φ t).val.val v (slot i j)) =
        TorusLines.scalar (t i) * phase (fun k => v (slot i k))
      rw [funext h]
      exact realBlocks_apply _ _ _
    have h := Characteristic.TopEuler.realRank W
    obtain ⟨hr,e,he,pos⟩ := realComparison D h U M ((BG.map (inclusion m)).comp f) a φ
      (fun p => by rw [hM,pb]; exact pr p)
      (fun p t => by rw [hM,ab]; exact ea p t)
      eq DLinearSign.action (Characteristic.TopEuler.frameSign W h)
    exact ⟨⟨W,D.rank,s,h,hr,e,he,pos⟩⟩

theorem injectivity_conditional (res : OrientedTorus.restrictionType) : injectivityType :=
  finiteOfRealizations res (fun m _ => realization m)

end JointTopology.Bundles.FiniteClassification

theorem _root_.«JointTopology».«Bundles».«FiniteClassification».«classification» : _root_.«JointTopology».«Bundles».«FiniteClassification».«classificationType» :=
  @_root_.«JointTopology».«Bundles».«FiniteClassification».«classification_conditional»

theorem _root_.«JointTopology».«Bundles».«FiniteClassification».«splitting» : _root_.«JointTopology».«Bundles».«FiniteClassification».«splittingType» :=
  @_root_.«JointTopology».«Bundles».«FiniteClassification».«splitting_conditional»

theorem _root_.«JointTopology».«Bundles».«FiniteClassification».«injectivity» : _root_.«JointTopology».«Bundles».«FiniteClassification».«injectivityType» :=
  @_root_.«JointTopology».«Bundles».«FiniteClassification».«injectivity_conditional» (@_root_.«JointTopology».«OrientedTorus».«restriction»)
