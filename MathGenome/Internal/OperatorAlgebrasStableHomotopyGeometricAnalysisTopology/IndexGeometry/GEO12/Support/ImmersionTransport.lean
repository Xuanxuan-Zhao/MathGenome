import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ImmersionTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CurvatureTransport
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0102
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0602

noncomputable section
open scoped Manifold ContDiff Topology
open Filter P202.ConnectionData P202.LeviCivitaData P202.GaussWeingartenData
open SmoothManifolds.BundleOperationsData SmoothManifolds.BundleMetricData
open SmoothManifolds.MapData P202.PullbackData
open P202.MetricData (SmoothImmersion IsMetricPreserving)
open P202.CurvatureEquationsData (covariantB AmbientEquations)
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
namespace IndexGeometry.GEO12.Transport
open Geometry Atlas
variable {M N : Manifold} {f : M → N}
open Support.AtlasComparison
open P202.Geometry.ConnectionForms (pointDerivative_congr pointDerivative_global
  pointDerivative_leibniz pointDerivative_finite_expansion scalarDerivative_representative)
open P202.Geometry.PullbackConnections (pullSection pointDerivative_pullSection)
open P202.Geometry.GaussWeingarten (pairing_tangentProjection projection_decomposition inverse_on_sum)
abbrev pullD : Specs.IndexGeometry.GEO12.ImmersionTransport.pullDType := @derivativeAlong

theorem pullD_canonical : Specs.IndexGeometry.GEO12.ImmersionTransport.canonical := by
  intro M N f hf h
  have H := (maps M N f).mp hf
  exact ⟨H, connection h, ⟨metric h, pairing_eq h, isLeviCivita h⟩,
    Geo0701.C0102.canonical_pullback_exists_unique (TB N) (connection h) f H⟩

private theorem scalarRep {M : Manifold} {U : Set M} (ho : IsOpen U) {x : M} (hx : x ∈ U)
    {a : M → ℝ} (ha : ScalarOn M U a) :
    ∃ b : Global M, b.val =ᶠ[𝓝 x] a ∧ ∀ v : Tangent M x,
      scalarDerivative M.presentation b.val x (tangentEquiv M x v) = d a x v := by
  obtain ⟨b,hb,e⟩ := SmoothManifolds.exists_global_representative M.presentation x a
    ((scalars M U ho a).mp ha x hx)
  let c : Global M := ⟨b,(SmoothManifolds.mem_globalSmoothAlgebra_iff M.presentation _).mpr hb⟩
  refine ⟨c,e,fun v => ?_⟩
  rw [← derivative_eq ho ha hx, scalarDerivative_representative _ c x e,
    scalarDerivative_representative _ c x EventuallyEq.rfl]

theorem pullD_leibniz : Specs.IndexGeometry.GEO12.ImmersionTransport.leibniz := by
  intro M N f P D U ho x hx a ha s hs X
  letI := P.space.topology
  obtain ⟨t,ht⟩ := hs
  obtain ⟨b,hb,db⟩ := scalarRep ho hx ha
  have he : ∀ᶠ y in 𝓝 x, (mulSection b t).val y = alongField (f := f) (fun z => a z • s z) y := by
    filter_upwards [ht,hb] with y h e
    change b.val y • t.val y = tangentEquiv N (f y) (a y • s y)
    rw [h,e,map_smul]; rfl
  apply (tangentEquiv N (f x)).injective
  simp only [derivativeAlong, LinearEquiv.apply_symm_apply, map_add, map_smul]
  change P202.Geometry.ConnectionForms.pointDerivative D (alongField (f := f) (fun z => a z • s z)) x (field X x) = d a x (X x) • alongField s x + a x • P202.Geometry.ConnectionForms.pointDerivative D (alongField s) x (field X x)
  erw [← pointDerivative_congr P.space.bundle D (mulSection b t).val _ x ⟨mulSection b t,Eventually.of_forall fun _ => rfl⟩ he,
    pointDerivative_leibniz P.space.bundle D, hb.self_of_nhds, ht.self_of_nhds,
    pointDerivative_congr P.space.bundle D t.val _ x ⟨t,Eventually.of_forall fun _ => rfl⟩ ht,
    db (X x)]

theorem pullD_expansion : Specs.IndexGeometry.GEO12.ImmersionTransport.expansion := by
  intro M N f H P h m K D hm hk hd U V ho hv x hx hy k a E s ha he hs
  letI := P.space.topology
  choose b hb db using fun j => scalarRep ho hx (ha j)
  choose A hA using fun j => (smooth_iff hv _).mp (he j) (f x) hy
  let t (j : Fin k) := pullSection (TB N) f H P (A j)
  let r : PS P := ∑ j, mulSection (b j) (t j)
  have hr : ∀ᶠ y in 𝓝 x, r.val y = alongField s y := by
    filter_upwards [hs, eventually_all.mpr hb,
      (H x).1.tendsto.eventually (eventually_all.mpr hA)] with y ey by' ay
    simp only [r, Submodule.coe_sum, Finset.sum_apply, alongField, ey, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j _
    change (b j).val y • (A j).val (f y) = _
    rw [by' j, ay j]; rfl
  refine ⟨⟨r,hr⟩, fun X => ?_⟩
  apply (tangentEquiv N (f x)).injective
  simp only [derivativeAlong, LinearEquiv.apply_symm_apply, map_sum, map_add, map_smul]
  change P202.Geometry.ConnectionForms.pointDerivative D (alongField s) x (field X x) = _
  erw [← pointDerivative_congr P.space.bundle D r.val _ x ⟨r,Eventually.of_forall fun _ => rfl⟩ hr,
      pointDerivative_finite_expansion P.space.bundle D k b t]
  apply Finset.sum_congr rfl
  intro j _
  have dt := pointDerivative_pullSection (TB N) f H P K D hd (A j) x (field X x)
  have ds := pointDerivative_congr (TB N) K (A j).val _ (f x)
    ⟨A j,Eventually.of_forall fun _ => rfl⟩ (hA j)
  unfold P202.Geometry.ConnectionForms.pointDerivative at ds ⊢
  rw [ds] at dt
  unfold field at dt ⊢
  erw [dt, ← differentialComparison, nabla_eq h m K hm hk hv (he j) hy, db j, (hb j).self_of_nhds]
  have et : (t j).val x = field (E j) (f x) := (hA j).self_of_nhds
  rw [et]; rfl

private theorem alongCov {P : PB f} (D : PC P) {X : TangentField M} {s : Along f}
    {A : Field M.presentation} {t : PS P} {x : M}
    (ha : A.val x = field X x) (ht : ∀ᶠ y in 𝓝 x, t.val y = alongField s y) :
    letI := P.space.topology; (D.cov A t).val x = alongField (derivativeAlong D X s) x := by
  letI := P.space.topology
  simp only [alongField, derivativeAlong, LinearEquiv.apply_symm_apply]
  change _ = P202.Geometry.ConnectionForms.pointDerivative D (alongField s) x (field X x)
  erw [← pointDerivative_global P.space.bundle D t x A, ha,
    pointDerivative_congr P.space.bundle D t.val _ x ⟨t,Eventually.of_forall fun _ => rfl⟩ ht]

private theorem alongGerm {P : PB f} (D : PC P) {X : TangentField M} {s : Along f}
    {A : Field M.presentation} {t : PS P} {x : M}
    (ha : Germ X A x) (ht : ∀ᶠ y in 𝓝 x, t.val y = alongField s y) :
    letI := P.space.topology; ∀ᶠ y in 𝓝 x, (D.cov A t).val y = alongField (derivativeAlong D X s) y := by
  filter_upwards [ha,eventually_eventually_nhds.mpr ht] with y h1 h2
  exact alongCov D h1 h2

theorem pullD_action : Specs.IndexGeometry.GEO12.ImmersionTransport.action := by
  intro M N f H P h m K D hm hk hd x X Y s ha hb hs
  letI := P.space.topology
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  obtain ⟨t,ht⟩ := hs
  obtain ⟨R,hr,_⟩ := representative h m K hm hk
  have e := P202.Geometry.GaussCodazziRicci.curvature_pullback f H P K D hd hk.1 R hr A B t x
  change (D.cov A (D.cov B t)).val x - (D.cov B (D.cov A t)).val x -
    (D.cov (P202.TorsionMetricData.bracket A B) t).val x = _ at e
  rw [alongCov D hA.self_of_nhds (alongGerm D hB ht),
    alongCov D hB.self_of_nhds (alongGerm D hA ht), alongCov D (bracket_eq hA hB) ht,
    hA.self_of_nhds, hB.self_of_nhds, ht.self_of_nhds] at e
  unfold field alongField at e
  rw [← differentialComparison, ← differentialComparison, RAt_eq h m K hm hk R hr] at e
  apply (tangentEquiv N (f x)).injective
  rw [map_sub,map_sub]
  exact e

private theorem native_val (X : Field M.presentation) (x : M) :
    tangentEquiv M x (nativeField X x) = X.val x :=
  LinearEquiv.apply_symm_apply _ _

private theorem along_val {P : PB f} (t : PS P) (x : M) :
    tangentEquiv N (f x) (alongBack t x) = t.val x :=
  LinearEquiv.apply_symm_apply _ _

private theorem derivative_val {P : PB f} (D : PC P) (X : Field M.presentation) (t : PS P) (x : M) :
    letI := P.space.topology;
    tangentEquiv N (f x) (derivativeAlong D (nativeField X) (alongBack t) x) =
    (D.cov X t).val x :=
  letI := P.space.topology
  (alongCov D (native_val X x).symm (Eventually.of_forall fun y => (along_val t y).symm)).symm

open P202.CurvatureData (CurvatureTensor RepresentsCurvature)
section
variable {g : RiemannianMetric M} {h : RiemannianMetric N}
  {m : P202.MetricData.RiemannianMetric M.presentation}
  {n : P202.MetricData.RiemannianMetric N.presentation}
  {i : SmoothImmersion M.presentation N.presentation f} {P : PB f}
  {hp : letI := P.space.topology; SmoothFiberMetric P.space.bundle}
  (W : AdaptedSplitting i P hp)
  (hm : Matches g m) (hn : Matches h n)
  (hi : ∀ x v, i.differential x (tangentEquiv M x v) =
    tangentEquiv N (f x) (mfderiv M.model N.model f x v))
  (iso : IsMetricPreserving m n f i.differential)
  (hp' : letI := P.space.topology; ∀ x, hp.form x = n.form (f x))
include hm hn hi iso hp'
private theorem proj_eq (x : M) (z : Tangent N (f x)) :
    letI := P.space.topology
    letI := W.orthogonal.right.topology
    letI := W.sum.space.topology
    let w := (W.iso.equiv x).symm (tangentEquiv N (f x) z)
    tangentEquiv M x (tanPart g h f x z) = w.1 ∧
    tangentEquiv N (f x) (norPart g h f x z) = w.2.val := by
  letI := P.space.topology
  letI := W.orthogonal.right.topology
  letI := W.sum.space.topology
  let w := (W.iso.equiv x).symm (tangentEquiv N (f x) z)
  have hIso : ∀ p v u, hp.form p (i.differential p v) (i.differential p u) =
      P202.MetricData.pairing m p v u := by
    intro p v u; rw [hp']; exact iso p v u
  have ht : tangentEquiv M x (tanPart g h f x z) = w.1 := by
    obtain ⟨a,ha⟩ := (tangentEquiv M x).surjective w.1
    rw [← ha]
    apply congrArg (tangentEquiv M x)
    apply Native.metric_ext g x
    intro j
    rw [tanPart, Native.sharp_basis, g.symm x _ a]
    have e := pairing_tangentProjection i P hp W m hIso x (tangentEquiv N (f x) z)
      (tangentEquiv M x (basis x j))
    change _ = P202.MetricData.pairing m x w.1 _ at e
    rw [← ha, hm, hi, hp'] at e
    exact (hn _ _ _).symm.trans e
  refine ⟨ht, ?_⟩
  rw [norPart, map_sub, ← hi, ht]
  exact sub_eq_of_eq_add' ((LinearEquiv.apply_symm_apply (W.iso.equiv x) _).symm.trans
    (W.canonical x w))

set_option backward.isDefEq.respectTransparency true
private theorem gaussFormula
    {C : Connection (TB M)} {K : Connection (TB N)} {D : PC P}
    (hc : IsLeviCivita m C) (hk : IsLeviCivita n K)
    {R : CurvatureTensor M.presentation} {T : CurvatureTensor N.presentation}
    (hr : RepresentsCurvature C R) (ht : RepresentsCurvature K T)
    (G : P202.CurvatureEquationsData.Geometry i P hp W m C D)
    (eq : AmbientEquations G R T) : by
  letI := P.space.topology
  letI := W.orthogonal.right.topology
  let B := fun X Y => alongBack (P := P) (G.normalLift (G.second X Y))
  let F := fun X => pushed f (nativeField X)
  let dD := fun X => derivativeAlong (P := P) D (nativeField X)
  exact
    (∀ X Y, dD X (F Y) = pushed f (nabla g (nativeField X) (nativeField Y)) + B X Y ∧
      B X Y = B Y X) := by
  letI := P.space.topology
  letI := W.orthogonal.right.topology
  letI := W.sum.space.topology
  have df (X : Field M.presentation) (x : M) :
      tangentEquiv N (f x) (pushed f (nativeField X) x) = i.differential x (X.val x) := by
    rw [pushed, ← hi, native_val]
  have lift (X : Field M.presentation) : pushed f (nativeField X) =
      alongBack (P := P) (G.tangentLift X) := by
    funext x
    apply (tangentEquiv N (f x)).injective
    rw [df, along_val, G.tangentLift_val]
  have cv (X Y : Field M.presentation) (x : M) :
      tangentEquiv M x (nabla g (nativeField X) (nativeField Y) x) = (C.cov X Y).val x := by
    have rep (A : Field M.presentation) : Germ (nativeField A) A x :=
      Eventually.of_forall fun y => (native_val A y).symm
    exact (germ_val (cov_germ hm hc (rep X) (rep Y))).symm
  dsimp only
  · intro X Y
    constructor
    · funext x
      apply (tangentEquiv N (f x)).injective
      rw [lift, derivative_val, G.gauss, Pi.add_apply, map_add, along_val]
      change (G.tangentLift (C.cov X Y)).val x + _ = _ + _
      rw [G.tangentLift_val, pushed, ← hi, cv]
    · have e : G.second X Y = G.second Y X := by
        apply Subtype.ext
        funext x
        rw [G.second_val,G.second_val,G.symmetric]
      exact congrArg (fun t => alongBack (P := P) (G.normalLift t)) e

private theorem weingartenFormula
    {C : Connection (TB M)} {K : Connection (TB N)} {D : PC P}
    (hc : IsLeviCivita m C) (hk : IsLeviCivita n K)
    {R : CurvatureTensor M.presentation} {T : CurvatureTensor N.presentation}
    (hr : RepresentsCurvature C R) (ht : RepresentsCurvature K T)
    (G : P202.CurvatureEquationsData.Geometry i P hp W m C D)
    (eq : AmbientEquations G R T) : by
  letI := P.space.topology
  letI := W.orthogonal.right.topology
  letI := W.sum.space.topology
  let B := fun X Y => alongBack (P := P) (G.normalLift (G.second X Y))
  let F := fun X => pushed f (nativeField X)
  let A := fun s => alongBack (P := P) (G.normalLift s)
  let dD := fun X => derivativeAlong (P := P) D (nativeField X)
  exact
    (∀ X s x, let v := dD X (A s) x;
              -tanPart g h f x v = nativeField (G.shape s X) x ∧
              norPart g h f x v = A (G.CN.cov X s) x ∧
              ∀ Y, h.g (f x) v (F Y x) = -h.g (f x) (B X Y x) (A s x)) := by
  letI := P.space.topology
  letI := W.orthogonal.right.topology
  letI := W.sum.space.topology
  have proj := proj_eq W hm hn hi iso hp'
  have df (X : Field M.presentation) (x : M) :
      tangentEquiv N (f x) (pushed f (nativeField X) x) = i.differential x (X.val x) := by
    rw [pushed, ← hi, native_val]
  have pair (x : M) (a b : Tangent N (f x)) :
      h.g (f x) a b = hp.form x (tangentEquiv N (f x) a) (tangentEquiv N (f x) b) := by
    rw [hp']; exact (hn _ _ _).symm
  dsimp only
  · intro X s x
    let v := derivativeAlong D (nativeField X) (alongBack (P := P) (G.normalLift s)) x
    have ev : tangentEquiv N (f x) v =
        i.differential x (-(G.shape s X).val x) + ((G.CN.cov X s).val x).val := by
      unfold v
      rw [derivative_val, G.weingarten]
      change (-1 : ℝ) • (G.tangentLift (G.shape s X)).val x +
        (G.normalLift (G.CN.cov X s)).val x = _
      rw [G.tangentLift_val,G.normalLift_val,P202.Geometry.GaussWeingarten.tangent_neg_as_smul x (G.shape s X |>.val x),map_smul]
      rfl
    obtain ⟨a,b⟩ := proj x v
    have inv := inverse_on_sum i P hp W x (-(G.shape s X).val x) ((G.CN.cov X s).val x)
    have split := (congrArg (W.iso.equiv x).symm ev).trans inv
    have aa : tangentEquiv M x (tanPart g h f x v) = -(G.shape s X).val x :=
      a.trans (congrArg Prod.fst split)
    have bb : tangentEquiv N (f x) (norPart g h f x v) = ((G.CN.cov X s).val x).val :=
      b.trans (congrArg (fun p => p.2.val) split)
    refine ⟨?_,?_,?_⟩
    · apply (tangentEquiv M x).injective
      exact (map_neg (tangentEquiv M x) (tanPart g h f x v)).trans
        ((congrArg Neg.neg aa).trans ((neg_neg _).trans (native_val (G.shape s X) x).symm))
    · apply (tangentEquiv N (f x)).injective
      exact bb.trans ((along_val (P := P) (G.normalLift (G.CN.cov X s)) x).trans
        (G.normalLift_val _ x)).symm
    · intro Y
      change h.g (f x) v _ = _
      simp only [pair, df, along_val, G.normalLift_val, G.second_val]
      have hIso : ∀ p u w, hp.form p (i.differential p u) (i.differential p w) =
          P202.MetricData.pairing m p u w := by
        intro p u w; rw [hp']; exact iso p u w
      rw [pairing_tangentProjection i P hp W m hIso]
      change P202.MetricData.pairing m x ((W.iso.equiv x).symm (tangentEquiv N (f x) v)).1 _ = _
      have q : ((W.iso.equiv x).symm (tangentEquiv N (f x) v)).1 = -(G.shape s X).val x :=
        congrArg Prod.fst split
      simp only [q, map_neg (P202.MetricData.pairing m x), LinearMap.neg_apply, G.shape_val, G.adjoint]

private theorem gaussCurvature
    {C : Connection (TB M)} {K : Connection (TB N)} {D : PC P}
    (hc : IsLeviCivita m C) (hk : IsLeviCivita n K)
    {R : CurvatureTensor M.presentation} {T : CurvatureTensor N.presentation}
    (hr : RepresentsCurvature C R) (ht : RepresentsCurvature K T)
    (G : P202.CurvatureEquationsData.Geometry i P hp W m C D)
    (eq : AmbientEquations G R T) : by
  letI := P.space.topology
  letI := W.orthogonal.right.topology
  letI := W.sum.space.topology
  let B := fun X Y => alongBack (P := P) (G.normalLift (G.second X Y))
  let F := fun X => pushed f (nativeField X)
  exact
    (∀ X Y Z V x, rm g x (nativeField X x) (nativeField Y x) (nativeField Z x) (nativeField V x) =
      rm h (f x) (F X x) (F Y x) (F Z x) (F V x) +
      h.g (f x) (B X V x) (B Y Z x) - h.g (f x) (B Y V x) (B X Z x)) := by
  letI := P.space.topology
  letI := W.orthogonal.right.topology
  letI := W.sum.space.topology
  have df (X : Field M.presentation) (x : M) :
      tangentEquiv N (f x) (pushed f (nativeField X) x) = i.differential x (X.val x) := by
    rw [pushed, ← hi, native_val]
  have pair (x : M) (a b : Tangent N (f x)) :
      h.g (f x) a b = hp.form x (tangentEquiv N (f x) a) (tangentEquiv N (f x) b) := by
    rw [hp']; exact (hn _ _ _).symm
  dsimp only
  · intro X Y Z V x
    simp only [← rm_eq g m C hm hc R hr, ← rm_eq h n K hn hk T ht, native_val, df, pair]
    simp only [along_val,G.normalLift_val,G.second_val]
    have e := eq.1 X Y Z V x
    rw [hp'] at e ⊢
    exact e

private theorem codazziCurvature
    {C : Connection (TB M)} {K : Connection (TB N)} {D : PC P}
    (hc : IsLeviCivita m C) (hk : IsLeviCivita n K)
    {R : CurvatureTensor M.presentation} {T : CurvatureTensor N.presentation}
    (hr : RepresentsCurvature C R) (ht : RepresentsCurvature K T)
    (G : P202.CurvatureEquationsData.Geometry i P hp W m C D)
    (eq : AmbientEquations G R T) : by
  letI := P.space.topology
  letI := W.orthogonal.right.topology
  letI := W.sum.space.topology
  let F := fun X => pushed f (nativeField X)
  let A := fun s => alongBack (P := P) (G.normalLift s)
  exact
    (∀ X Y Z x, norPart g h f x (RAt h (f x) (F X x) (F Y x) (F Z x)) =
      A (covariantB G X Y Z) x - A (covariantB G Y X Z) x) := by
  letI := P.space.topology
  letI := W.orthogonal.right.topology
  letI := W.sum.space.topology
  have proj := proj_eq W hm hn hi iso hp'
  have df (X : Field M.presentation) (x : M) :
      tangentEquiv N (f x) (pushed f (nativeField X) x) = i.differential x (X.val x) := by
    rw [pushed, ← hi, native_val]
  dsimp only
  · intro X Y Z x
    apply (tangentEquiv N (f x)).injective
    simp only [(proj x _).2, ← RAt_eq h n K hn hk T ht, df,eq.2.1,
        map_sub,along_val,G.normalLift_val]
    rfl
private theorem compareGeometry
    {C : Connection (TB M)} {K : Connection (TB N)} {D : PC P}
    (hc : IsLeviCivita m C) (hk : IsLeviCivita n K)
    {R : CurvatureTensor M.presentation} {T : CurvatureTensor N.presentation}
    (hr : RepresentsCurvature C R) (ht : RepresentsCurvature K T)
    (G : P202.CurvatureEquationsData.Geometry i P hp W m C D)
    (eq : AmbientEquations G R T) : Comparisons g h G := by
  exact ⟨proj_eq W hm hn hi iso hp',
    gaussFormula W hm hn hi iso hp' hc hk hr ht G eq,
    weingartenFormula W hm hn hi iso hp' hc hk hr ht G eq,
    gaussCurvature W hm hn hi iso hp' hc hk hr ht G eq,
    codazziCurvature W hm hn hi iso hp' hc hk hr ht G eq⟩
end

theorem pullD_immersion : Specs.IndexGeometry.GEO12.ImmersionTransport.immersion := by
  intro M N f g h hf hi
  have H := (maps M N f).mp hf.1
  let L := SmoothManifolds.differential M.presentation N.presentation f H
  have hd (x : M) (v : Tangent M x) :
      L x (tangentEquiv M x v) = tangentEquiv N (f x) (mfderiv M.model N.model f x v) :=
    (differentialComparison M N f H x v).symm
  have inj (x : M) : Function.Injective (L x) := by
    intro u v
    obtain ⟨a,rfl⟩ := (tangentEquiv M x).surjective u
    obtain ⟨b,rfl⟩ := (tangentEquiv M x).surjective v
    rw [hd,hd]
    exact fun e => congrArg _ (hf.2 x ((tangentEquiv N (f x)).injective e))
  let i : SmoothImmersion M.presentation N.presentation f :=
    ⟨H,L,SmoothManifolds.differential_spec _ _ _ H,inj⟩
  have iso : IsMetricPreserving (metric g) (metric h) f L := by
    intro x u v
    obtain ⟨a,rfl⟩ := (tangentEquiv M x).surjective u
    obtain ⟨b,rfl⟩ := (tangentEquiv M x).surjective v
    rw [hd,hd,pairing_eq,pairing_eq,hi]
  refine ⟨i,hd,metric g,metric h,connection g,connection h,pairing_eq g,pairing_eq h,
    isLeviCivita g,isLeviCivita h,iso,?_⟩
  let P := bundle (TB N) M.presentation f H
  letI := P.space.topology
  obtain ⟨R,hr,_⟩ := representative g _ _ (pairing_eq g) (isLeviCivita g)
  obtain ⟨T,ht,_⟩ := representative h _ _ (pairing_eq h) (isLeviCivita h)
  obtain ⟨hp,D,W,G,ep,ed,eq⟩ := Geo0701.C0602.curvature_equations (metric g) (metric h) f i
    iso _ _ (isLeviCivita g) (isLeviCivita h) R T hr ht P
  exact ⟨hp,D,W,G,ep,ed,compareGeometry W (pairing_eq g) (pairing_eq h) hd iso ep
    (isLeviCivita g) (isLeviCivita h) hr ht G eq⟩

end IndexGeometry.GEO12.Transport
