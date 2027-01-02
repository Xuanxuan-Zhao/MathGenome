import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantPatchComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantClosedSeamIndex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantSeamGluing


noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative
open ExpandedFA.Fredholm Psi.Summand Set
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 400000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
  {b : SummandAction (G := G) I T}




open Neighborhood
namespace Stabilize
variable (u : Neighborhood.Frame a univ) (v : Neighborhood.Frame b univ)

def image : ImageData I G U (u.Space × v.Space) where
  P x := ((u.i x).comp (u.r x)).prodMap ((v.i x).comp (v.r x))
  R := Link.combined u v
  idem x z := by
    change (u.i x (u.r x (u.i x (u.r x z.1))), v.i x (v.r x (v.i x (v.r x z.2)))) = _
    rw [u.left x (mem_univ _),v.left x (mem_univ _)]
    rfl
  smooth z x := (u.smoothProj z.1 x (mem_univ _)).prodMk_space (v.smoothProj z.2 x (mem_univ _))
  orbit := Link.smoothCombined u v
  comm g x z := by
    change (u.i x (u.r x (u.R g z.1)),v.i x (v.r x (v.R g z.2))) = _
    rw [u.retract g x (mem_univ _),v.retract g x (mem_univ _),
      u.embed g x (mem_univ _),v.embed g x (mem_univ _)]
    rfl



def putL : SmoothArrow a (image u v).action where
  f x := (image u v).write x |>.comp ((LinearMap.inl ℂ u.Space v.Space).comp (u.i x))
  regular := by
    intro i j w x hx _
    have h := u.incl i w x (mem_univ _) hx
    have hz := h.prodMk_space (contMDiffAt_const (c := (0 : v.Space)))
    apply (((ImageData.coord (u.Space × v.Space)).toLinearMap.toContinuousLinearMap.restrictScalars ℝ).contMDiff.contMDiffAt.comp _ hz).congr_of_eventuallyEq
    filter_upwards with y
    let z := D.project y ((D.B.coord i y).symm w)
    change ((image u v).bundle.project y (ImageData.coord _ (u.i y z,0))).val = ImageData.coord _ (u.i y z,0)
    rw [ImageData.project_val,LinearEquiv.symm_apply_apply]
    congr 1
    simp [image, u.left y (mem_univ _)]
  equiv := by
    intro g x z
    apply (show Function.LeftInverse ((image u v).write x) ((image u v).read x) from
      (image u v).write_read x).injective
    change (image u v).read x ((image u v).write x (u.i x (a.act g x z),0)) =
      (image u v).read x ((image u v).move g x ((image u v).write _ (u.i _ z,0)))
    rw [ImageData.read_move,ImageData.read_write,ImageData.read_write,← ImageData.comm]
    simp [image, Link.combined, u.embed g x (mem_univ _)]

def getL : SmoothArrow (image u v).action a where
  f x := (u.r x).comp ((LinearMap.fst ℂ u.Space v.Space).comp ((image u v).read x))
  regular := by
    intro i j w x _ hx
    let z := (ImageData.coord (u.Space × v.Space)).symm w
    apply (u.proj j z.1 x (mem_univ _) hx).congr_of_eventuallyEq
    filter_upwards with y
    simp only [LinearMap.comp_apply,LinearMap.fst_apply]
    have he : (image u v).read y ((image u v).bundle.project y w) = (image u v).P y z := by
      change (ImageData.coord _).symm ((image u v).bundle.project y w).val = _
      rw [ImageData.project_val,LinearEquiv.symm_apply_apply]
    change D.B.coord j y (u.r y ((image u v).read y ((image u v).bundle.project y w)).1).val = _
    rw [he]
    simp [image, u.left y (mem_univ _)]
  equiv := by
    intro g x z
    change u.r x ((image u v).read x ((image u v).move g x z)).1 = _
    rw [ImageData.read_move]
    exact u.retract g x (mem_univ _) _

def putR : SmoothArrow b (image u v).action where
  f x := (image u v).write x |>.comp ((LinearMap.inr ℂ u.Space v.Space).comp (v.i x))
  regular := by
    intro i j w x hx _
    have h := v.incl i w x (mem_univ _) hx
    have hz := (contMDiffAt_const (c := (0 : u.Space))).prodMk_space h
    apply (((ImageData.coord (u.Space × v.Space)).toLinearMap.toContinuousLinearMap.restrictScalars ℝ).contMDiff.contMDiffAt.comp _ hz).congr_of_eventuallyEq
    filter_upwards with y
    let z := T.project y ((T.B.coord i y).symm w)
    change ((image u v).bundle.project y (ImageData.coord _ (0,v.i y z))).val = ImageData.coord _ (0,v.i y z)
    rw [ImageData.project_val,LinearEquiv.symm_apply_apply]
    congr 1
    simp [image, v.left y (mem_univ _)]
  equiv := by
    intro g x z
    apply (show Function.LeftInverse ((image u v).write x) ((image u v).read x) from
      (image u v).write_read x).injective
    change (image u v).read x ((image u v).write x (0,v.i x (b.act g x z))) =
      (image u v).read x ((image u v).move g x ((image u v).write _ (0,v.i _ z)))
    rw [ImageData.read_move,ImageData.read_write,ImageData.read_write,← ImageData.comm]
    simp [image, Link.combined, v.embed g x (mem_univ _)]

def getR : SmoothArrow (image u v).action b where
  f x := (v.r x).comp ((LinearMap.snd ℂ u.Space v.Space).comp ((image u v).read x))
  regular := by
    intro i j w x _ hx
    let z := (ImageData.coord (u.Space × v.Space)).symm w
    apply (v.proj j z.2 x (mem_univ _) hx).congr_of_eventuallyEq
    filter_upwards with y
    simp only [LinearMap.comp_apply,LinearMap.snd_apply]
    have he : (image u v).read y ((image u v).bundle.project y w) = (image u v).P y z := by
      change (ImageData.coord _).symm ((image u v).bundle.project y w).val = _
      rw [ImageData.project_val,LinearEquiv.symm_apply_apply]
    change T.B.coord j y (v.r y ((image u v).read y ((image u v).bundle.project y w)).2).val = _
    rw [he]
    simp [image, v.left y (mem_univ _)]
  equiv := by
    intro g x z
    change v.r x ((image u v).read x ((image u v).move g x z)).2 = _
    rw [ImageData.read_move]
    exact v.retract g x (mem_univ _) _

lemma readPair (x : U) (z : D.fiber x) (w : T.fiber x) :
    (image u v).read x ((putL u v).f x z + (putR u v).f x w) = (u.i x z,v.i x w) := by
  change (image u v).read x ((image u v).write x (u.i x z,0) +
    (image u v).write x (0,v.i x w)) = _
  rw [← map_add,ImageData.read_write]
  simp [image,u.left x (mem_univ _),v.left x (mem_univ _)]

def identification : SumIdentification a b (image u v).action where
  inl := putL u v
  inr := putR u v
  fst := getL u v
  snd := getR u v
  first x z w := by
    change u.r x ((image u v).read x ((putL u v).f x z + (putR u v).f x w)).1 = _
    rw [readPair]
    exact u.left x (mem_univ _) _
  second x z w := by
    change v.r x ((image u v).read x ((putL u v).f x z + (putR u v).f x w)).2 = _
    rw [readPair]
    exact v.left x (mem_univ _) _
  total x z := by
    apply (show Function.LeftInverse ((image u v).write x) ((image u v).read x) from
      (image u v).write_read x).injective
    rw [readPair]
    exact (image u v).fixed x z

theorem sumExists [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    [SecondCountableTopology G] (cut : cutoffSpec) (split : splittingSpec)
    {ι : Type} [Fintype ι] (ρ : G → Matrix ι ι ℝ)
    (hc : ∀ i j, Continuous (fun g => ρ g i j)) (hm : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (hi : Function.Injective ρ) (hu : Closed U) (a : SummandAction (G := G) I D)
    (b : SummandAction (G := G) I T) :
    ∃ (S : Psi.Summand U) (c : SummandAction (G := G) I S), Nonempty (SumIdentification a b c) := by
  letI : CompactSpace U := hu.1
  letI : BoundarylessManifold U.model U :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hu.2
  obtain ⟨W,_,hw,_,_,⟨f⟩,⟨t⟩⟩ := commonFrames cut split ρ hc hm hi a b isCompact_univ
  exact ⟨_,_,⟨identification (f.restrict hw) (t.restrict hw)⟩⟩

end Stabilize

namespace Stabilize
variable {F S R : Psi.Summand U} {h : SummandAction (G := G) I F}
  {c : SummandAction (G := G) I S} {e : SummandAction (G := G) I R}
  (u : SumIdentification a h c) (v : SumIdentification b h e)

def block (σ : D.Symb T) : S.Symb R := fun x ξ =>
  (v.inl.f x).comp ((σ x ξ).comp (u.fst.f x)) + (v.inr.f x).comp (u.snd.f x)

lemma block_apply (σ : D.Symb T) (x : U) (ξ : Cotangent U x) (z : S.fiber x) :
    block u v σ x ξ z =
      v.inl.f x (σ x ξ (u.fst.f x z)) + v.inr.f x (u.snd.f x z) := rfl

lemma block_pair (σ : D.Symb T) (x : U) (ξ : Cotangent U x) (z : D.fiber x) (w : F.fiber x) :
    block u v σ x ξ (u.inl.f x z + u.inr.f x w) =
      v.inl.f x (σ x ξ z) + v.inr.f x w := by
  rw [block_apply,u.first,u.second]

lemma block_iso (σ : D.Symb T) (x : U) (ξ : Cotangent U x)
    (hi : Function.Bijective (σ x ξ)) : Function.Bijective (block u v σ x ξ) := by
  constructor
  · intro z w he
    rw [block_apply,block_apply] at he
    have h₁ := congrArg (v.fst.f x) he
    have h₂ := congrArg (v.snd.f x) he
    rw [v.first,v.first] at h₁
    rw [v.second,v.second] at h₂
    exact (u.total x z).symm.trans (by rw [hi.1 h₁,h₂,u.total])
  · intro z
    obtain ⟨w,hw⟩ := hi.2 (v.fst.f x z)
    exact ⟨u.inl.f x w + u.inr.f x (v.snd.f x z),by rw [block_pair,hw,v.total]⟩

lemma inverse_arrow (f : SmoothArrow a b) (g : G) (x : U) (z : D.fiber x) :
    f.f _ (inverseAct a g x z) = inverseAct b g x (f.f x z) := by
  apply (show Function.LeftInverse (inverseAct b g x) (b.act g x) from inverseAct_act b g x).injective
  rw [← f.equiv,Control.act_inverseAct,Control.act_inverseAct]

lemma block_inv (σ : D.Symb T) (g : G) (x : U) (ξ : Cotangent U x)
    (hi : symbolOrbit a b σ g x ξ = σ x ξ) :
    symbolOrbit c e (block u v σ) g x ξ = block u v σ x ξ := by
  apply LinearMap.ext
  intro z
  change e.act g x (block u v σ (g⁻¹ • x) (Excision.push (backMap I g) x ξ) (inverseAct c g x z)) = _
  erw [block_apply,map_add,← v.inl.equiv,← v.inr.equiv,inverse_arrow,inverse_arrow,
    Control.act_inverseAct]
  exact congrArg (fun w => v.inl.f x w + v.inr.f x (u.snd.f x z))
    (LinearMap.congr_fun hi (u.fst.f x z))

def seam (p : Seam a b) (hc : ContinuousSeam p.K (fun _ r => block u v (p.s r))) :
    Seam c e where
  K := p.K
  compact := p.compact
  stable := p.stable
  s r := block u v (p.s r)
  continuous := hc
  iso x r ξ hx := block_iso u v _ x ξ (p.iso x r ξ hx)
  rays x r ξ hx t ht := by
    apply LinearMap.ext
    intro z
    rw [block_apply,block_apply,p.rays x r ξ hx t ht]
  center x hx ξ := by
    apply LinearMap.ext
    intro z
    rw [block_apply,block_apply,p.center x hx ξ]
  invariant g x r ξ hx := block_inv u v _ g x ξ (p.invariant g x r ξ hx)


open Exterior LocalApprox Filter Topology

lemma arrowCont (f : SmoothArrow a b) (i j x : U)
    (hi : x ∈ D.B.patch i) (hj : x ∈ T.B.patch j) :
    ContinuousAt (matrix i j f.f) x :=
  continuousAt_clm_apply.mpr fun w => (f.regular i j w x hi hj).continuousAt

abbrev Params (U : Manifold) := ℝ × U × ℝ × Ray U

def domain (D T : Psi.Summand U) (K : Set U) (i : U) : Set (Params U) :=
  {z | z.1 ∈ Icc (0:ℝ) 1 ∧ z.2.1 ∈ operatorPatch D.B T.B i ∧
    Edge K z.2.1 z.2.2.1 (cov i z.2.1 z.2.2.2)}

def symMatrix (p : ℝ → ℝ → D.Symb T) (i j : U) (z : Params U) :=
  matrix (D := D) (T := T) j j (fun x => p z.1 z.2.2.1 x (cov i x z.2.2.2)) z.2.1

def rechart (y i : U) (t : Params U) : Params U :=
  (t.1,t.2.1,t.2.2.1,fun l => cov i t.2.1 t.2.2.2 (chartBasis y t.2.1 l))

lemma rechart_cont (y i : U) (z : Params U) (hy : z.2.1 ∈ chartDomain y)
    (hi : z.2.1 ∈ chartDomain i) : ContinuousAt (rechart y i) z := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin U.dim => ℝ)
  have h := (transitionRay y i (z.2.1,z.2.2.2) hy hi).continuousAt.comp
    (f := fun t : Params U => (t.2.1,t.2.2.2))
    (continuous_snd.fst.prodMk continuous_snd.snd.snd).continuousAt
  exact continuous_fst.continuousAt.prodMk (continuous_snd.fst.continuousAt.prodMk
    (continuous_snd.snd.fst.continuousAt.prodMk (L.continuous.continuousAt.comp h)))

lemma symMatrix_chart (p : ℝ → ℝ → D.Symb T) (i y : U) :
    symMatrix p i y = symMatrix p y y ∘ rechart y i := by
  funext t
  apply ContinuousLinearMap.ext
  intro w
  change incl T y t.2.1 (p t.1 t.2.2.1 t.2.1 (cov i t.2.1 t.2.2.2) (Exterior.proj D y t.2.1 w)) =
    incl T y t.2.1 (p t.1 t.2.2.1 t.2.1 (cov y t.2.1
      (fun l => cov i t.2.1 t.2.2.2 (chartBasis y t.2.1 l))) (Exterior.proj D y t.2.1 w))
  rw [cov_coords]

lemma symCont {K : Set U} (p : ℝ → ℝ → D.Symb T) (hp : ContinuousSeam K p) (i : U) (z : Params U) (hz : z ∈ domain S R K i) :
    ContinuousWithinAt (symMatrix p i z.2.1) (domain S R K i) z := by
  let y := z.2.1
  let f := rechart y i
  have cf : ContinuousAt f z := rechart_cont y i z (mem_extChartAt_source y) hz.2.1.1.1
  have eq (t : Params U) : cov y (f t).2.1 (f t).2.2.2 = cov i t.2.1 t.2.2.2 :=
    cov_coords y _ _
  let O := {t : Params U | t.2.1 ∈ operatorPatch D.B T.B y}
  have ho : O ∈ 𝓝 z := (continuous_snd.fst : Continuous (fun t : Params U => t.2.1)).continuousAt
    ((chartOpen D T y).mem_nhds ⟨⟨mem_extChartAt_source y,D.B.covers y⟩,T.B.covers y⟩)
  have hm : MapsTo f (domain S R K i ∩ O) (domain D T K y) := by
    intro t ht
    exact ⟨ht.1.1,ht.2,by rw [eq]; exact ht.1.2.2⟩
  have cm : ContinuousWithinAt (symMatrix p y y) (domain D T K y) (f z) :=
    continuousWithinAt_clm_apply.mpr fun w => hp y w _ (hm ⟨hz,mem_of_mem_nhds ho⟩)
  rw [symMatrix_chart p i z.2.1]
  exact (continuousWithinAt_inter ho).mp (cm.comp cf.continuousWithinAt hm)

lemma block_cont {K : Set U} (p : ℝ → ℝ → D.Symb T) (hp : ContinuousSeam K p) :
    ContinuousSeam K (fun t r => block u v (p t r)) := by
  intro i w z hz
  let y := z.2.1
  have cx : ContinuousAt (fun t : Params U => t.2.1) z := continuous_snd.fst.continuousAt
  have c₁ := ((arrowCont u.fst i y y hz.2.1.1.2 (D.B.covers y)).comp cx).clm_apply
    (continuousAt_const (y := w))
  have c₂ := ((arrowCont u.snd i y y hz.2.1.1.2 (F.B.covers y)).comp cx).clm_apply
    (continuousAt_const (y := w))
  have c₃ := (symCont (S := S) (R := R) p hp i z hz).clm_apply c₁.continuousWithinAt
  have c₄ := ((arrowCont v.inl y i y (T.B.covers y) hz.2.1.2).comp cx).continuousWithinAt.clm_apply c₃
  have c₅ := ((arrowCont v.inr y i y (F.B.covers y) hz.2.1.2).comp cx).clm_apply c₂
  have eq (t : Params U) (x : U) (η : Cotangent U x) (z' : S.fiber x) :
      incl R i x (block u v (p t.1 t.2.2.1) x η z') =
      incl R i x (v.inl.f x (proj T y x (incl T y x
        (p t.1 t.2.2.1 x η (proj D y x (incl D y x (u.fst.f x z'))))))) +
      incl R i x (v.inr.f x (proj F y x (incl F y x (u.snd.f x z')))) := by
    rw [block_apply,map_add,retract,retract,retract]
  exact (c₄.add c₅.continuousWithinAt).congr
    (fun t _ => eq t _ (cov i t.2.1 t.2.2.2) (proj S i t.2.1 w))
    (eq z _ (cov i z.2.1 z.2.2.2) (proj S i z.2.1 w))

end Stabilize

theorem stabilizationExists : ComparisonSpec.stabilizationExists := by
  intro cut split _ _ _ _ _ _ L H G ι _ _ _ I _ _ _ _ _ _ _ _ ρ hc hm hi U _ _ D T F a b hu p h
  obtain ⟨S,c,⟨u⟩⟩ := Stabilize.sumExists cut split ρ hc hm hi hu a h
  obtain ⟨R,e,⟨v⟩⟩ := Stabilize.sumExists cut split ρ hc hm hi hu b h
  exact ⟨S,R,c,e,Stabilize.seam u v p (Stabilize.block_cont u v _ p.continuous),
    ⟨u,v,rfl,fun x r ξ _ z w => Stabilize.block_pair u v (p.s r) x ξ z w⟩⟩

open D01_02 Localized Excision
variable {M N : Manifold} [MulAction G M] [MulAction G N]
  [ContMDiffSMul I M.model ∞ G M] [ContMDiffSMul I N.model ∞ G N]
  {A B : Psi.Summand M} {C E : Psi.Summand N}
  {α : SummandAction (G := G) I A} {β : SummandAction (G := G) I B}
  {γ : SummandAction (G := G) I C} {δ : SummandAction (G := G) I E}
  {i : Inclusion U M} {j : Inclusion U N} {W : Set U}

lemma PatchMap.atPoint (f : PatchMap i j W α γ)
    (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x)
    (g : G) (x : U) (hx : x ∈ W) (s : ∀ y, A.fiber y) (t : ∀ y, C.fiber y)
    (he : t (j.f (g⁻¹ • x)) = f.f _ (s _)) :
    f.f x (α.act g (i.f x) (s _)) = γ.act g (j.f x) (t _) := by
  classical
  have ext (z : N) : ∃ v : C.fiber z, ∀ y, ∀ h : j.f y = z,
      v = moveFiber C h (f.f y (s _)) := by
    by_cases h : ∃ y, j.f y = z
    · obtain ⟨y,rfl⟩ := h
      refine ⟨f.f y (s _),fun w hw => ?_⟩
      obtain rfl := j.embedding.injective hw
      rfl
    · exact ⟨0,fun y hy => (h ⟨y,hy⟩).elim⟩
  choose t' ht' using ext
  have eq (y : U) : t' (j.f y) = f.f y (s _) := ht' _ y rfl
  have hv : t' (g⁻¹ • j.f x) = t (g⁻¹ • j.f x) := by
    rw [← hj,eq,he]
  exact (f.equiv g x hx s t' (fun y _ => eq y)).trans (congrArg (γ.act g (j.f x)) hv)

def PatchEquiv.regular (f : PatchEquiv i j W α γ)
    (hf : Move.RegularOn i j A C W f.toMap.f)
    (hg : Move.RegularOn j i C A W f.invMap.f) : Move.PatchIso i j A C W :=
  ⟨f.toMap.f,f.invMap.f,f.right,f.left,hf,hg⟩

variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]

lemma valueComparison (cut : cutoffSpec) (unit : unitarizeSpec) (strong : strongAverageSpec)
    (path : pathInvariantSpec) (ci : compactInvariantSpec) (hm : Closed M) (hn : Closed N)
    {p : Seam α β} {q : Seam γ δ} {k : G → ℂ → ℤ}
    (hp : ClosedValue p k) (hq : ClosedValue q k) :
    ∀ l, ClosedValue p l ↔ ClosedValue q l := by
  intro l
  constructor
  · intro hl
    exact (closedValueUnique cut unit strong path ci hm p).unique hp hl ▸ hq
  · intro hl
    exact (closedValueUnique cut unit strong path ci hn q).unique hq hl ▸ hp

theorem PatchMatch.smoothComparison [LocallyCompactSpace U] [BoundarylessManifold U.model U]
    (cut : cutoffSpec) (unit : unitarizeSpec) (strong : strongAverageSpec)
    (path : pathInvariantSpec) (ci : compactInvariantSpec) (hm : Closed M) (hn : Closed N)
    {p : Seam α β} {q : Seam γ δ} (m : PatchMatch i j p q)
    (hp : Psi.HomogeneousSymbol 0 (extendSym (p.s 1)))
    (hq : Psi.HomogeneousSymbol 0 (extendSym (q.s 1)))
    {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {d' : PositiveDensity N} {ν' : Sobolev.DensityMeasure d'}
    {X : InvariantSpace ν α} {Y : InvariantSpace ν β}
    {Z : InvariantSpace ν' γ} {V : InvariantSpace ν' δ}
    (r : Multipliers X Y p) (t : Multipliers Z V q)
    (sa : Move.RegularOn i j A C m.W m.src.toMap.f)
    (ra : Move.RegularOn j i C A m.W m.src.invMap.f)
    (sb : Move.RegularOn i j B E m.W m.dst.toMap.f)
    (rb : Move.RegularOn j i E B m.W m.dst.invMap.f)
    (mul : ∀ x ∈ m.W, ∀ v, t.m (j.f x) (m.src.toMap.f x v) =
      m.dst.toMap.f x (r.m (i.f x) v)) :
    ∀ k, ClosedValue p k ↔ ClosedValue q k := by
  have sub : p.K ⊆ i.f '' m.W := m.srcCore ▸ image_mono m.sub
  have core : q.K ⊆ j.f '' (i.f ⁻¹' p.K) := by
    rw [m.dstCore,m.srcCore]
    exact image_mono (subset_preimage_image _ _)
  obtain ⟨k,h₁,h₂⟩ := smoothPatchIndex cut strong path ci hm hn r t m.hi m.hj
    m.opened m.invariant sub core (m.src.regular sa ra) (m.dst.regular sb rb)
    (m.src.toMap.atPoint m.hj) (m.dst.toMap.atPoint m.hj) (m.src.invMap.atPoint m.hi)
    mul (fun x hx ξ hξ => m.block x hx 1 ξ ⟨by simp,Or.inl rfl,Or.inr hξ⟩)
  exact valueComparison cut unit strong path ci hm hn (p := p) (q := q) (k := k)
    ⟨p,Path.refl p,hp,h₁⟩ ⟨q,Path.refl q,hq,h₂⟩


namespace SmoothArrow
open Exterior
variable (f : SmoothArrow a b)

def onSection (s : D.sections) : T.sections := by
  have hs : T.B.SectionOn univ (fun x => (f.f x (value s x)).val) := by
    intro j l x hx
    have h : ContMDiffAt U.model 𝓘(ℝ,Fin D.B.rank → ℂ) ∞
        (fun y => D.B.coord x y (s.val.val y)) x :=
      contMDiffAt_pi_module_iff.mpr fun k => (s.val.property x k).contMDiffAt
        ((isOpen_univ.inter (D.B.opened x)).mem_nhds ⟨mem_univ _,D.B.covers x⟩)
    have hm := smoothMatrix (J := U.model) (k := matrix x j f.f) (y := x)
      (fun w => f.regular x j w x (D.B.covers x) hx.2)
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_pi_module_iff.mp (hm.clm_apply h) l).congr_of_eventuallyEq
    filter_upwards with y
    change T.B.coord j y (f.f y (value s y)).val l = T.B.coord j y
      (f.f y (D.project y ((D.B.coord x y).symm (D.B.coord x y (s.val.val y))))).val l
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨⟨_,hs⟩,sub_eq_zero.mpr ?_⟩
  apply Subtype.ext
  funext x
  rw [T.point]
  exact sub_eq_zero.mp (f.f x (value s x)).property

lemma onSection_val (s : D.sections) (x : U) :
    value (f.onSection s) x = f.f x (value s x) :=
  Subtype.ext (value_eq (f.onSection s) x)

def op : D.Op T where
  toFun := f.onSection
  map_add' s t := Move.extVal fun x => by
    rw [onSection_val,Move.val_add,map_add,Move.val_add,onSection_val,onSection_val]
  map_smul' r s := Move.extVal fun x => by
    change value _ x = value (r • f.onSection s) x
    rw [onSection_val,Move.val_smul,map_smul,Move.val_smul,onSection_val]

lemma op_val (s : D.sections) (x : U) : value (f.op s) x = f.f x (value s x) :=
  f.onSection_val s x

lemma translates {d : PositiveDensity U} {ν : Sobolev.DensityMeasure d}
    (X : InvariantSpace ν a) (g : G) (s : D.sections) (x : U) :
    value (X.rep g s) x = a.act g x (value s _) :=
  Subtype.ext ((value_eq _ _).trans (X.translates g s x))

lemma op_equiv {d : PositiveDensity U} {ν : Sobolev.DensityMeasure d}
    {d' : PositiveDensity U} {ν' : Sobolev.DensityMeasure d'}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν' b) (g : G) (s : D.sections) :
    f.op (X.rep g s) = Y.rep g (f.op s) := by
  apply Move.extVal
  intro x
  rw [op_val,translates,translates,op_val,f.equiv]

end SmoothArrow

namespace SumIdentification
variable {F S : Psi.Summand U} {h : SummandAction (G := G) I F}
  {c : SummandAction (G := G) I S} (u : SumIdentification a h c)
open SmoothArrow

def sections : (D.sections × F.sections) ≃ₗ[ℂ] S.sections where
  toLinearMap := u.inl.op.coprod u.inr.op
  invFun z := (u.fst.op z,u.snd.op z)
  left_inv := by
    rintro ⟨z,w⟩
    change (u.fst.op (u.inl.op z + u.inr.op w),u.snd.op (u.inl.op z + u.inr.op w)) = (z,w)
    apply Prod.ext
    · apply Move.extVal
      intro x
      simp only [op_val,Move.val_add,u.first]
    · apply Move.extVal
      intro x
      simp only [op_val,Move.val_add,u.second]
  right_inv z := by
    change u.inl.op (u.fst.op z) + u.inr.op (u.snd.op z) = z
    apply Move.extVal
    intro x
    rw [Move.val_add,op_val,op_val,op_val,op_val,u.total]

lemma sections_equiv {d : PositiveDensity U} {ν : Sobolev.DensityMeasure d}
    {d' : PositiveDensity U} {ν' : Sobolev.DensityMeasure d'}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν' c) (g : G) (s : D.sections) :
    u.sections (X.rep g s,0) = Y.rep g (u.sections (s,0)) := by
  change u.inl.op (X.rep g s) + u.inr.op 0 = Y.rep g (u.inl.op s + u.inr.op 0)
  rw [map_zero,add_zero,add_zero,u.inl.op_equiv X Y]

end SumIdentification

lemma IdentityStabilization.liftComparison
    {F S R : Psi.Summand U} {h : SummandAction (G := G) I F}
    {c : SummandAction (G := G) I S} {e : SummandAction (G := G) I R}
    {p : Seam a b} {q : Seam c e} (m : IdentityStabilization p h q)
    (cut : cutoffSpec) (unit : unitarizeSpec) (strong : strongAverageSpec)
    (path : pathInvariantSpec) (ci : compactInvariantSpec) (hu : Closed U)
    {d : PositiveDensity U} {ν : Sobolev.DensityMeasure d}
    {X : InvariantSpace ν a} {Y : InvariantSpace ν b}
    {Z : InvariantSpace ν c} {V : InvariantSpace ν e}
    (l : Lift X Y p) (r : Lift Z V q)
    (hblock : ∀ x w, r.P (m.src.sections (x,w)) = m.dst.sections (l.P x,w)) :
    ∀ k, ClosedValue p k ↔ ClosedValue q k := by
  have eq := identityBlock X Y l r (F := ↥F.sections) m.src.sections m.dst.sections
    (m.src.sections_equiv X Z) (m.dst.sections_equiv Y V) hblock
  exact valueComparison cut unit strong path ci hu hu (p := p) (q := q) (k := l.value)
    ⟨p,Path.refl p,LocalTriple.Construction.principal_hom l.principal,l.computes ci hu⟩
    ⟨q,Path.refl q,LocalTriple.Construction.principal_hom r.principal,eq.symm ▸ r.computes ci hu⟩


namespace SmoothArrow
variable (f : SmoothArrow a b)
open Exterior

def coeff (i x : U) :=
  (incl T i x).comp ((f.f x).comp (proj D i x))

def differential : DifferentialOperator D.B T.B 0 where
  act := extendOp f.op
  coeff i x _ _ := LinearMap.toMatrix' (f.coeff i x)
  smooth := by
    intro i k hk w l j x hx
    apply ContMDiffAt.contMDiffWithinAt
    simp only [LinearMap.toMatrix'_apply]
    exact contMDiffAt_pi_module_iff.mp (f.regular i i (Pi.single j 1) x hx.1.2 hx.2) l
  formula := by
    intro i x hx s l
    simp only [zero_add,Finset.sum_range_one,Finset.univ_unique,Finset.sum_singleton,
      SymbolRules.jetZero hx.1.1]
    have he := congrFun (LinearMap.toMatrix'_mulVec (f.coeff i x) (D.B.coord i x (s.val x))) l
    apply Eq.trans _ he.symm
    change T.B.coord i x ((f.op (D.proj s)).val.val x) l =
      T.B.coord i x (f.f x (D.project x ((D.B.coord i x).symm (D.B.coord i x (s.val x))))).val l
    rw [LinearEquiv.symm_apply_apply,← value_eq,op_val]
    have hv : value (D.proj s) x = D.project x (s.val x) := by
      apply Subtype.ext
      rw [value_eq]
      exact D.point s x
    rw [hv]

lemma principal (hu : Closed U) : Principal 0 f.op (fun x _ => f.f x) := by
  have he : f.differential.symbol = extendSym (D := D) (T := T) (fun x _ => f.f x) := by
    funext x ξ
    have hm : f.differential.symbolMatrix x ξ = LinearMap.toMatrix' (f.coeff x x) := by
      ext i j
      simp [DifferentialOperator.symbolMatrix,differential,RCLike.re_to_complex,RCLike.im_to_complex]
    apply LinearMap.ext
    intro z
    simp only [DifferentialOperator.symbol,hm,Matrix.toLin'_toMatrix',LinearMap.comp_apply,
      LinearEquiv.coe_coe,coeff,incl,Exterior.proj,LinearEquiv.symm_apply_apply]
    rfl
  have hp := LocalCalculus.differential hu f.differential
  rw [he,Nat.cast_zero] at hp
  exact hp
end SmoothArrow

lemma principal_comp {S : Psi.Summand U} (hu : Closed U)
    {P : D.Op T} {Q : T.Op S} {σ : D.Symb T} {τ : T.Symb S}
    (hp : Principal 0 P σ) (hq : Principal 0 Q τ) :
    Principal 0 (Q.comp P) (fun x ξ => (τ x ξ).comp (σ x ξ)) := by
  have h := LocalCalculus.composition hu hp hq
  have he : (extendOp Q).comp (extendOp P) = extendOp (Q.comp P) := by
    apply LinearMap.ext
    intro z
    have e : T.proj (P (D.proj z)).val = P (D.proj z) :=
      Subtype.ext (sub_eq_zero.mp (P (D.proj z)).property)
    change (Q (T.proj (P (D.proj z)).val)).val = (Q (P (D.proj z))).val
    rw [e]
  have hs : (fun x ξ => (extendSym τ x ξ).comp (extendSym σ x ξ)) =
      extendSym (D := D) (T := S) (fun x ξ => (τ x ξ).comp (σ x ξ)) := by
    funext x ξ
    apply LinearMap.ext
    intro z
    let w := σ x ξ (D.project x z)
    have e : T.project x w.val = w := Subtype.ext (sub_eq_zero.mp w.property)
    change (τ x ξ (T.project x w.val)).val = (τ x ξ w).val
    rw [e]
  rw [zero_add,he,hs] at h
  exact h

lemma principal_add {P Q : D.Op T} {σ τ : D.Symb T} (hu : Closed U)
    (hp : Principal 0 P σ) (hq : Principal 0 Q τ) :
    Principal 0 (P + Q) (fun x ξ => σ x ξ + τ x ξ) := by
  have h₀ := LocalTriple.principalSub hu hq hq (s := 0) (by intros; exact (sub_self _).symm)
  rw [sub_self (extendOp Q)] at h₀
  have hn := LocalTriple.principalSub hu h₀ hq (s := -extendSym τ) (by intros; exact (zero_sub _).symm)
  rw [zero_sub (extendOp Q)] at hn
  have ht := LocalTriple.principalSub hu hp hn
    (s := extendSym (D := D) (T := T) (fun x ξ => σ x ξ + τ x ξ)) (by
      intro x ξ _
      change _ = _ - -extendSym τ x ξ
      rw [sub_neg_eq_add]
      rfl)
  rw [sub_neg_eq_add (extendOp P) (extendOp Q)] at ht
  exact ht

namespace Stabilize
variable {F S R : Psi.Summand U} {h : SummandAction (G := G) I F}
  {c : SummandAction (G := G) I S} {e : SummandAction (G := G) I R}
  (u : SumIdentification a h c) (v : SumIdentification b h e)

def addId (p : Seam a b) := seam u v p (block_cont u v _ p.continuous)

lemma transportPath {p p' : Seam a b} {q : Seam c e} (m : IdentityStabilization p h q)
    (hp : Path p p') : Path q (addId m.src m.dst p') := by
  obtain ⟨K,hk,st,sub,sub',w,hw,sw,ends⟩ := hp
  refine ⟨K,hk,st,m.core ▸ sub,sub',fun t => addId m.src m.dst (w t),
    block_cont m.src m.dst _ hw,sw,?_⟩
  intro x r ξ hx
  obtain ⟨h₀,h₁⟩ := ends x r ξ hx
  constructor
  · apply LinearMap.ext
    intro z
    change block m.src m.dst ((w 0).s r) x ξ z = _
    rw [block_apply,h₀,← m.block x r ξ (hx.mono sub),m.src.total]
  · apply LinearMap.ext
    intro z
    change block m.src m.dst ((w 1).s r) x ξ z = block m.src m.dst (p'.s r) x ξ z
    rw [block_apply,block_apply,h₁]

def op (P : D.Op T) : S.Op R :=
  v.inl.op.comp (P.comp u.fst.op) + v.inr.op.comp u.snd.op

lemma op_pair (P : D.Op T) (z : D.sections) (w : F.sections) :
    op u v P (u.sections (z,w)) = v.sections (P z,w) := by
  have hs := u.sections.symm_apply_apply (z,w)
  have hf : u.fst.op (u.sections (z,w)) = z := congrArg Prod.fst hs
  have hg : u.snd.op (u.sections (z,w)) = w := congrArg Prod.snd hs
  change v.inl.op (P (u.fst.op (u.sections (z,w)))) + v.inr.op (u.snd.op (u.sections (z,w))) = _
  rw [hf,hg]
  rfl

lemma smoothValue (cut : cutoffSpec) (unit : unitarizeSpec) (strong : strongAverageSpec)
    (path : pathInvariantSpec) (ci : compactInvariantSpec) (hu : Closed U) (p : Seam a b)
    (hp : Psi.HomogeneousSymbol 0 (extendSym (p.s 1))) :
    ∀ k, ClosedValue p k ↔ ClosedValue (addId u v p) k := by
  obtain ⟨d,ν,spaces⟩ := commonDensity (G := G) unit hu I
  obtain ⟨X⟩ := spaces D a
  obtain ⟨Y⟩ := spaces T b
  obtain ⟨Z⟩ := spaces S c
  obtain ⟨V⟩ := spaces R e
  obtain ⟨W⟩ := spaces F h
  obtain ⟨l⟩ := liftExists X Y strong path ci hu hp
  have hs : Principal 0 (op u v l.P) ((addId u v p).s 1) :=
    principal_add hu (principal_comp hu (principal_comp hu (u.fst.principal hu) l.principal)
      (v.inl.principal hu)) (principal_comp hu (u.snd.principal hu) (v.inr.principal hu))
  have he : ∀ g s, op u v l.P (Z.rep g s) = V.rep g (op u v l.P s) := by
    intro g s
    have eq : ∀ x, l.P (X.rep g x) = Y.rep g (l.P x) := by
      rw [← l.src,← l.dst]
      exact l.model.commutes g
    simp only [op,LinearMap.add_apply,LinearMap.comp_apply,u.fst.op_equiv Z X,
      u.snd.op_equiv Z W,eq,v.inl.op_equiv Y V,v.inr.op_equiv W V,map_add]
  obtain ⟨r,hr⟩ := liftSpecified Z V hu (p := addId u v p) hs he
  let m : IdentityStabilization p h (addId u v p) :=
    ⟨u,v,rfl,fun x t ξ _ z w => block_pair u v (p.s t) x ξ z w⟩
  apply m.liftComparison cut unit strong path ci hu l r
  rw [hr]
  exact op_pair u v l.P

end Stabilize

theorem stabilizationComparison : ComparisonSpec.stabilizationComparison := by
  intro cut _ _ _ unit strong path ci L H G ι _ _ _ I _ _ _ _ _ _ _ _ ρ hc hm hi U _ _ D T F a b hu p h S R c e q m
  obtain ⟨p',pp',hp'⟩ := closedApprox cut p hu
  intro k
  exact (closedValuePath pp' k).trans ((Stabilize.smoothValue m.src m.dst cut unit strong path ci hu p' hp' k).trans
    (closedValuePath (Stabilize.transportPath m pp') k).symm)

def SmoothMap.arrow {m : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x}
    (hm : SmoothMap a b m) : SmoothArrow a b where
  f := m
  equiv := hm.1
  regular i j w x hx hy := contMDiffAt_pi_module_iff.mpr fun k =>
    (hm.2 i j w k).contMDiffAt (((D.B.opened i).inter (T.B.opened j)).mem_nhds ⟨hx,hy⟩)

lemma multipliersOfArrows (strong : strongAverageSpec) (path : pathInvariantSpec)
    (ci : compactInvariantSpec) (hu : Closed U) {p : Seam a b}
    (hp : Psi.HomogeneousSymbol 0 (extendSym (p.s 1)))
    {d : PositiveDensity U} {ν : Sobolev.DensityMeasure d}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b)
    (m : SmoothArrow a b) (n : SmoothArrow b a)
    (inv : ∀ x ∉ p.K, Function.LeftInverse (n.f x) (m.f x) ∧ Function.LeftInverse (m.f x) (n.f x))
    (out : ∀ x ∉ p.K, ∀ ξ, ξ ≠ 0 → p.s 1 x ξ = m.f x) :
    ∃ r : Multipliers X Y p, r.m = m.f := by
  obtain ⟨l⟩ := liftExists X Y strong path ci hu hp
  refine ⟨⟨m.f,n.f,m.op,n.op,m.op_val,n.op_val,fun x hx => (inv x hx).1,
    fun x hx => (inv x hx).2,out,?_,m.op_equiv X Y,m.principal hu,?_⟩,rfl⟩
  · intro g x ξ _
    apply LinearMap.ext
    intro z
    change b.act g x (m.f (g⁻¹ • x) (inverseAct a g x z)) = m.f x z
    rw [← m.equiv,Control.act_inverseAct]
  · have H := LocalTriple.principalSub hu (m.principal hu) l.principal
      (s := extendSym (D := D) (T := T) (fun x ξ => m.f x - p.s 1 x ξ))
      (fun _ _ _ => rfl)
    obtain ⟨C,K,b',_,_,hb,he⟩ := H
    exact ⟨C,b',hb.1,he⟩

lemma zeroDimMultipliers (strong : strongAverageSpec) (path : pathInvariantSpec)
    (ci : compactInvariantSpec) (hu : Closed U) (hd : U.dim = 0) (p : Seam a b)
    {d : PositiveDensity U} {ν : Sobolev.DensityMeasure d}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b) :
    ∃ r : Multipliers X Y p, (∀ x ∈ p.K, r.m x = 0) ∧ ∀ x ∉ p.K, r.m x = p.s 0 x 0 := by
  classical
  obtain ⟨_,_,m,n,sm,sn,out⟩ := smoothFlatZeroDim hd p
  let f := fun x => if x ∈ p.K then 0 else m x
  have sf : SmoothMap a b f := by
    refine ⟨?_,fun _ _ _ _ => scalarZeroDim hd _ _⟩
    intro g x z
    have st : g⁻¹ • x ∈ p.K ↔ x ∈ p.K :=
      ⟨fun h => by simpa using p.stable g _ h,p.stable _ _⟩
    by_cases hx : x ∈ p.K
    · simp [f,hx,st.mpr hx]
    · simpa only [f,ite_eq_right hx,ite_eq_right (mt st.mp hx)] using sm.1 g x z
  obtain ⟨r,hr⟩ := multipliersOfArrows strong path ci hu (homogeneousZeroDim hd hu p)
    X Y sf.arrow sn.arrow (by
      intro x hx
      simpa only [SmoothMap.arrow,f,ite_eq_right hx] using (out x hx).2)
    (fun x _ ξ hn => (hn (zeroCovector hd x ξ)).elim)
  refine ⟨r,?_,?_⟩
  · intro x hx
    simp [hr,SmoothMap.arrow,f,hx]
  · intro x hx
    simp [hr,SmoothMap.arrow,f,hx,(out x hx).1]

theorem PatchMatch.zeroDimComparison
    (cut : cutoffSpec) (unit : unitarizeSpec) (strong : strongAverageSpec)
    (path : pathInvariantSpec) (ci : compactInvariantSpec) (hm : Closed M) (hn : Closed N)
    {p : Seam α β} {q : Seam γ δ} (m : PatchMatch i j p q)
    (du : U.dim = 0) (dm : M.dim = 0) (dn : N.dim = 0) :
    ∀ k, ClosedValue p k ↔ ClosedValue q k := by
  let : CompactSpace M := hm.1
  let : LocallyCompactSpace U := i.embedding.locallyCompactSpace
  let : BoundarylessManifold U.model U := openBoundary i hm (fun h => i.smoothInverse h)
  obtain ⟨d,ν,spaces⟩ := commonDensity (G := G) unit hm I
  obtain ⟨X⟩ := spaces A α
  obtain ⟨Y⟩ := spaces B β
  obtain ⟨d',ν',spaces'⟩ := commonDensity (G := G) unit hn I
  obtain ⟨Z⟩ := spaces' C γ
  obtain ⟨V⟩ := spaces' E δ
  obtain ⟨r,r₀,r₁⟩ := zeroDimMultipliers strong path ci hm dm p X Y
  obtain ⟨t,t₀,t₁⟩ := zeroDimMultipliers strong path ci hn dn q Z V
  apply m.smoothComparison cut unit strong path ci hm hn (homogeneousZeroDim dm hm p)
    (homogeneousZeroDim dn hn q) r t (fun _ _ _ _ => scalarZeroDim du _ _)
    (fun _ _ _ _ => scalarZeroDim du _ _) (fun _ _ _ _ => scalarZeroDim du _ _)
    (fun _ _ _ _ => scalarZeroDim du _ _)
  intro x hx z
  by_cases h : x ∈ m.K
  · rw [r₀ _ (by rw [m.srcCore]; exact mem_image_of_mem _ h),
      t₀ _ (by rw [m.dstCore]; exact mem_image_of_mem _ h)]
    simp
  · have hp : i.f x ∉ p.K := by
      rw [m.srcCore]
      rintro ⟨y,hy,he⟩
      exact h (i.embedding.injective he ▸ hy)
    have hq : j.f x ∉ q.K := by
      rw [m.dstCore]
      rintro ⟨y,hy,he⟩
      exact h (j.embedding.injective he ▸ hy)
    rw [r₁ _ hp,t₁ _ hq]
    have H := m.block x hx 0 0 ⟨by simp,Or.inr h,Or.inl rfl⟩ z
    rwa [zeroCovector dm _ (push i x 0),zeroCovector dn _ (push j x 0)] at H


open Filter Topology Exterior
namespace PatchMatch

lemma extendCut (i : Inclusion U M) (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    {C : Set U} (hc : IsCompact C) {χ : U → ℝ} (hs : ContMDiff U.model 𝓘(ℝ,ℝ) ∞ χ)
    (he : ∀ (g : G) x, χ (g • x) = χ x) (hz : ∀ x ∉ C, χ x = 0) :
    ∃ f : M → ℝ, ContMDiff M.model 𝓘(ℝ,ℝ) ∞ f ∧ (∀ (g : G) x, f (g • x) = f x) ∧
      (∀ x, f (i.f x) = χ x) ∧ ∀ x ∉ i.f '' C, f x = 0 := by
  let f := i.zeroExtend (V := fun _ => ℝ) χ
  have eq (x : U) : f (i.f x) = χ x := i.zeroExtend_apply (V := fun _ => ℝ) χ x
  have off (x : M) (hx : x ∉ range i.f) : f x = 0 :=
    i.zeroExtend_off (V := fun _ => ℝ) χ hx
  have h₀ (x : M) (hx : x ∉ i.f '' C) : f x = 0 := by
    by_cases h : x ∈ range i.f
    · obtain ⟨y,rfl⟩ := h
      exact (eq y).trans (hz y (fun hy => hx (mem_image_of_mem _ hy)))
    exact off x h
  refine ⟨f,?_,?_,eq,h₀⟩
  · intro x
    by_cases h : x ∈ range i.f
    · obtain ⟨y,rfl⟩ := h
      apply i.descendScalar
      rw [show f ∘ i.f = χ from funext eq]
      exact hs y
    · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(hc.image i.embedding.continuous).isClosed.isOpen_compl.mem_nhds
        (show x ∉ i.f '' C from fun hx => h (image_subset_range _ _ hx))] with y hy
      exact h₀ y hy
  · intro g x
    by_cases h : x ∈ range i.f
    · obtain ⟨y,rfl⟩ := h
      rw [← hi,eq,eq,he]
    · rw [off x h,off]
      rintro ⟨y,hy⟩
      exact h ⟨g⁻¹ • y,by rw [hi,hy,inv_smul_smul]⟩

lemma cutMultipliers (strong : strongAverageSpec) (path : pathInvariantSpec)
    (ci : compactInvariantSpec) (hm : Closed M) (p : Seam α β) (hp : Flat p ∧ SmoothBoundary (p.s 1))
    {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    (X : InvariantSpace ν α) (Y : InvariantSpace ν β)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    {K C : Set U} (core : p.K = i.f '' K) (sub : K ⊆ C)
    (hc : IsCompact C) (st : ∀ g : G, ∀ x ∈ C, g • x ∈ C)
    {χ : U → ℝ} (hs : ContMDiff U.model 𝓘(ℝ,ℝ) ∞ χ)
    (he : ∀ (g : G) x, χ (g • x) = χ x) (hz : ∀ x ∉ C, χ x = 0)
    (hone : K ⊆ interior {x | χ x = 1}) :
    ∃ (p' : Seam α β) (r : Multipliers X Y p'), Path p p' ∧ p'.K = i.f '' C ∧
      p'.s = p.s ∧ ∀ x, r.m (i.f x) = (1 - (χ x : ℂ)) • p.s 0 (i.f x) 0 := by
  classical
  obtain ⟨flat,bdy⟩ := hp
  let m := centerMap p
  have bij (x : M) (hx : x ∉ p.K) : Function.Bijective (m x) :=
    p.iso x 0 0 ⟨by simp,Or.inr hx,Or.inl rfl⟩
  let n := fun x => if h : x ∈ p.K then (0 : B.fiber x →ₗ[ℂ] A.fiber x)
    else (LinearEquiv.ofBijective _ (bij x h)).symm.toLinearMap
  have inv (x : M) (hx : x ∉ p.K) :
      Function.LeftInverse (n x) (m x) ∧ Function.LeftInverse (m x) (n x) := by
    simp only [n,dite_eq_right hx]
    let e := LinearEquiv.ofBijective _ (bij x hx)
    exact ⟨e.symm_apply_apply,e.apply_symm_apply⟩
  obtain ⟨f,sf,ef,eq,h₀⟩ := extendCut i hi hc hs he hz
  have inc : p.K ⊆ i.f '' C := by rw [core]; exact image_mono sub
  obtain ⟨p',pp',hk,es⟩ := p.enlarge (hc.image i.embedding.continuous) (by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨g • x,st g x hx,hi g x⟩) inc
  have one : p.K ⊆ interior {x | f x = 1} := by
    rw [core]
    apply (image_mono hone).trans
    apply interior_maximal _ (i.embedding.isOpenMap _ isOpen_interior)
    rintro _ ⟨x,hx,rfl⟩
    exact (eq x).trans (show x ∈ {y | χ y = 1} from interior_subset hx)
  have mf := smoothScaled (a := α) (b := β) sf ef one m
    p.centerEquivariant (smoothCenter p flat bdy)
  have sn : SmoothMap β α (scaled f n) := by
    apply smoothScaled sf ef one
    · intro g x hx z
      have hy : g⁻¹ • x ∉ p.K := fun h => hx (by simpa using p.stable g _ h)
      apply (inv x hx).1.injective
      rw [(inv x hx).2]
      exact ((p.centerEquivariant g x hx (n _ z)).trans
        (congrArg (β.act g x) ((inv _ hy).2 z))).symm
    · intro w u y hw hu hy z
      apply smoothInverseAt α β u w y hu hw m n
        (smoothCenter p flat bdy u w y hu hw hy) (inv y hy).1 _ z
      filter_upwards [p.compact.isClosed.isOpen_compl.mem_nhds hy] with x hx
      exact (inv x hx).2
  have hom := p.homogeneous hm bdy
  have hom' : Psi.HomogeneousSymbol 0 (extendSym (p'.s 1)) := by rw [es]; exact hom
  have em (x : M) (hx : x ∉ p'.K) : mf.arrow.f x = m x := by
    rw [hk] at hx
    simp [SmoothMap.arrow,scaled,h₀ x hx]
  obtain ⟨r,hr⟩ := multipliersOfArrows strong path ci hm hom' X Y mf.arrow sn.arrow (by
    intro x hx
    rw [em x hx]
    have ho : x ∉ i.f '' C := by rwa [← hk]
    simpa only [SmoothMap.arrow,scaled,h₀ x ho,Complex.ofReal_zero,sub_zero,one_smul]
      using inv x (mt (@inc x) ho)) (by
    intro x hx ξ hn
    have ho := mt (@inc x) (show x ∉ i.f '' C by rwa [← hk])
    rw [es,em x hx,flat x ho 1 ξ ⟨by simp,Or.inl rfl,Or.inr hn⟩]
    rfl)
  refine ⟨p',r,pp',hk,es,?_⟩
  intro x
  rw [hr]
  change (1 - (f (i.f x) : ℂ)) • m (i.f x) = _
  rw [eq]
  by_cases h : i.f x ∈ p.K
  · have hf : f (i.f x) = 1 := show i.f x ∈ {y | f y = 1} from interior_subset (one h)
    simp [← eq x,hf]
  · rfl

theorem flatComparison
    (cut : cutoffSpec) (unit : unitarizeSpec) (strong : strongAverageSpec)
    (path : pathInvariantSpec) (ci : compactInvariantSpec) (hm : Closed M) (hn : Closed N)
    {p : Seam α β} {q : Seam γ δ} (m : PatchMatch i j p q)
    (hp : Flat p ∧ SmoothBoundary (p.s 1)) (hq : Flat q ∧ SmoothBoundary (q.s 1))
    (sa : Move.RegularOn i j A C m.W m.src.toMap.f)
    (ra : Move.RegularOn j i C A m.W m.src.invMap.f)
    (sb : Move.RegularOn i j B E m.W m.dst.toMap.f)
    (rb : Move.RegularOn j i E B m.W m.dst.invMap.f) :
    ∀ k, ClosedValue p k ↔ ClosedValue q k := by
  let : CompactSpace M := hm.1
  let : LocallyCompactSpace U := i.embedding.locallyCompactSpace
  let : BoundarylessManifold U.model U := openBoundary i hm (fun h => i.smoothInverse h)
  obtain ⟨d,ν,spaces⟩ := commonDensity (G := G) unit hm I
  obtain ⟨X⟩ := spaces A α
  obtain ⟨Y⟩ := spaces B β
  obtain ⟨d',ν',spaces'⟩ := commonDensity (G := G) unit hn I
  obtain ⟨Z⟩ := spaces' C γ
  obtain ⟨V⟩ := spaces' E δ
  obtain ⟨χ,L,hχ,_,hi,h1,hL,hl,st,h0⟩ :=
    cut I U.model m.K m.W m.compact m.opened m.sub m.invariant
  have sub : m.K ⊆ L := by
    intro x hx
    by_contra h
    exact zero_ne_one ((h0 x h).symm.trans (show x ∈ {y | χ y = 1} from interior_subset (h1 hx)))
  obtain ⟨p',r,pp',kp,sp,er⟩ := cutMultipliers strong path ci hm p hp X Y m.hi
    m.srcCore sub hL st hχ hi h0 h1
  obtain ⟨q',t,qq',kq,sq,et⟩ := cutMultipliers strong path ci hn q hq Z V m.hj
    m.dstCore sub hL st hχ hi h0 h1
  let m' : PatchMatch i j p' q' :=
    ⟨m.hi,m.hj,L,hL,st,m.W,m.opened,m.invariant,hl,kp,kq,m.src,m.dst,by
      intro x hx a ξ h z
      rw [sp,sq]
      exact m.block x hx a ξ (h.mono sub) z⟩
  have cmp : ∀ k, ClosedValue p' k ↔ ClosedValue q' k := by
    apply m'.smoothComparison cut unit strong path ci hm hn
      (by rw [sp]; exact p.homogeneous hm hp.2) (by rw [sq]; exact q.homogeneous hn hq.2)
      r t sa ra sb rb
    intro x hx z
    change t.m (j.f x) (m.src.toMap.f x z) = m.dst.toMap.f x (r.m (i.f x) z)
    rw [et,er,LinearMap.smul_apply,LinearMap.smul_apply,map_smul]
    by_cases h : x ∈ m.K
    · simp [show χ x = 1 from show x ∈ {y | χ y = 1} from interior_subset (h1 h)]
    · have e := m.block x hx 0 0 ⟨by simp,Or.inr h,Or.inl rfl⟩ z
      have hp₀ : i.f x ∉ p.K := by
        rw [m.srcCore]
        rintro ⟨y,hy,he⟩
        exact h (i.embedding.injective he ▸ hy)
      have hq₀ : j.f x ∉ q.K := by
        rw [m.dstCore]
        rintro ⟨y,hy,he⟩
        exact h (j.embedding.injective he ▸ hy)
      rw [p.center _ hp₀,q.center _ hq₀] at e
      rw [e]
  exact fun k => (closedValuePath pp' k).trans ((cmp k).trans (closedValuePath qq' k).symm)


lemma flattenAlong (p : Seam α β)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    {K C : Set U} (core : p.K = i.f '' K) (sub : K ⊆ C)
    (hc : IsCompact C) (st : ∀ g : G, ∀ x ∈ C, g • x ∈ C)
    {χ : U → ℝ} (hs : ContMDiff U.model 𝓘(ℝ,ℝ) ∞ χ)
    (hb : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (he : ∀ (g : G) x, χ (g • x) = χ x) (hz : ∀ x ∉ C, χ x = 0)
    (hone : ∀ x ∈ K, χ x = 1) :
    ∃ p' : Seam α β, Path p p' ∧ Flat p' ∧ p'.K = i.f '' C ∧
      ∀ r x, p'.s r (i.f x) = p.s (χ x * r) (i.f x) := by
  obtain ⟨f,sf,ef,eq,h₀⟩ := extendCut i hi hc hs he hz
  have inc : p.K ⊆ i.f '' C := by rw [core]; exact image_mono sub
  have bnd (x : M) : f x ∈ Icc (0:ℝ) 1 := by
    by_cases h : x ∈ i.f '' C
    · obtain ⟨y,_,rfl⟩ := h
      rw [eq]
      exact hb y
    simp [h₀ x h]
  have fixf (x : M) (hx : x ∈ p.K) : f x = 1 := by
    rw [core] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact (eq y).trans (hone y hy)
  let t' := fun t : ℝ => max 0 (min t 1)
  have bt (t) : t' t ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  let c := fun t x => 1 - t' t + t' t * f x
  have cc : Continuous (fun z : ℝ × M => c z.1 z.2) := by
    have hf := sf.continuous
    unfold c t'
    fun_prop
  have bd (t x) : c t x ∈ Icc (0:ℝ) 1 :=
    ⟨add_nonneg (sub_nonneg.mpr (bt t).2) (mul_nonneg (bt t).1 (bnd x).1),
      (add_le_add le_rfl (mul_le_of_le_one_right (bt t).1 (bnd x).2)).trans_eq (sub_add_cancel _ _)⟩
  have fixed (t x) (hx : x ∈ p.K) : c t x = 1 := by simp [c,fixf x hx]
  let w := fun t => p.rescale (c t) (cc.comp (continuous_const.prodMk continuous_id))
    (bd t) (fixed t) (fun g x => by simp only [c,ef])
  have hw : Path p (w 1) := by
    refine ⟨p.K,p.compact,p.stable,Subset.rfl,Subset.rfl,w,
      p.rescaleContinuous Subset.rfl c cc (fun t _ => bd t) (fun t _ => fixed t),
      fun _ _ => Subset.rfl,?_⟩
    intro x r ξ _
    exact ⟨by change p.s (c 0 x * r) x ξ = _; simp [c,t'],rfl⟩
  obtain ⟨p',pw,hk,es⟩ := (w 1).enlarge (hc.image i.embedding.continuous) (by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨g • x,st g x hx,hi g x⟩) inc
  have ec (x : M) : c 1 x = f x := by simp [c,t']
  refine ⟨p',hw.trans pw,?_,hk,?_⟩
  · intro x hx r ξ _
    rw [hk] at hx
    rw [es]
    change p.s (c 1 x * r) x ξ = p.s (c 1 x * 0) x 0
    rw [ec,h₀ x hx,zero_mul,zero_mul,p.center _ (mt (@inc x) hx)]
  · intro r x
    rw [es]
    change p.s (c 1 (i.f x) * r) (i.f x) = _
    rw [ec,eq]

theorem flatten (cut : cutoffSpec) (hm : Closed M)
    {p : Seam α β} {q : Seam γ δ} (m : PatchMatch i j p q) :
    ∃ (p' : Seam α β) (q' : Seam γ δ), Path p p' ∧ Path q q' ∧ Flat p' ∧ Flat q' ∧
      Nonempty (PatchMatch i j p' q') := by
  let : CompactSpace M := hm.1
  let : LocallyCompactSpace U := i.embedding.locallyCompactSpace
  let : BoundarylessManifold U.model U := openBoundary i hm (fun h => i.smoothInverse h)
  obtain ⟨χ,L,hχ,hb,hi,h1,hL,hl,st,h0⟩ :=
    cut I U.model m.K m.W m.compact m.opened m.sub m.invariant
  have one (x) (hx : x ∈ m.K) : χ x = 1 :=
    show x ∈ {y | χ y = 1} from interior_subset (h1 hx)
  have sub : m.K ⊆ L := by
    intro x hx
    by_contra h
    exact zero_ne_one ((h0 x h).symm.trans (one x hx))
  obtain ⟨p',pp',fp,kp,sp⟩ := flattenAlong p m.hi m.srcCore sub hL st hχ hb hi h0 one
  obtain ⟨q',qq',fq,kq,sq⟩ := flattenAlong q m.hj m.dstCore sub hL st hχ hb hi h0 one
  refine ⟨p',q',pp',qq',fp,fq,⟨m.hi,m.hj,L,hL,st,m.W,m.opened,m.invariant,hl,kp,kq,
    m.src,m.dst,?_⟩⟩
  intro x hx r ξ h z
  rw [sp,sq]
  exact m.block x hx _ ξ (Seam.rescaleEdge (h.mono sub) (hb x) (one x)) z


/-- Geometric approximation problem after the common radial cutoff.
The new patch and compact cores may change during smoothing. -/
def SmoothReplacement {p : Seam α β} {q : Seam γ δ} (m : PatchMatch i j p q) : Prop :=
  ∃ (p' : Seam α β) (q' : Seam γ δ) (r : PatchMatch i j p' q'),
    r.W ⊆ m.W ∧ Path p p' ∧ Path q q' ∧
    (Flat p' ∧ SmoothBoundary (p'.s 1)) ∧ (Flat q' ∧ SmoothBoundary (q'.s 1)) ∧
    Move.RegularOn i j A C r.W r.src.toMap.f ∧ Move.RegularOn j i C A r.W r.src.invMap.f ∧
    Move.RegularOn i j B E r.W r.dst.toMap.f ∧ Move.RegularOn j i E B r.W r.dst.invMap.f

lemma ofFlatSmoothing
    (cut : cutoffSpec) (unit : unitarizeSpec) (strong : strongAverageSpec)
    (path : pathInvariantSpec) (ci : compactInvariantSpec) (hm : Closed M) (hn : Closed N)
    {p : Seam α β} {q : Seam γ δ} (m : PatchMatch i j p q)
    (smooth : ∀ (p₀ : Seam α β) (q₀ : Seam γ δ) (r : PatchMatch i j p₀ q₀),
      Flat p₀ → Flat q₀ → r.SmoothReplacement) :
    ∀ k, ClosedValue p k ↔ ClosedValue q k := by
  obtain ⟨p₀,q₀,hp,hq,fp,fq,⟨r⟩⟩ := m.flatten cut hm
  obtain ⟨p',q',r',_,sp,sq,bp,bq,sa,ra,sb,rb⟩ := smooth p₀ q₀ r fp fq
  have cmp := r'.flatComparison cut unit strong path ci hm hn bp bq sa ra sb rb
  exact fun k => (closedValuePath (hp.trans sp) k).trans
    ((cmp k).trans (closedValuePath (hq.trans sq) k).symm)

end PatchMatch
end IndexGeometry.GEO12.Equivariant.Relative

noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative
open Psi.Summand Set MeasureTheory Filter Topology Neighborhood D01_02 Localized Excision
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {I : ModelWithCorners ℝ L H} {U : Manifold} [MulAction G U]
    [ContMDiffSMul I U.model ∞ G U]
namespace PatchApprox
variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [LocallyCompactSpace U] [BoundarylessManifold U.model U]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

lemma equivApprox (R : Representation ℂ G F)
    (hs : ∀ v, ContMDiff I 𝓘(ℝ,F) ∞ (fun g => R g v))
    {K : Set U} (hk : IsCompact K) (st : ∀ g : G, ∀ x ∈ K, g • x ∈ K)
    (f : U → F) (cf : ContinuousOn f K)
    (ef : ∀ g : G, ∀ x ∈ K, R g (f (g⁻¹ • x)) = f x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a : U → F, ContMDiff U.model 𝓘(ℝ,F) ∞ a ∧
      (∀ g : G, ∀ x, R g (a (g⁻¹ • x)) = a x) ∧ ∀ x ∈ K, ‖a x - f x‖ ≤ ε := by
  have cr : ContMDiff I 𝓘(ℝ,F →L[ℂ] F) ∞ (fun g => (R g).toContinuousLinearMap) :=
    fun g => smoothFamily (a := fun t => R t) (fun v => hs v g)
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn cr.continuous.continuousOn
  let C := |B| + 1
  have hc : 0 < C := by unfold C; positivity
  let t (x : U) := {v : F | x ∈ K → v ∈ Metric.ball (f x) (ε / C)}
  have conv (x) : Convex ℝ (t x) := by
    intro y hy z hz r s hr ht hsum hx
    exact convex_ball _ _ (hy hx) (hz hx) hr ht hsum
  have loc (x) : ∃ v, ∀ᶠ y in 𝓝 x, v ∈ t y := by
    refine ⟨f x,?_⟩
    by_cases hx : x ∈ K
    · have h := (cf x hx).eventually (Metric.ball_mem_nhds (f x) (div_pos he hc))
      filter_upwards [eventually_nhdsWithin_iff.mp h] with y hy
      intro hky
      rw [Metric.mem_ball,dist_comm]
      exact hy hky
    · filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact fun h => (hy h).elim
  obtain ⟨b,hb⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const U.model
    (n := ⊤) conv loc
  let H : G → U → F := fun g x => R g (b (g⁻¹ • x))
  have sm : ContMDiff (I.prod U.model) 𝓘(ℝ,F) ∞ (fun z : G × U => H z.1 z.2) := by
    have h : ContMDiff (I.prod U.model) U.model ∞ (fun z : G × U => z.1⁻¹ • z.2) := (contMDiff_smul (G := G) (I := I) (I' := U.model)).comp
      (((contMDiff_inv I ∞).comp contMDiff_fst).prodMk contMDiff_snd)
    intro z
    exact applyFamily (fun t : G × U => R t.1) (fun w => ((hs w).comp contMDiff_fst) z)
      ((b.contMDiff.comp h) z)
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let P : TopologicalSpace.PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ := Measure.haarMeasure P
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := P)⟩
  have hi (x : U) : Integrable (fun g => H g x) μ :=
    (sm.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨fun x => ∫ g, H g x ∂μ,?_,?_,?_⟩
  · have h := Orbit.integralSmooth (I := I) (U := U) μ (fun g z => H g z.1) isOpen_univ
      (fun g z _ => (sm.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))) (g,z))
    exact (contMDiffOn_univ.mp h).comp (contMDiff_id.prodMk (contMDiff_const (c := 0)))
  · intro g x
    refine Eq.trans ((R g).toContinuousLinearMap.integral_comp_comm (hi _)).symm ?_
    refine Eq.trans ?_ (integral_mul_left_eq_self (μ := μ) (fun k => H k x) g)
    apply integral_congr_ae
    filter_upwards with k
    change R g (R k (b (k⁻¹ • g⁻¹ • x))) = R (g*k) (b ((g*k)⁻¹ • x))
    rw [map_mul,mul_inv_rev,mul_smul]
    rfl
  · intro x hx
    have h (g : G) : ‖H g x - f x‖ ≤ ε := by
      rw [show H g x - f x = R g (b (g⁻¹ • x) - f (g⁻¹ • x)) by rw [map_sub,ef g x hx]]
      refine ((R g).toContinuousLinearMap.le_opNorm _).trans ?_
      have h₁ := Metric.mem_ball.mp (hb _ (st g⁻¹ x hx))
      rw [dist_eq_norm] at h₁
      have h₂ : ‖(R g).toContinuousLinearMap‖ ≤ C :=
        (hB g (mem_univ _)).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
      exact (mul_le_mul h₂ h₁.le (norm_nonneg _) hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')
    have hi' := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun g => H g x - f x) (Eventually.of_forall h)
    simpa [integral_sub (hi x) (integrable_const (f x))] using hi'

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    (R : Representation ℂ G F) (S : Representation ℂ G Z)

def conjugate : Representation ℂ G (F →L[ℂ] Z) where
  toFun g := {
    toFun T := (S g).toContinuousLinearMap.comp (T.comp (R g⁻¹).toContinuousLinearMap)
    map_add' T P := ContinuousLinearMap.ext fun v => map_add (S g) _ _
    map_smul' c T := ContinuousLinearMap.ext fun v => map_smul (S g) c _ }
  map_one' := by
    apply LinearMap.ext; intro T; apply ContinuousLinearMap.ext; intro z
    change S 1 (T (R (1:G)⁻¹ z)) = T z
    rw [inv_one,map_one,map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext; intro T; apply ContinuousLinearMap.ext; intro z
    change S (g*h) (T (R (g*h)⁻¹ z)) = S g (S h (T (R h⁻¹ (R g⁻¹ z))))
    rw [mul_inv_rev,map_mul,map_mul]
    rfl

lemma conjugate_smooth (hr : ∀ v, ContMDiff I 𝓘(ℝ,F) ∞ (fun g => R g v))
    (hs : ∀ v, ContMDiff I 𝓘(ℝ,Z) ∞ (fun g => S g v)) (T : F →L[ℂ] Z) :
    ContMDiff I 𝓘(ℝ,F →L[ℂ] Z) ∞ (fun g => conjugate R S g T) := by
  intro g
  apply smoothFamily (a := fun g => (conjugate R S g T).toLinearMap)
  intro v
  exact applyFamily (fun k => S k) (fun w => hs w g)
    (((T.restrictScalars ℝ).contMDiff.comp ((hr v).comp (contMDiff_inv I ∞))) g)

end PatchApprox

open D01_02 Localized Excision
variable {M N : Manifold} [MulAction G M] [MulAction G N]
  [ContMDiffSMul I M.model ∞ G M] [ContMDiffSMul I N.model ∞ G N]
  {A B : Psi.Summand M} {C E : Psi.Summand N}
  {α : SummandAction (G := G) I A} {β : SummandAction (G := G) I B}
  {γ : SummandAction (G := G) I C} {δ : SummandAction (G := G) I E}
  {i : Inclusion U M} {j : Inclusion U N} {W : Set U}
namespace PatchApprox
open Exterior
variable (u : Neighborhood.Frame α univ) (v : Neighborhood.Frame γ univ)
    (f : PatchMap i j W α γ)

def encode (x : U) : u.Space →L[ℂ] v.Space :=
  ((v.i (j.f x)).comp ((f.f x).comp (u.r (i.f x)))).toContinuousLinearMap

lemma encode_apply (x : U) (z : u.Space) :
    encode u v f x z = v.i (j.f x) (f.f x (u.r (i.f x) z)) := rfl

lemma encode_cont (ho : IsOpen W) : ContinuousOn (encode u v f) W := by
  intro x hx
  let y := i.f x
  let z := j.f x
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_clm_apply.mpr
  intro w
  let P (t : U) := ((incl C z (j.f t)).comp
    ((f.f t).comp (Exterior.proj A y (i.f t)))).toContinuousLinearMap
  have cp : ContinuousAt P x := by
    apply continuousAt_clm_apply.mpr
    intro r
    exact (f.continuous y z r).continuousAt ((ho.inter
      (((A.B.opened y).preimage i.embedding.continuous).inter
        ((C.B.opened z).preimage j.embedding.continuous))).mem_nhds
          ⟨hx,A.B.covers y,C.B.covers z⟩)
  let Q (t : U) := ((v.i (j.f t)).comp (Exterior.proj C z (j.f t))).toContinuousLinearMap
  have cq : ContinuousAt Q x :=
    continuousAt_clm_apply.mpr fun r =>
      ((v.incl z r z (mem_univ _) (C.B.covers z)).comp x (j.smooth x)).continuousAt
  have cr := ((u.proj y w y (mem_univ _) (A.B.covers y)).comp x (i.smooth x)).continuousAt
  apply (cq.clm_apply (cp.clm_apply cr)).congr_of_eventuallyEq
  filter_upwards with t
  change encode u v f t w = v.i _ (Exterior.proj C z _
    (incl C z _ (f.f t (Exterior.proj A y _ (incl A y _ (u.r _ w))))))
  rw [retract,retract,encode_apply]

lemma encode_equiv (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x)
    (g : G) (x : U) (hx : x ∈ W) :
    conjugate u.R v.R g (encode u v f (g⁻¹ • x)) = encode u v f x := by
  apply ContinuousLinearMap.ext
  intro w
  let s := fun y => u.r y (u.R g⁻¹ w)
  let t := fun y => v.r y (encode u v f (g⁻¹ • x) (u.R g⁻¹ w))
  have he : t (j.f (g⁻¹ • x)) = f.f _ (s (i.f (g⁻¹ • x))) :=
    v.left _ (mem_univ _) _
  have h := congrArg (v.i (j.f x)) (f.atPoint hj g x hx s t he)
  rw [v.embed g _ (mem_univ _)] at h
  have e₁ : α.act g (i.f x) (s _) = u.r (i.f x) w := by
    unfold s
    rw [← u.retract g _ (mem_univ _)]
    change u.r _ (u.R g (u.R g⁻¹ w)) = _
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  have e₂ : v.i (g⁻¹ • j.f x) (t _) = encode u v f (g⁻¹ • x) (u.R g⁻¹ w) := by
    rw [← hj,he]
    rfl
  rw [e₁,e₂] at h
  exact h.symm

variable (P : U → u.Space →L[ℂ] v.Space)

def decode (x : U) : A.fiber (i.f x) →ₗ[ℂ] C.fiber (j.f x) :=
  (v.r (j.f x)).comp ((P x).toLinearMap.comp (u.i (i.f x)))

lemma decode_smooth (i : Inclusion U M) (j : Inclusion U N)
    (hP : ContMDiff U.model 𝓘(ℝ,u.Space →L[ℂ] v.Space) ∞ P)
    (y : M) (z : N) (w : Fin A.B.rank → ℂ) (x : U)
    (hy : i.f x ∈ A.B.patch y) (hz : j.f x ∈ C.B.patch z) :
    ContMDiffAt U.model 𝓘(ℝ,Fin C.B.rank → ℂ) ∞
      (fun t => C.B.coord z (j.f t)
        (decode (i := i) (j := j) u v P t (Exterior.proj A y (i.f t) w)).val) x := by
  have h := (u.incl y w _ (mem_univ _) hy).comp x (i.smooth x)
  have hp := ((ContinuousLinearMap.restrictScalarsL ℂ u.Space v.Space ℝ ℝ).contMDiff.comp hP)
  exact applyFamily (fun t => (incl C z (j.f t)).comp (v.r (j.f t)))
    (fun r => (v.proj z r _ (mem_univ _) hz).comp x (j.smooth x)) ((hp x).clm_apply h)

def decodedMap (i : Inclusion U M) (j : Inclusion U N)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x)
    (st : ∀ g : G, ∀ x ∈ W, g • x ∈ W)
    (hP : ContMDiff U.model 𝓘(ℝ,u.Space →L[ℂ] v.Space) ∞ P)
    (eP : ∀ g : G, ∀ x, conjugate u.R v.R g (P (g⁻¹ • x)) = P x) :
    PatchMap i j W α γ where
  f := decode u v P
  continuous y z w x hx :=
    (decode_smooth u v P i j hP y z w x hx.2.1 hx.2.2).continuousAt.continuousWithinAt
  equiv := by
    intro g x hx s t he
    change v.r _ (P x (u.i (i.f x) (α.act g (i.f x) (s _)))) = _
    rw [u.embed g _ (mem_univ _),← eP g x]
    let l := fun y => u.i y (s y)
    change v.r (j.f x) (v.R g (P (g⁻¹ • x) (u.R g⁻¹ (u.R g (l (g⁻¹ • i.f x)))))) = _
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,v.retract g _ (mem_univ _)]
    apply congrArg (γ.act g (j.f x))
    rw [← hj,← hi,he _ (st _ _ hx)]
    rfl

lemma decode_encode (x : U) (z : A.fiber (i.f x)) :
    decode (i := i) (j := j) u v (encode u v f) x z = f.f x z := by
  change v.r _ (encode u v f x (u.i _ z)) = _
  rw [encode_apply,u.left _ (mem_univ _),v.left _ (mem_univ _)]

variable (e : PatchEquiv i j W α γ)

lemma segmentBijective (x : U) (hx : x ∈ W)
    (h : ‖encode v u e.invMap x‖ * ‖P x - encode u v e.toMap x‖ < 1)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Function.Bijective ((1 - (t : ℂ)) • e.toMap.f x +
      (t : ℂ) • decode (i := i) (j := j) u v P x) := by
  let T := (1 - (t : ℂ)) • e.toMap.f x + (t : ℂ) • decode (i := i) (j := j) u v P x
  let B := encode v u e.invMap x
  let D := P x - encode u v e.toMap x
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro z hz
    let w := u.i (i.f x) z
    have eq : (t : ℂ) • B (D w) = -w := by
      have e₁ : B (encode u v e.toMap x w) = w := by
        unfold B w
        rw [encode_apply,encode_apply,u.left _ (mem_univ _),v.left _ (mem_univ _),e.left x hx]
      have e₂ : B (P x w) = u.i (i.f x) (e.invMap.f x (decode (i := i) (j := j) u v P x z)) := rfl
      have eq' := congrArg (fun y => u.i (i.f x) (e.invMap.f x y)) hz
      simp only [T,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,map_zero] at eq'
      rw [show D w = P x w - encode u v e.toMap x w from rfl,map_sub,e₁,e₂,smul_sub]
      rw [e.left x hx,sub_smul,one_smul] at eq'
      change w - (t:ℂ) • w + _ = 0 at eq'
      apply eq_neg_of_add_eq_zero_right
      convert eq' using 1 <;> abel
    have est : ‖w‖ ≤ (‖B‖ * ‖D‖) * ‖w‖ := by
      calc
        ‖w‖ = ‖(t : ℂ) • B (D w)‖ := by rw [eq,norm_neg]
        _ ≤ ‖B (D w)‖ := by
          rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2
        _ ≤ ‖B‖ * ‖D w‖ := B.le_opNorm _
        _ ≤ ‖B‖ * (‖D‖ * ‖w‖) := mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg _)
        _ = _ := (mul_assoc _ _ _).symm
    have hw : w = 0 := by
      by_contra hn
      exact (not_lt_of_ge est) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) h)
    exact (u.left _ (mem_univ _) z).symm.trans ((congrArg (u.r _) hw).trans (map_zero _))
  let E := LinearEquiv.ofBijective (e.toMap.f x) ⟨(e.left x hx).injective,(e.right x hx).surjective⟩
  letI : FiniteDimensional ℂ (A.fiber (i.f x)) := FiniteDimensional.of_injective (u.i _) (show Function.LeftInverse (u.r _) (u.i _) from u.left (i.f x) (mem_univ _)).injective
  letI : FiniteDimensional ℂ (C.fiber (j.f x)) := FiniteDimensional.of_injective (v.i _) (show Function.LeftInverse (v.r _) (v.i _) from v.left (j.f x) (mem_univ _)).injective
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank E.finrank_eq).mp inj⟩

def Regular (i : Inclusion U M) (j : Inclusion U N) (A : Psi.Summand M) (C : Psi.Summand N)
    (W : Set U) (p : ∀ x, A.fiber (i.f x) →ₗ[ℂ] C.fiber (j.f x)) : Prop :=
  ∀ y z w x, x ∈ W → i.f x ∈ A.B.patch y → j.f x ∈ C.B.patch z →
    ContMDiffAt U.model 𝓘(ℝ,Fin C.B.rank → ℂ) ∞
      (fun t => incl C z (j.f t) (p t (Exterior.proj A y (i.f t) w))) x

lemma Regular.regularOn {p : ∀ x, A.fiber (i.f x) →ₗ[ℂ] C.fiber (j.f x)}
    (h : Regular i j A C W p) : Move.RegularOn i j A C W p := by
  intro y z w l x hx
  exact (contMDiffAt_pi_module_iff.mp (h y z w x hx.1 hx.2.1 hx.2.2) l).contMDiffWithinAt

lemma Regular.inverse (α : SummandAction (G := G) I A) (γ : SummandAction (G := G) I C)
    {p : ∀ x, A.fiber (i.f x) →ₗ[ℂ] C.fiber (j.f x)}
    {q : ∀ x, C.fiber (j.f x) →ₗ[ℂ] A.fiber (i.f x)}
    (h : Regular i j A C W p) (ho : IsOpen W)
    (hl : ∀ x ∈ W, Function.LeftInverse (q x) (p x))
    (hr : ∀ x ∈ W, Function.LeftInverse (p x) (q x)) :
    Regular j i C A W q := by
  intro z y w x hx hz hy
  let J (t : U) := incl A y (i.f t)
  let L (t : U) := Exterior.proj A y (i.f t)
  let H (t : U) := incl C z (j.f t)
  let D (t : U) := Exterior.proj C z (j.f t)
  let B := ((J x).comp ((q x).comp (D x))).toContinuousLinearMap.restrictScalars ℝ
  let K (t : U) := (1 : V A.B.rank →L[ℝ] V A.B.rank) -
    ((J t).comp (L t)).toContinuousLinearMap.restrictScalars ℝ +
    B.comp (((H t).comp ((p t).comp (L t))).toContinuousLinearMap.restrictScalars ℝ)
  have sk : ContMDiffAt U.model 𝓘(ℝ,V A.B.rank →L[ℝ] V A.B.rank) ∞ K x := by
    apply smoothMatrix
    intro r
    exact ((contMDiffAt_const (c := r)).sub
      ((smoothProjection α y _ hy r).comp x (i.smooth x))).add
      (B.contMDiff.contMDiffAt.comp x (h y z r x hx hy hz))
  have kx : K x = 1 := by
    apply ContinuousLinearMap.ext
    intro r
    change r - J x (L x r) + J x (q x (D x (H x (p x (L x r))))) = r
    rw [show D x (H x (p x (L x r))) = p x (L x r) from retract C z _ _,hl x hx,sub_add_cancel]
  have ci : ContDiffAt ℝ ∞ Ring.inverse (K x) := by
    rw [kx]
    exact contDiffAt_ringInverse ℝ (1 : (V A.B.rank →L[ℝ] V A.B.rank)ˣ)
  have hv := B.contMDiff.contMDiffAt.comp x ((smoothProjection γ z _ hz w).comp x (j.smooth x))
  apply ((ci.comp_contMDiffAt sk).clm_apply hv).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx,sk.continuousAt.eventually
    (Units.isOpen.eventually_mem (show IsUnit (K x) by rw [kx]; exact isUnit_one))] with t ht hk
  have eq : K t (J t (q t (D t w))) = B (H t (D t w)) := by
    let r := q t (D t w)
    change J t r - J t (L t (J t r)) + B (H t (p t (L t (J t r)))) = _
    rw [show L t (J t r) = r from retract A y _ _,sub_self,zero_add]
    exact congrArg (fun s => B (H t s)) (hr t ht (D t w))
  change J t (q t (D t w)) = Ring.inverse (K t) (B (H t (D t w)))
  rw [← eq]
  exact congrArg (fun a : V A.B.rank →L[ℝ] V A.B.rank => a (J t (q t (D t w))))
    (Ring.inverse_mul_cancel _ hk).symm

lemma makeEquiv (ho : IsOpen W) (hf : Regular i j A C W f.f)
    (bij : ∀ x ∈ W, Function.Bijective (f.f x)) :
    ∃ r : PatchEquiv i j W α γ, r.toMap = f ∧ Move.RegularOn j i C A W r.invMap.f := by
  classical
  let q := fun x => if h : x ∈ W then (LinearEquiv.ofBijective _ (bij x h)).symm.toLinearMap
    else (0 : C.fiber (j.f x) →ₗ[ℂ] A.fiber (i.f x))
  have hl (x : U) (hx : x ∈ W) : Function.LeftInverse (q x) (f.f x) := by
    simp only [q,dite_eq_left hx]
    exact (LinearEquiv.ofBijective _ (bij x hx)).symm_apply_apply
  have hr (x : U) (hx : x ∈ W) : Function.LeftInverse (f.f x) (q x) := by
    simp only [q,dite_eq_left hx]
    exact (LinearEquiv.ofBijective _ (bij x hx)).apply_symm_apply
  have hq := hf.inverse α γ ho hl hr
  let b : PatchMap j i W γ α := {
    f := q
    continuous := fun z y w x hx => (hq z y w x hx.1 hx.2.1 hx.2.2).continuousAt.continuousWithinAt
    equiv := by
      intro g x hx t s h
      apply (bij x hx).1
      rw [hr x hx]
      exact (f.equiv g x hx s t (fun y hy => by rw [h y hy,hr y hy])).symm }
  exact ⟨⟨f,b,hl,hr⟩,rfl,hq.regularOn⟩

variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [LocallyCompactSpace U] [BoundarylessManifold U.model U]

structure Approximation (e : PatchEquiv i j W α γ) (O : Set U) where
  iso : PatchEquiv i j O α γ
  forward : Move.RegularOn i j A C O iso.toMap.f
  backward : Move.RegularOn j i C A O iso.invMap.f
  segment : ∀ x ∈ O, ∀ t ∈ Icc (0:ℝ) 1,
    Function.Bijective ((1 - (t : ℂ)) • e.toMap.f x + (t : ℂ) • iso.toMap.f x)

include u v in
lemma smoothEquiv (e : PatchEquiv i j W α γ)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x)
    (ho : IsOpen W) {K O : Set U} (hk : IsCompact K) (sub : K ⊆ W)
    (st : ∀ g : G, ∀ x ∈ K, g • x ∈ K)
    (op : IsOpen O) (inc : O ⊆ K) (so : ∀ g : G, ∀ x ∈ O, g • x ∈ O) :
    Nonempty (Approximation e O) := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn ((encode_cont v u e.invMap ho).mono sub)
  let C₀ := |B| + 1
  have pos : 0 < C₀ := by unfold C₀; positivity
  obtain ⟨P,sm,eq,err⟩ := equivApprox (conjugate u.R v.R)
    (conjugate_smooth u.R v.R u.smooth v.smooth) hk st (encode u v e.toMap)
    ((encode_cont u v e.toMap ho).mono sub)
    (fun g x hx => encode_equiv u v e.toMap hi hj g x (sub hx)) (inv_pos.mpr pos)
  let a := decodedMap u v P i j hi hj so sm eq
  have seg (x : U) (hx : x ∈ O) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Function.Bijective ((1 - (t : ℂ)) • e.toMap.f x + (t : ℂ) • a.f x) := by
    apply segmentBijective u v P e x (sub (inc hx)) _ t ht
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (err x (inc hx)) (norm_nonneg _)) ?_
    rw [← div_eq_mul_inv,div_lt_one pos]
    exact lt_of_le_of_lt ((hB x (inc hx)).trans (le_abs_self B)) (lt_add_one _)
  have bij (x : U) (hx : x ∈ O) : Function.Bijective (a.f x) := by
    simpa only [Complex.ofReal_one,sub_self,zero_smul,one_smul,zero_add] using seg x hx 1 (by simp)
  have h : Regular i j A C O a.f := fun y z w x _ => decode_smooth u v P i j sm y z w x
  obtain ⟨r,hr,rb⟩ := makeEquiv a op h bij
  exact ⟨r,by rw [hr]; exact h.regularOn,rb,by rw [hr]; exact seg⟩

end PatchApprox

namespace PatchApprox
open Exterior
variable {D T : Psi.Summand U} {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}

structure Gauge (a : SummandAction (G := G) I D) where
  f : ∀ x, D.fiber x →ₗ[ℂ] D.fiber x
  cont : ∀ y x, x ∈ D.B.patch y → ContinuousAt (matrix y y f) x
  equiv : ∀ (g : G) x z, f x (a.act g x z) = a.act g x (f _ z)
  bij : ∀ x, ∀ t ∈ Icc (0:ℝ) 1, Function.Bijective
    ((1 - (t:ℂ)) • (LinearMap.id : D.fiber x →ₗ[ℂ] D.fiber x) + (t:ℂ) • f x)

namespace Gauge
def unit (a : SummandAction (G := G) I D) : Gauge a where
  f _ := LinearMap.id
  cont y x hx := continuousAt_clm_apply.mpr fun w => (smoothProjection a y x hx w).continuousAt
  equiv _ _ _ := rfl
  bij x t _ := by rw [← add_smul,sub_add_cancel,one_smul]; exact Function.bijective_id

variable (u : Gauge a) (v : Gauge b) (p : Seam a b)

lemma full (x : U) : Function.Bijective (u.f x) := by
  simpa using u.bij x 1 (by simp)

def modify : Seam a b where
  K := p.K
  compact := p.compact
  stable := p.stable
  s r x ξ := (v.f x).comp ((p.s r x ξ).comp (u.f x))
  continuous := by
    intro y w z hz
    have cx : ContinuousAt (fun t : Stabilize.Params U => t.2.1) z := continuous_snd.fst.continuousAt
    have h₁ := ((u.cont y _ hz.2.1.1.2).comp (f := fun t : Stabilize.Params U => t.2.1) cx).clm_apply (continuousAt_const (y := w))
    have h₂ : ContinuousWithinAt (Stabilize.symMatrix (fun _ => p.s) y y)
        (Stabilize.domain D T p.K y) z :=
      continuousWithinAt_clm_apply.mpr fun r => p.continuous y r z hz
    have h₃ := (v.cont y _ hz.2.1.2).comp (f := fun t : Stabilize.Params U => t.2.1) cx
    have eq (x : U) (r : ℝ) (ξ : Cotangent U x) (s : D.fiber x) :
        incl T y x (v.f x (p.s r x ξ (u.f x s))) =
        incl T y x (v.f x (Exterior.proj T y x (incl T y x (p.s r x ξ
          (Exterior.proj D y x (incl D y x (u.f x s))))))) := by
      rw [retract,retract]
    exact (h₃.continuousWithinAt.clm_apply (h₂.clm_apply h₁.continuousWithinAt)).congr
      (fun t _ => eq t.2.1 t.2.2.1 (cov y t.2.1 t.2.2.2) (Exterior.proj D y t.2.1 w))
      (eq z.2.1 z.2.2.1 (cov y z.2.1 z.2.2.2) (Exterior.proj D y z.2.1 w))
  iso x r ξ h := (v.full x).comp ((p.iso x r ξ h).comp (u.full x))
  rays x r ξ h c hc := by rw [p.rays _ _ _ h c hc]
  center x h ξ := by rw [p.center x h ξ]
  invariant := by
    intro g x r ξ h
    apply LinearMap.ext
    intro w
    have he : u.f _ (inverseAct a g x w) = inverseAct a g x (u.f x w) := by
      apply (show Function.LeftInverse (inverseAct a g x) (a.act g x) from inverseAct_act a g x).injective
      rw [← u.equiv,Control.act_inverseAct,Control.act_inverseAct]
    change b.act g x (v.f (g⁻¹ • x) (p.s r (g⁻¹ • x) (push (backMap I g) x ξ)
      (u.f _ (inverseAct a g x w)))) = _
    rw [← v.equiv,he]
    exact congrArg (v.f x) (LinearMap.congr_fun (p.invariant g x r ξ h) (u.f x w))

lemma flat (h : Flat p) : Flat (modify u v p) := by
  intro x hx r ξ he
  change (v.f x).comp ((p.s r x ξ).comp (u.f x)) = _
  rw [h x hx r ξ he]
  rfl

lemma path : Path p (modify u v p) := by
  let q := modify u (unit b) p
  apply Path.trans (q := q)
  · apply Path.ofSegment (p := p) (q := q) p.compact p.stable Subset.rfl Subset.rfl
    intro t ht x r ξ he
    have eq : segment p q t r x ξ = (p.s r x ξ).comp
        ((1 - (t:ℂ)) • LinearMap.id + (t:ℂ) • u.f x) := by
      apply LinearMap.ext
      intro z
      rw [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
        map_add,map_smul,map_smul]
      rfl
    rw [eq]
    exact (p.iso x r ξ he).comp (u.bij x t ht)
  · apply Path.ofSegment (p := q) (q := modify u v p) p.compact p.stable Subset.rfl Subset.rfl
    intro t ht x r ξ he
    exact (v.bij x t ht).comp ((p.iso x r ξ he).comp (u.full x))
end Gauge

variable {O : Set U} (f : PatchMap j i O γ α) (h : PatchMap i j O α γ)

lemma compCont (ho : IsOpen O) (y : N) (w : V C.B.rank) (x : U)
    (hx : x ∈ O) (hy : j.f x ∈ C.B.patch y) :
    ContinuousAt (fun t => incl C y (j.f t)
      (h.f t (f.f t (Exterior.proj C y (j.f t) w)))) x := by
  let z := i.f x
  let H (t : U) := ((incl C y (j.f t)).comp
    ((h.f t).comp (Exterior.proj A z (i.f t)))).toContinuousLinearMap
  have ch : ContinuousAt H x :=
    continuousAt_clm_apply.mpr fun r => (h.continuous z y r).continuousAt
      ((ho.inter (((A.B.opened z).preimage i.embedding.continuous).inter
        ((C.B.opened y).preimage j.embedding.continuous))).mem_nhds ⟨hx,A.B.covers z,hy⟩)
  have cf := (f.continuous y z w).continuousAt (x := x)
    ((ho.inter (((C.B.opened y).preimage j.embedding.continuous).inter
      ((A.B.opened z).preimage i.embedding.continuous))).mem_nhds ⟨hx,hy,A.B.covers z⟩)
  apply (ch.clm_apply cf).congr_of_eventuallyEq
  filter_upwards with t
  let r := f.f t (Exterior.proj C y (j.f t) w)
  exact congrArg (fun s => incl C y (j.f t) (h.f t s)) (retract A z _ r).symm

def blend {X : Type} [AddCommGroup X] [Module ℂ X] (s : ℝ) (T : X →ₗ[ℂ] X) :=
  (1 - (s:ℂ)) • (LinearMap.id : X →ₗ[ℂ] X) + (s:ℂ) • T

lemma blend_mul {X : Type} [AddCommGroup X] [Module ℂ X] (s t : ℝ) (T : X →ₗ[ℂ] X) :
    blend s (blend t T) = blend (s*t) T := by
  unfold blend
  rw [smul_add,smul_smul,smul_smul,← add_assoc,← add_smul,Complex.ofReal_mul]
  congr 2
  ring

lemma localGauge (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x)
    (ho : IsOpen O) (st : ∀ g : G, ∀ x ∈ O, g • x ∈ O)
    (bij : ∀ x ∈ O, ∀ t ∈ Icc (0:ℝ) 1, Function.Bijective (blend t ((h.f x).comp (f.f x))))
    {K : Set U} (hk : IsCompact K) (sub : K ⊆ O)
    {χ : U → ℝ} (hc : Continuous χ) (hb : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (he : ∀ (g : G) x, χ (g • x) = χ x) (hz : ∀ x ∉ K, χ x = 0) :
    ∃ r : Gauge γ, ∀ x, χ x = 1 → r.f (j.f x) = (h.f x).comp (f.f x) := by
  classical
  let T := fun x => (h.f x).comp (f.f x)
  let r (y : N) := (LinearMap.id : C.fiber y →ₗ[ℂ] C.fiber y) +
    j.zeroExtend (V := fun z => C.fiber z →ₗ[ℂ] C.fiber z)
      (fun x => blend (χ x) (T x) - LinearMap.id) y
  have onIm (x : U) : r (j.f x) = blend (χ x) (T x) := by
    unfold r
    rw [Inclusion.zeroExtend_apply,add_comm,sub_add_cancel]
  have off (y : N) (hy : y ∉ j.f '' K) : r y = LinearMap.id := by
    by_cases h' : y ∈ range j.f
    · obtain ⟨x,rfl⟩ := h'
      rw [onIm,hz x (fun hx => hy (mem_image_of_mem _ hx))]
      simp [blend]
    unfold r
    rw [Inclusion.zeroExtend_off _ _ h',add_zero]
  refine ⟨⟨r,?_,?_,?_⟩,fun x hx => by change r (j.f x) = _; rw [onIm,hx]; simp [blend,T]⟩
  · intro y z hy
    apply continuousAt_clm_apply.mpr
    intro w
    have cp (z : N) (hy : z ∈ C.B.patch y) := (smoothProjection γ y z hy w).continuousAt
    by_cases h' : z ∈ j.f '' K
    · obtain ⟨x,hx,rfl⟩ := h'
      have cχ := Complex.continuous_ofReal.comp hc
      have ca := ((continuous_const (y := (1:ℂ))).sub cχ).continuousAt.smul
        ((cp _ hy).comp j.embedding.continuous.continuousAt)
      have cb := cχ.continuousAt.smul (compCont f h ho y w x (sub hx) hy)
      rw [ContinuousAt,← j.embedding.map_nhds_eq x,tendsto_map'_iff]
      apply (ca.add cb).congr_of_eventuallyEq
      filter_upwards with t
      change incl C y (j.f t) (r (j.f t) (Exterior.proj C y (j.f t) w)) = _
      rw [onIm]
      simp only [blend,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
      rfl
    · apply (cp z hy).congr_of_eventuallyEq
      filter_upwards [(hk.image j.embedding.continuous).isClosed.isOpen_compl.mem_nhds h'] with t ht
      change incl C y t (r t (Exterior.proj C y t w)) = _
      rw [off t ht]
      rfl
  · intro g z w
    by_cases h' : z ∈ j.f '' O
    · obtain ⟨x,hx,rfl⟩ := h'
      let s : ∀ y, C.fiber y := fun y =>
        if p : g⁻¹ • j.f x = y then moveFiber C p w else 0
      have es : s (g⁻¹ • j.f x) = w := by simp [s,moveFiber]
      let a := i.zeroExtend (V := fun y => A.fiber y) (fun t => f.f t (s (j.f t)))
      have ea (t : U) : a (i.f t) = f.f t (s (j.f t)) := i.zeroExtend_apply _ t
      let b := j.zeroExtend (V := fun y => C.fiber y) (fun t => h.f t (a (i.f t)))
      have eb (t : U) : b (j.f t) = h.f t (a (i.f t)) := j.zeroExtend_apply _ t
      have eq : r (g⁻¹ • j.f x) (s _) =
          (1 - (χ x:ℂ)) • s (g⁻¹ • j.f x) + (χ x:ℂ) • b (g⁻¹ • j.f x) := by
        rw [← hj,onIm,he,eb,ea]
        rfl
      rw [← es,eq,onIm]
      simp only [blend,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,T,
        LinearMap.comp_apply,map_add,map_smul]
      rw [f.equiv g x hx s a (fun t _ => ea t),h.equiv g x hx a b (fun t _ => eb t)]
    · have h'' : g⁻¹ • z ∉ j.f '' O := by
        rintro ⟨x,hx,e⟩
        exact h' ⟨g • x,st _ _ hx,by rw [hj,e,smul_inv_smul]⟩
      rw [off _ (fun H => h' (image_mono sub H)),off _ (fun H => h'' (image_mono sub H))]
      rfl
  · intro z t ht
    change Function.Bijective (blend t (r z))
    by_cases h' : z ∈ j.f '' K
    · obtain ⟨x,hx,rfl⟩ := h'
      rw [onIm,blend_mul]
      exact bij x (sub hx) _ ⟨mul_nonneg ht.1 (hb x).1,
        (mul_le_of_le_one_right ht.1 (hb x).2).trans ht.2⟩
    · rw [off _ h']
      unfold blend
      rw [← add_smul,sub_add_cancel,one_smul]
      exact Function.bijective_id

def reverse (e : PatchEquiv i j W α γ) : PatchEquiv j i W γ α :=
  ⟨e.invMap,e.toMap,e.right,e.left⟩

def restrictMap (a : PatchMap i j W α γ)
    (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x)
    (sub : O ⊆ W) (st : ∀ g : G, ∀ x ∈ O, g • x ∈ O) : PatchMap i j O α γ :=
  ⟨a.f,fun y z w => (a.continuous y z w).mono (fun _ hx => ⟨sub hx.1,hx.2⟩),
    fun g x hx s t h => a.atPoint hj g x (sub hx) s t (h _ (st _ _ hx))⟩

def restrictEquiv (e : PatchEquiv i j W α γ)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x)
    (sub : O ⊆ W) (st : ∀ g : G, ∀ x ∈ O, g • x ∈ O) : PatchEquiv i j O α γ :=
  ⟨restrictMap e.toMap hj sub st, restrictMap e.invMap hi sub st,
    fun x hx => e.left x (sub hx),fun x hx => e.right x (sub hx)⟩

lemma restrictRegular {p : ∀ x, A.fiber (i.f x) →ₗ[ℂ] C.fiber (j.f x)}
    (h : Move.RegularOn i j A C W p) (sub : O ⊆ W) : Move.RegularOn i j A C O p :=
  fun y z w l => (h y z w l).mono (fun _ hx => ⟨sub hx.1,hx.2⟩)

lemma sourceBij (e : PatchEquiv i j W α γ) (r : Approximation (reverse e) O)
    (sub : O ⊆ W) (x : U) (hx : x ∈ O) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Function.Bijective (blend t ((e.toMap.f x).comp (r.iso.toMap.f x))) := by
  have hb : Function.Bijective (e.toMap.f x) :=
    ⟨(e.left _ (sub hx)).injective,(e.right _ (sub hx)).surjective⟩
  have eq : blend t ((e.toMap.f x).comp (r.iso.toMap.f x)) =
      (e.toMap.f x).comp ((1 - (t:ℂ)) • e.invMap.f x + (t:ℂ) • r.iso.toMap.f x) := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      map_add,map_smul,map_smul,e.right _ (sub hx)]
    rfl
  rw [eq]
  exact hb.comp (r.segment x hx t ht)

lemma targetBij (e : PatchEquiv i j W α γ) (r : Approximation e O)
    (sub : O ⊆ W) (x : U) (hx : x ∈ O) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Function.Bijective (blend t ((r.iso.toMap.f x).comp (e.invMap.f x))) := by
  have hb : Function.Bijective (e.invMap.f x) :=
    ⟨(e.right _ (sub hx)).injective,(e.left _ (sub hx)).surjective⟩
  have eq : blend t ((r.iso.toMap.f x).comp (e.invMap.f x)) =
      ((1 - (t:ℂ)) • e.toMap.f x + (t:ℂ) • r.iso.toMap.f x).comp (e.invMap.f x) := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      e.right _ (sub hx)]
    rfl
  rw [eq]
  exact (r.segment x hx t ht).comp hb
end PatchApprox
namespace PatchApprox
variable {O : Set U}

variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]

include I in
lemma stableInterior {K : Set U} (st : ∀ g : G, ∀ x ∈ K, g • x ∈ K) :
    ∀ g : G, ∀ x ∈ interior K, g • x ∈ interior K := by
  intro g x hx
  have h : IsOpen ((fun y : U => g • y) '' interior K) := by
    have eq : (fun y : U => g • y) '' interior K = (fun y => g⁻¹ • y) ⁻¹' interior K := by
      ext y
      constructor
      · rintro ⟨t,ht,rfl⟩
        simpa using ht
      · exact fun h => ⟨_,h,smul_inv_smul g y⟩
    rw [eq]
    have hv : ContMDiff U.model U.model ∞ (fun y : U => g⁻¹ • y) := (contMDiff_smul (G := G) (I := I) (I' := U.model)).comp
      (contMDiff_const.prodMk contMDiff_id)
    exact isOpen_interior.preimage hv.continuous
  apply interior_maximal _ h (mem_image_of_mem _ hx)
  rintro _ ⟨t,ht,rfl⟩
  exact st g _ (interior_subset ht)

include I in
lemma buffer [BoundarylessManifold U.model U] [LocallyCompactSpace U]
    (cut : cutoffSpec) {K W : Set U} (hk : IsCompact K) (ho : IsOpen W)
    (sub : K ⊆ W) (st : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ L : Set U, IsCompact L ∧ K ⊆ interior L ∧ L ⊆ W ∧
      (∀ g : G, ∀ x ∈ L, g • x ∈ L) := by
  obtain ⟨χ,L,_,_,_,h1,hL,hsub,hst,h0⟩ := cut I U.model K W hk ho sub st
  refine ⟨L,hL,h1.trans (interior_mono ?_),hsub,hst⟩
  intro x hx
  by_contra hn
  exact zero_ne_one ((h0 x hn).symm.trans hx)

structure RegularMatch {p : Seam α β} {q : Seam γ δ} (m : PatchMatch i j p q) : Prop where
  src : Move.RegularOn i j A C m.W m.src.toMap.f
  srcInv : Move.RegularOn j i C A m.W m.src.invMap.f
  dst : Move.RegularOn i j B E m.W m.dst.toMap.f
  dstInv : Move.RegularOn j i E B m.W m.dst.invMap.f

lemma fromApproximations [BoundarylessManifold U.model U] [LocallyCompactSpace U]
    (cut : cutoffSpec) {p : Seam α β} {q : Seam γ δ} (m : PatchMatch i j p q)
    (fq : Flat q) (ho : IsOpen O) (sub : O ⊆ m.W) (inc : m.K ⊆ O)
    (st : ∀ g : G, ∀ x ∈ O, g • x ∈ O)
    (s : Approximation (reverse m.src) O) (t : Approximation m.dst O) :
    ∃ (q' : Seam γ δ) (r : PatchMatch i j p q'), Path q q' ∧ Flat q' ∧
      r.K = m.K ∧ r.W ⊆ m.W ∧ RegularMatch r := by
  obtain ⟨χ,L,hχ,hb,hi,h1,hL,hl,_,h0⟩ := cut I U.model m.K O m.compact ho inc st
  obtain ⟨u,hu⟩ := localGauge s.iso.toMap (restrictMap m.src.toMap m.hj sub st)
    m.hi m.hj ho st (sourceBij m.src s sub) hL hl hχ.continuous hb hi h0
  obtain ⟨v,hv⟩ := localGauge (restrictMap m.dst.invMap m.hi sub st) t.iso.toMap
    m.hi m.hj ho st (targetBij m.dst t sub) hL hl hχ.continuous hb hi h0
  let V := interior {y | χ y = 1}
  have sv : V ⊆ O := by
    intro x hx
    apply hl
    by_contra hn
    exact zero_ne_one ((h0 x hn).symm.trans (show x ∈ {y | χ y = 1} from interior_subset hx))
  have iv : ∀ g : G, ∀ x ∈ V, g • x ∈ V :=
    stableInterior (I := I) (K := {y | χ y = 1}) (fun g x hx => (hi g x).trans hx)
  let q' := Gauge.modify u v q
  let r : PatchMatch i j p q' := {
    hi := m.hi
    hj := m.hj
    K := m.K
    compact := m.compact
    stable := m.stable
    W := V
    opened := isOpen_interior
    invariant := iv
    sub := h1
    srcCore := m.srcCore
    dstCore := m.dstCore
    src := restrictEquiv (reverse s.iso) m.hi m.hj sv iv
    dst := restrictEquiv t.iso m.hi m.hj sv iv
    block := by
      intro x hx a ξ he z
      have hx' : χ x = 1 := show x ∈ {y | χ y = 1} from interior_subset hx
      change v.f (j.f x) (q.s a (j.f x) (push j x ξ) (u.f (j.f x) (s.iso.invMap.f x z))) =
        t.iso.toMap.f x (p.s a (i.f x) (push i x ξ) z)
      rw [hu x hx',hv x hx']
      change t.iso.toMap.f x (m.dst.invMap.f x (q.s a (j.f x) (push j x ξ)
        (m.src.toMap.f x (s.iso.toMap.f x (s.iso.invMap.f x z))))) = _
      rw [s.iso.right x (sv hx),m.block x (sub (sv hx)) a ξ he,m.dst.left x (sub (sv hx))] }
  exact ⟨q',r,Gauge.path u v q,Gauge.flat u v q fq,rfl,sv.trans sub,
    restrictRegular s.backward sv,restrictRegular s.forward sv,restrictRegular t.forward sv,
    restrictRegular t.backward sv⟩

theorem regularize (cut : cutoffSpec) (split : splittingSpec)
    {ι : Type} [Fintype ι] (ρ : G → Matrix ι ι ℝ)
    (hc : ∀ i j, Continuous (fun g => ρ g i j)) (hmul : ∀ g h, ρ (g*h) = ρ g * ρ h)
    (hinj : Function.Injective ρ) (hm : Closed M) (hn : Closed N)
    {p : Seam α β} {q : Seam γ δ} (m : PatchMatch i j p q) (fq : Flat q) :
    ∃ (q' : Seam γ δ) (r : PatchMatch i j p q'), Path q q' ∧ Flat q' ∧
      r.K = m.K ∧ r.W ⊆ m.W ∧ RegularMatch r := by
  let : CompactSpace M := hm.1
  let : CompactSpace N := hn.1
  let : BoundarylessManifold M.model M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hm.2
  let : BoundarylessManifold N.model N := ModelWithCorners.Boundaryless.of_boundary_eq_empty hn.2
  let : LocallyCompactSpace U := i.embedding.locallyCompactSpace
  let : BoundarylessManifold U.model U := openBoundary i hm (fun h => i.smoothInverse h)
  obtain ⟨W₁,_,h₁,_,_,⟨a⟩,⟨b⟩⟩ := commonFrames cut split ρ hc hmul hinj α β isCompact_univ
  obtain ⟨W₂,_,h₂,_,_,⟨c⟩,⟨d⟩⟩ := commonFrames cut split ρ hc hmul hinj γ δ isCompact_univ
  obtain ⟨K,hk,inc,sub,st⟩ := buffer (I := I) cut m.compact m.opened m.sub m.invariant
  obtain ⟨s⟩ := smoothEquiv (c.restrict h₂) (a.restrict h₁) (reverse m.src)
    m.hj m.hi m.opened hk sub st isOpen_interior interior_subset (stableInterior (I := I) st)
  obtain ⟨t⟩ := smoothEquiv (b.restrict h₁) (d.restrict h₂) m.dst
    m.hi m.hj m.opened hk sub st isOpen_interior interior_subset (stableInterior (I := I) st)
  exact fromApproximations cut m fq isOpen_interior (interior_subset.trans sub) inc
    (stableInterior (I := I) st) s t

end PatchApprox

namespace PatchApprox
open LocalApprox BoundaryField Exterior
variable {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
    {b : SummandAction (G := G) I T}

def segmentIso (σ τ : D.Symb T) : Prop :=
  ∀ x ξ, ξ ≠ 0 → ∀ t ∈ Icc (0:ℝ) 1,
    Function.Bijective ((1-(t:ℂ)) • σ x ξ + (t:ℂ) • τ x ξ)

def rayConst (K : Set U) (σ : D.Symb T) : Prop :=
  ∀ x ∉ K, ∀ ξ η, ξ ≠ 0 → η ≠ 0 → σ x ξ = σ x η

def radial (σ : D.Symb T) : Prop :=
  ∀ x ξ, ξ ≠ 0 → ∀ c : ℝ, 0 < c → σ x (c • ξ) = σ x ξ

def smoothAt (σ : D.Symb T) (x : U) : Prop :=
  ∀ u, x ∈ operatorPatch D.B T.B u → ∀ η, cov u x η ≠ 0 → ∀ v,
    ContMDiffAt (U.model.prod 𝓘(ℝ,Ray U)) 𝓘(ℝ,V T.B.rank) ∞
      (fun z : U × Ray U => coordinates σ u z.1 z.2 v) (x,η)

lemma smoothAt_iff (σ : D.Symb T) : SmoothBoundary σ ↔ ∀ x, smoothAt σ x := by
  constructor
  · intro h x u hx η hn v
    exact (Orbit.smoothMatrixAt h u x η hx hn).clm_apply contMDiffAt_const
  · intro h u v j z hz
    exact (contMDiffAt_pi_module_iff.mp (h z.1 u hz.1 z.2 hz.2 v) j).contMDiffWithinAt

def rayContinuous (σ : D.Symb T) : Prop :=
  ∀ u v (z : U × Ray U), z.1 ∈ operatorPatch D.B T.B u → cov u z.1 z.2 ≠ 0 →
    ContinuousAt (fun y : U × Ray U => coordinates σ u y.1 y.2 v) z

lemma seamContinuous (p : Seam a b) : rayContinuous (p.s 1) := by
  intro u v z hz hn
  let F := fun y : U × Ray U => ((0:ℝ), y.1, (1:ℝ), y.2)
  have c : Continuous F := by unfold F; fun_prop
  let S := {y : U × Ray U | y.1 ∈ operatorPatch D.B T.B u ∧ y.2 ≠ 0}
  have ho : IsOpen S := ((chartOpen D T u).preimage continuous_fst).inter
    (isOpen_ne_fun continuous_snd continuous_const)
  have h := (p.continuous u v).comp (c.continuousOn (s := S))
    (fun y hy => ⟨by simp [F],hy.1,by
      exact ⟨by simp [F],Or.inl rfl,Or.inr ((cov_nonzero_iff _ _ _).mpr hy.2)⟩⟩)
  exact h.continuousAt (ho.mem_nhds ⟨hz,(cov_nonzero_iff _ _ _).mp hn⟩)

lemma edgeOne {K : Set U} {x : U} {ξ : Cotangent U x} (hn : ξ ≠ 0) : Edge K x 1 ξ :=
  ⟨by simp,Or.inl rfl,Or.inr hn⟩

lemma pathBoundary (hu : Closed U) {p q : Seam a b} (h : segmentIso (p.s 1) (q.s 1)) :
    Path p q := by
  let : CompactSpace U := hu.1
  apply Path.ofSegment (p := p) (q := q) isCompact_univ (fun _ _ _ => trivial)
    (subset_univ _) (subset_univ _)
  intro t ht x r ξ he
  obtain rfl := he.2.1.resolve_right (by simp)
  exact h x ξ (he.2.2.resolve_left one_ne_zero) t ht

lemma existsRay (hd : U.dim ≠ 0) (x : U) : ∃ ξ : Cotangent U x, ξ ≠ 0 :=
  ⟨cov x x (fun _ => 1),(cov_nonzero_iff _ _ _).mpr
    (fun h => one_ne_zero (congrFun h ⟨0,Nat.pos_of_ne_zero hd⟩))⟩

lemma realize [IsTopologicalGroup G] [LieGroup I ∞ G] (p : Seam a b) (hu : Closed U) (hd : U.dim ≠ 0)
    {K : Set U} (hk : IsCompact K) (st : ∀ g : G, ∀ x ∈ K, g • x ∈ K)
    {σ : D.Symb T} (hc : rayContinuous σ) (hr : radial σ) (he : InvariantSymbol a b σ)
    (ho : rayConst K σ) (hs : segmentIso (p.s 1) σ) :
    ∃ q : Seam a b, Path p q ∧ Flat q ∧ q.K = K ∧
      ∀ x ξ, ξ ≠ 0 → q.s 1 x ξ = σ x ξ := by
  classical
  choose e en using existsRay hd
  let f := fun x (ξ : Cotangent U x) => if ξ = 0 then e x else ξ
  let τ : D.Symb T := fun x ξ => σ x (f x ξ)
  have ne (x ξ) : f x ξ ≠ 0 := by unfold f; split; exact en x; assumption
  have eq (x ξ) (hn : ξ ≠ 0) : τ x ξ = σ x ξ := by simp [τ,f,hn]
  have outside (x) (h : x ∉ K) (ξ η) : τ x ξ = τ x η := ho x h _ _ (ne _ _) (ne _ _)
  have inv (g : G) (x ξ) (hn : ξ ≠ 0) : symbolOrbit a b τ g x ξ = τ x ξ := by
    unfold symbolOrbit
    rw [eq _ _ (Orbit.push_nonzero I g x hn),eq _ _ hn]
    exact he g x ξ hn
  have cont : ContinuousSeam K (fun _ _ => τ) := by
    intro u v z hz
    have pull (η : Stabilize.Params U → Ray U) (hη : Continuous η)
        (hn : cov u z.2.1 (η z) ≠ 0) :
        ContinuousAt (fun y : Stabilize.Params U => coordinates τ u y.2.1 (η y) v) z := by
      apply ((hc u v (z.2.1,η z) hz.2.1 hn).comp
        (f := fun y : Stabilize.Params U => (y.2.1,η y))
        (continuous_snd.fst.prodMk hη).continuousAt).congr_of_eventuallyEq
      filter_upwards [(isOpen_ne_fun hη continuous_const).mem_nhds
        ((cov_nonzero_iff _ _ _).mp hn)] with y hy
      simp only [Function.comp_apply,coordinates,extendSym,eq _ _ ((cov_nonzero_iff _ _ _).mpr hy)]
    by_cases h : cov u z.2.1 z.2.2.2 ≠ 0
    · exact (pull _ continuous_snd.snd.snd h).continuousWithinAt
    have hx : z.2.1 ∉ K := hz.2.2.2.1.resolve_left (by rw [hz.2.2.2.2.resolve_right h]; exact zero_ne_one)
    let η := fun _ : Fin U.dim => (1:ℝ)
    have hn : η ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0,Nat.pos_of_ne_zero hd⟩)
    apply ContinuousAt.continuousWithinAt
    apply (pull (fun _ => η) continuous_const ((cov_nonzero_iff _ _ _).mpr hn)).congr_of_eventuallyEq
    filter_upwards [(show Continuous (fun t : Stabilize.Params U => t.2.1) from continuous_snd.fst).continuousAt
      (hk.isClosed.isOpen_compl.mem_nhds hx)] with y hy
    simp only [coordinates,extendSym,outside _ hy _ (cov u y.2.1 η)]
    rfl
  let q : Seam a b := {
    K := K
    compact := hk
    stable := st
    s := fun _ => τ
    continuous := cont
    iso := fun x _ ξ _ => by simpa using hs x _ (ne x ξ) 1 (by simp)
    rays := by
      intro x r ξ _ c hc'
      by_cases h : ξ = 0
      · rw [h,smul_zero]
      rw [eq _ _ (smul_ne_zero hc'.ne' h),eq _ _ h,hr x ξ h c hc']
    center := fun x hx ξ => outside x hx ξ 0
    invariant := by
      intro g x r ξ hx
      by_cases h : ξ ≠ 0
      · exact inv g x ξ h
      have hm := hx.2.1.resolve_left (by rw [hx.2.2.resolve_right h]; exact zero_ne_one)
      have hn : (backMap I g).f x ∉ K := fun hh => hm (by
        change g⁻¹ • x ∈ K at hh
        simpa using st g _ hh)
      simpa only [symbolOrbit,outside x hm _ 0,outside _ hn _ 0] using inv g x (e x) (en x) }
  refine ⟨q,pathBoundary hu ?_,fun x hx _ ξ _ => outside x hx ξ 0,rfl,eq⟩
  intro x ξ hn t ht
  change Function.Bijective ((1 - (t:ℂ)) • p.s 1 x ξ + (t:ℂ) • τ x ξ)
  rw [eq x ξ hn]
  exact hs x ξ hn t ht

open Orbit
variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]

lemma smoothEq {σ τ : D.Symb T} (hs : SmoothBoundary σ)
    (h : ∀ x ξ, ξ ≠ 0 → τ x ξ = σ x ξ) : SmoothBoundary τ := by
  intro y w l
  apply (hs y w l).congr
  intro z hz
  simp only [extendSym,h _ _ hz.2]

lemma smoothStep (p : Seam a b) (hu : Closed U) (hd : U.dim ≠ 0)
    (fp : Flat p) {K : Set U} (hk : IsCompact K)
    (st : ∀ g : G, ∀ x ∈ K, g • x ∈ K) (sub : p.K ⊆ interior K) :
    ∃ q : Seam a b, Path p q ∧ Flat q ∧ q.K = K ∧ SmoothBoundary (q.s 1) ∧
      segmentIso (p.s 1) (q.s 1) := by
  let : CompactSpace U := hu.1
  let : BoundarylessManifold U.model U := ModelWithCorners.Boundaryless.of_boundary_eq_empty hu.2
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate U.model isClosed_univ
    T.B.patch T.B.opened (fun x _ => mem_iUnion.mpr ⟨x,T.B.covers x⟩)
  obtain ⟨σ,hs,hr,he,ha⟩ := Control.beforeAverage ρ hρ p fp hd sub (δ := 1/2) (by norm_num)
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let P : TopologicalSpace.PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ := Measure.haarMeasure P
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := P)⟩
  have bound := averageAllowed μ ρ p hs ha
  have seg : segmentIso (p.s 1) (average μ a b σ) :=
    fun x ξ hn t ht => Control.segment ρ (p.boundaryInvertible x ξ hn) (by norm_num)
      (bound x ξ hn) t ht
  have sm := smoothAverage μ a b hs
  obtain ⟨q,hq,hf,e,eq⟩ := realize p hu hd hk st (σ := average μ a b σ)
    (fun u v z hx hn => sm.chartContinuous u v z hx ((cov_nonzero_iff _ _ _).mp hn))
    (fun x ξ _ => averageRays μ a b hr x ξ) (averageInvariant μ a b hs)
    (fun x hx ξ η _ _ => averageExterior μ a b st he x hx ξ η) seg
  refine ⟨q,hq,hf,e,smoothEq sm eq,?_⟩
  intro x ξ hn
  rw [eq x ξ hn]
  exact seg x ξ hn
open LocalApprox BoundaryField Exterior

lemma smoothEnd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {p : U → F →L[ℝ] F} {x : U} (h : ∀ v, ContMDiffAt U.model 𝓘(ℝ,F) ∞
      (fun t => p t v) x) : ContMDiffAt U.model 𝓘(ℝ,F →L[ℝ] F) ∞ p x := by
  let B := Module.finBasis ℝ F
  let a : (F →L[ℝ] F) →ₗ[ℝ] (Fin (Module.finrank ℝ F) → F) := {
    toFun T j := T (B j)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hi : Function.Injective a := by
    intro u v eq
    exact ContinuousLinearMap.ext fun z =>
      LinearMap.congr_fun (show u.toLinearMap = v.toLinearMap from B.ext (congrFun eq)) z
  obtain ⟨r,hr⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have ha : ContMDiffAt U.model 𝓘(ℝ,Fin (Module.finrank ℝ F) → F) ∞
      (fun t => a (p t)) x := contMDiffAt_pi_module_iff.mpr fun j => h (B j)
  apply (r.toContinuousLinearMap.contMDiff.contMDiffAt.comp x ha).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => (LinearMap.congr_fun hr (p t)).symm

def carrierCoords (u x : U) : Ray U ≃ₗ[ℝ] Cotangent U x where
  toFun := cov u x
  invFun ξ l := ξ (chartBasis u x l)
  left_inv v := by funext l; simp [cov]
  right_inv := cov_coords u x
  map_add' v w := by apply (chartBasis u x).ext; intro l; simp [cov]
  map_smul' c v := by apply (chartBasis u x).ext; intro l; simp [cov]

def pushCoords (i : Inclusion U M) (u : M) (w x : U) : Ray U ≃ₗ[ℝ] Ray M :=
  ((carrierCoords w x).trans (pushEquiv i x)).trans (carrierCoords u (i.f x)).symm

lemma pushCoords_smooth (i : Inclusion U M) (u : M) (w : U) (x : U)
    (η : Ray U) (hu : i.f x ∈ chartDomain u) (hw : x ∈ chartDomain w) :
    ContMDiffAt (U.model.prod 𝓘(ℝ,Ray U)) 𝓘(ℝ,Ray M) ∞
      (fun z : U × Ray U => pushCoords i u w z.1 z.2) (x,η) := by
  let A := pushCoords i u w
  let K := fun y => ((A x).trans (A y).symm).toLinearMap.toContinuousLinearMap
  have sk : ContMDiffAt U.model 𝓘(ℝ,Ray U →L[ℝ] Ray U) ∞ K x := by
    apply smoothEnd
    intro r
    exact (pullCoords_smooth i u w (x,A x r) hu hw).comp x
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have kx : K x = 1 := by
    apply ContinuousLinearMap.ext
    exact (A x).symm_apply_apply
  have ck : ContDiffAt ℝ ∞ Ring.inverse (K x) := by
    rw [kx]
    exact contDiffAt_ringInverse ℝ (1 : (Ray U →L[ℝ] Ray U)ˣ)
  have h := ((ck.comp_contMDiffAt sk).comp (x,η) (f := Prod.fst)
    (contMDiffAt_fst (J := 𝓘(ℝ,Ray U)))).clm_apply contMDiffAt_snd
  apply ((A x).toLinearMap.toContinuousLinearMap.contMDiff.contMDiffAt.comp _ h).congr_of_eventuallyEq
  have hkc : ContinuousAt (fun z : U × Ray U => K z.1) (x,η) := (sk.comp (x,η) (f := Prod.fst) (contMDiffAt_fst (J := 𝓘(ℝ,Ray U)))).continuousAt
  filter_upwards [hkc.eventually
    (Units.isOpen.eventually_mem (show IsUnit (K x) by rw [kx]; exact isUnit_one))] with z hz
  let r := (A x).symm (A z.1 z.2)
  have eq : K z.1 r = z.2 := by
    change (A z.1).symm (A x ((A x).symm (A z.1 z.2))) = _
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
  have inv : Ring.inverse (K z.1) z.2 = r := by
    rw [← eq]
    exact congrArg (fun t : Ray U →L[ℝ] Ray U => t r) (Ring.inverse_mul_cancel _ hz)
  change A z.1 z.2 = A x (Ring.inverse (K z.1) z.2)
  rw [inv]
  exact ((A x).apply_symm_apply _).symm

variable {p : Seam α β} {q : Seam γ δ} (m : PatchMatch i j p q)

def transfer (σ : A.Symb B) : C.Symb E :=
  j.zeroExtend (V := fun y => Cotangent N y → C.fiber y →ₗ[ℂ] E.fiber y)
    (fun x η => (m.dst.toMap.f x).comp
      ((σ (i.f x) (push i x ((pushEquiv j x).symm η))).comp (m.src.invMap.f x)))

lemma transfer_apply (σ : A.Symb B) (x : U) (η : Cotangent N (j.f x)) (w : C.fiber (j.f x)) :
    transfer m σ (j.f x) η w = m.dst.toMap.f x
      (σ (i.f x) (push i x ((pushEquiv j x).symm η)) (m.src.invMap.f x w)) := by
  unfold transfer
  rw [Inclusion.zeroExtend_apply]
  rfl

lemma transfer_push (σ : A.Symb B) (x : U) (ξ : Cotangent U x) (w : C.fiber (j.f x)) :
    transfer m σ (j.f x) (push j x ξ) w =
      m.dst.toMap.f x (σ (i.f x) (push i x ξ) (m.src.invMap.f x w)) := by
  rw [transfer_apply]
  exact congrArg (fun a => m.dst.toMap.f x (σ (i.f x) (push i x a) (m.src.invMap.f x w)))
    ((pushEquiv j x).symm_apply_apply ξ)

lemma ambientSmooth (h : RegularMatch m) {σ : A.Symb B} (hs : SmoothBoundary σ)
    (u : N) (x : U) (hx : x ∈ m.W) (hu : j.f x ∈ operatorPatch C.B E.B u)
    (η : Ray N) (hn : cov u (j.f x) η ≠ 0) (w : V C.B.rank) :
    ContMDiffAt (U.model.prod 𝓘(ℝ,Ray N)) 𝓘(ℝ,V E.B.rank) ∞
      (fun z : U × Ray N => coordinates (transfer m σ) u (j.f z.1) z.2 w) (x,η) := by
  let y := i.f x
  let F := fun z : U × Ray N => pushCoords i y x z.1 (pullCoords j u x z)
  have eq (z : U × Ray N) : cov y (i.f z.1) (F z) =
      push i z.1 ((pushEquiv j z.1).symm (cov u (j.f z.1) z.2)) := by
    change carrierCoords y _ ((carrierCoords y _).symm
      (pushEquiv i z.1 (cov x z.1 (pullCoords j u x z)))) = _
    rw [LinearEquiv.apply_symm_apply,pullCoords_eq]
    rfl
  have sf : ContMDiffAt (U.model.prod 𝓘(ℝ,Ray N)) 𝓘(ℝ,Ray M) ∞ F (x,η) :=
    (pushCoords_smooth i y x x _ (mem_extChartAt_source y) (mem_extChartAt_source x)).comp (x,η)
      (contMDiffAt_fst.prodMk (pullCoords_smooth j u x (x,η) hu.1.1 (mem_extChartAt_source x)))
  have ne : cov y (i.f x) (F (x,η)) ≠ 0 := by
    rw [show cov y (i.f x) (F (x,η)) = _ from eq (x,η)]
    exact (map_ne_zero_iff _ (pushEquiv i x).injective).mpr ((map_ne_zero_iff _ (pushEquiv j x).symm.injective).mpr hn)
  have hm := (Orbit.smoothMatrixAt hs y y (F (x,η))
    ⟨⟨mem_extChartAt_source y,A.B.covers _⟩,B.B.covers _⟩ ne).comp (x,η)
    (((i.smooth x).comp (x,η) (f := Prod.fst) contMDiffAt_fst).prodMk sf)
  have sc : ContMDiffAt U.model 𝓘(ℝ,V A.B.rank) ∞
      (fun t => incl A y (i.f t) (m.src.invMap.f t (Exterior.proj C u (j.f t) w))) x :=
    contMDiffAt_pi_module_iff.mpr fun l => (h.srcInv u y w l).contMDiffAt
      ((m.opened.inter (((C.B.opened u).preimage j.embedding.continuous).inter
        ((A.B.opened y).preimage i.embedding.continuous))).mem_nhds ⟨hx,hu.1.2,A.B.covers _⟩)
  let D := fun t => (incl E u (j.f t)).comp
    ((m.dst.toMap.f t).comp (Exterior.proj B y (i.f t)))
  have sd (v) : ContMDiffAt U.model 𝓘(ℝ,V E.B.rank) ∞ (fun t => D t v) x :=
    contMDiffAt_pi_module_iff.mpr fun l => (h.dst y u v l).contMDiffAt
      ((m.opened.inter (((B.B.opened y).preimage i.embedding.continuous).inter
        ((E.B.opened u).preimage j.embedding.continuous))).mem_nhds ⟨hx,B.B.covers _,hu.2⟩)
  have sm := hm.clm_apply (sc.comp (x,η) (f := Prod.fst) contMDiffAt_fst)
  apply (applyFamily (fun z : U × Ray N => D z.1) (fun r => (sd r).comp (x,η) (f := Prod.fst) contMDiffAt_fst)
    sm).congr_of_eventuallyEq
  filter_upwards with z
  let a := Exterior.proj C u (j.f z.1) w
  change incl E u (j.f z.1) (transfer m σ (j.f z.1) (cov u (j.f z.1) z.2) a) =
    incl E u (j.f z.1) (m.dst.toMap.f z.1 (Exterior.proj B y _ (incl B y _
      (σ (i.f z.1) (cov y (i.f z.1) (F z)) (Exterior.proj A y _ (incl A y _ (m.src.invMap.f z.1 a)))))))
  rw [transfer_apply,retract,retract,eq]

lemma transferSmooth (h : RegularMatch m) {σ : A.Symb B} (hs : SmoothBoundary σ)
    (y : N) (hy : y ∈ j.f '' m.W) : smoothAt (transfer m σ) y := by
  obtain ⟨x,hx,rfl⟩ := hy
  intro u hu η hn w
  let : Nonempty U := ⟨x⟩
  let g := Function.invFun j.f
  have hg : Function.LeftInverse g j.f := Function.leftInverse_invFun j.embedding.injective
  have hg' : ContMDiffAt (N.model.prod 𝓘(ℝ,Ray N)) (U.model.prod 𝓘(ℝ,Ray N)) ∞
      (fun y : N × Ray N => (g y.1,y.2)) (j.f x,η) :=
    ((j.smoothInverse hg x).comp (j.f x,η) (f := Prod.fst) contMDiffAt_fst).prodMk contMDiffAt_snd
  apply ((ambientSmooth m h hs u x hx hu η hn w).comp_of_eq hg'
    (Prod.ext (hg x) rfl)).congr_of_eventuallyEq
  filter_upwards [((j.embedding.isOpenMap m.W m.opened).preimage continuous_fst).mem_nhds
    (show (j.f x,η) ∈ Prod.fst ⁻¹' (j.f '' m.W) from ⟨x,hx,rfl⟩)] with z hz
  rcases z with ⟨z,r⟩
  obtain ⟨t,_,rfl⟩ := show z ∈ j.f '' m.W from hz
  simp only [Function.comp_apply,hg t]

lemma pushNe (i : Inclusion U M) (x : U) {ξ : Cotangent U x} (hn : ξ ≠ 0) :
    push i x ξ ≠ 0 := (map_ne_zero_iff _ (pushEquiv i x).injective).mpr hn

lemma fromPush (i : Inclusion U M) (x : U) (η : Cotangent M (i.f x)) (hn : η ≠ 0) :
    ∃ ξ : Cotangent U x, ξ ≠ 0 ∧ push i x ξ = η :=
  ⟨_,(map_ne_zero_iff _ (pushEquiv i x).symm.injective).mpr hn,(pushEquiv i x).apply_symm_apply η⟩

lemma acted {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
    {b : SummandAction (G := G) I T} {σ : D.Symb T} (hs : InvariantSymbol a b σ)
    (g : G) (x : U) (ξ : Cotangent U x) (hn : ξ ≠ 0) (z : D.fiber (g⁻¹ • x)) :
    σ x ξ (a.act g x z) = b.act g x (σ (g⁻¹ • x) (push (backMap I g) x ξ) z) := by
  have e := LinearMap.congr_fun (hs g x ξ hn) (a.act g x z)
  change b.act g x (σ (g⁻¹ • x) (push (backMap I g) x ξ)
    (inverseAct a g x (a.act g x z))) = _ at e
  rw [inverseAct_act] at e
  exact e.symm

lemma transferInv {σ : A.Symb B} (hs : InvariantSymbol α β σ)
    (g : G) (y : N) (hy : y ∈ j.f '' m.W) (η : Cotangent N y) (hn : η ≠ 0) :
    symbolOrbit γ δ (transfer m σ) g y η = transfer m σ y η := by
  classical
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨ξ,hξ,rfl⟩ := fromPush j x η hn
  apply LinearMap.ext
  intro z
  let t := g⁻¹ • x
  let w := inverseAct γ g (j.f x) z
  let s : ∀ y, C.fiber y := fun y =>
    if h : g⁻¹ • j.f x = y then moveFiber C h w else 0
  have es : s (g⁻¹ • j.f x) = w := by simp [s,moveFiber]
  let a := i.zeroExtend (V := fun y => A.fiber y) (fun r => m.src.invMap.f r (s (j.f r)))
  have ea (r : U) : a (i.f r) = m.src.invMap.f r (s (j.f r)) := i.zeroExtend_apply _ r
  let ι : Orbit.Raw M := push (backMap I g) (i.f x) (push i x ξ)
  let κ : Orbit.Raw N := push (backMap I g) (j.f x) (push j x ξ)
  let b := fun y => σ y ι (a y)
  let d := fun y => transfer m σ y κ (s y)
  have eb : d (j.f t) = m.dst.toMap.f t (b (i.f t)) := by
    unfold d b κ ι
    erw [Link.natural (i := j) I m.hj g x ξ,Link.natural (i := i) I m.hi g x ξ,ea,transfer_push]
  have e₁ := m.src.invMap.atPoint m.hi g x hx s a (ea t)
  rw [es,Control.act_inverseAct] at e₁
  have e₂ := m.dst.toMap.atPoint m.hj g x hx b d eb
  change δ.act g (j.f x) (transfer m σ (g⁻¹ • j.f x) κ w) = _
  rw [← es,transfer_push,e₁,acted hs g _ _ (pushNe i x hξ)]
  exact e₂.symm

lemma transferSeg {σ : A.Symb B} (hs : segmentIso (p.s 1) σ)
    (y : N) (hy : y ∈ j.f '' m.W) (η : Cotangent N y) (hn : η ≠ 0)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Function.Bijective ((1 - (t:ℂ)) • q.s 1 y η + (t:ℂ) • transfer m σ y η) := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨ξ,hξ,rfl⟩ := fromPush j x η hn
  have hb : Function.Bijective (m.src.invMap.f x) :=
    ⟨(m.src.right _ hx).injective,(m.src.left _ hx).surjective⟩
  have he : Function.Bijective (m.dst.toMap.f x) :=
    ⟨(m.dst.left _ hx).injective,(m.dst.right _ hx).surjective⟩
  have eq : (1 - (t:ℂ)) • q.s 1 (j.f x) (push j x ξ) + (t:ℂ) • transfer m σ (j.f x) (push j x ξ) =
      (m.dst.toMap.f x).comp (((1 - (t:ℂ)) • p.s 1 (i.f x) (push i x ξ) +
        (t:ℂ) • σ (i.f x) (push i x ξ)).comp (m.src.invMap.f x)) := by
    apply LinearMap.ext
    intro w
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
      transfer_push]
    rw [← m.block x hx 1 ξ (edgeOne hξ),m.src.right x hx]
  rw [eq]
  exact he.comp ((hs _ _ (pushNe i x hξ) t ht).comp hb)

lemma transferRadial {σ : A.Symb B} (hr : radial σ)
    (y : N) (hy : y ∈ j.f '' m.W) (η : Cotangent N y) (hn : η ≠ 0)
    (c : ℝ) (hc : 0 < c) :
    transfer m σ y (c • η) = transfer m σ y η := by
  obtain ⟨x,_,rfl⟩ := hy
  apply LinearMap.ext
  intro w
  rw [transfer_apply,transfer_apply,map_smul]
  change m.dst.toMap.f x (σ _ (pushEquiv i x (c • _)) _) = _
  erw [map_smul,hr _ _ (pushNe i x ((map_ne_zero_iff _ (pushEquiv j x).symm.injective).mpr hn)) c hc]

lemma transferConst {K : Set U} {σ : A.Symb B} (ho : rayConst (i.f '' K) σ)
    (y : N) (hy : y ∈ j.f '' m.W) (hout : y ∉ j.f '' K)
    (ξ η : Cotangent N y) (hξ : ξ ≠ 0) (hη : η ≠ 0) :
    transfer m σ y ξ = transfer m σ y η := by
  obtain ⟨x,_,rfl⟩ := hy
  obtain ⟨v,hv,rfl⟩ := fromPush j x ξ hξ
  obtain ⟨w,hw,rfl⟩ := fromPush j x η hη
  have ht : i.f x ∉ i.f '' K := fun h => hout ⟨x,(i.embedding.injective.mem_set_image).mp h,rfl⟩
  apply LinearMap.ext
  intro z
  rw [transfer_push,transfer_push,ho _ ht _ _ (pushNe i x hv) (pushNe i x hw)]

lemma exteriorFlat {p : Seam a b} (fp : Flat p) {K : Set U} (sub : p.K ⊆ K) :
    rayConst K (p.s 1) := by
  intro x hx ξ η hξ hη
  exact (fp x (mt (@sub x) hx) _ _ (edgeOne hξ)).trans
    (fp x (mt (@sub x) hx) _ _ (edgeOne hη)).symm

def mix (f : U → ℝ) (σ τ : D.Symb T) : D.Symb T :=
  fun x ξ => (1-(f x:ℂ)) • σ x ξ + (f x:ℂ) • τ x ξ

lemma mixCoord (f : U → ℝ) (σ τ : D.Symb T) (u x : U) (η : Ray U) (v : V D.B.rank) :
    coordinates (mix f σ τ) u x η v =
    (1-(f x:ℂ)) • coordinates σ u x η v + (f x:ℂ) • coordinates τ u x η v := by
  simp only [coordinates,mix,extendSym,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]

lemma localSmooth {σ τ : D.Symb T} {x : U} (hs : smoothAt σ x)
    (h : ∀ᶠ y in 𝓝 x, ∀ ξ, ξ ≠ 0 → τ y ξ = σ y ξ) : smoothAt τ x := by
  intro u hx η hn v
  apply (hs u hx η hn v).congr_of_eventuallyEq
  have ho : IsOpen {z : U × Ray U | z.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  filter_upwards [continuousAt_fst.eventually h,ho.mem_nhds
    (show (x,η) ∈ _ from (cov_nonzero_iff _ _ _).mp hn)] with z hz hn'
  simp only [coordinates,extendSym,hz _ ((cov_nonzero_iff _ _ _).mpr hn')]

lemma mixSmooth {f : U → ℝ} (hf : ContMDiff U.model 𝓘(ℝ,ℝ) ∞ f)
    {σ τ : D.Symb T} {x : U} (hs : smoothAt σ x) (ht : smoothAt τ x) :
    smoothAt (mix f σ τ) x := by
  intro u hx η hn v
  have c : ContMDiffAt (U.model.prod 𝓘(ℝ,Ray U)) 𝓘(ℝ,ℂ) ∞
      (fun z : U × Ray U => (f z.1 : ℂ)) (x,η) :=
    ((Complex.ofRealCLM.contMDiff.comp hf) x).comp (x,η) contMDiffAt_fst
  simp only [mixCoord]
  apply contMDiffAt_pi_module_iff.mpr
  intro l
  exact (((contMDiffAt_const (c := ContinuousLinearMap.mul ℝ ℂ)).clm_apply
    ((contMDiffAt_const (c := (1:ℂ))).sub c)).clm_apply
      (contMDiffAt_pi_module_iff.mp (hs u hx η hn v) l)).add
    (((contMDiffAt_const (c := ContinuousLinearMap.mul ℝ ℂ)).clm_apply c).clm_apply
      (contMDiffAt_pi_module_iff.mp (ht u hx η hn v) l))

lemma splice (cut : cutoffSpec) (p : Seam a b) (hu : Closed U) (hd : U.dim ≠ 0)
    (fp : Flat p) {K Ω : Set U} (hk : IsCompact K)
    (st : ∀ g : G, ∀ x ∈ K, g • x ∈ K) (sub : p.K ⊆ K)
    (op : IsOpen Ω) (inc : K ⊆ Ω) (iv : ∀ g : G, ∀ x ∈ Ω, g • x ∈ Ω)
    (τ : D.Symb T) (sm : ∀ x ∈ Ω, smoothAt τ x)
    (inv : ∀ g : G, ∀ x ∈ Ω, ∀ ξ, ξ ≠ 0 → symbolOrbit a b τ g x ξ = τ x ξ)
    (rad : ∀ x ∈ Ω, ∀ ξ, ξ ≠ 0 → ∀ c : ℝ, 0 < c → τ x (c • ξ) = τ x ξ)
    (out : ∀ x ∈ Ω, x ∉ K → ∀ ξ η, ξ ≠ 0 → η ≠ 0 → τ x ξ = τ x η)
    (seg : ∀ x ∈ Ω, ∀ ξ, ξ ≠ 0 → ∀ t ∈ Icc (0:ℝ) 1,
      Function.Bijective ((1-(t:ℂ)) • p.s 1 x ξ + (t:ℂ) • τ x ξ)) :
    ∃ (q : Seam a b) (V : Set U), Path p q ∧ Flat q ∧ q.K = K ∧
      IsOpen V ∧ K ⊆ V ∧ V ⊆ Ω ∧ (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧
      (∀ x ∈ V, ∀ ξ, ξ ≠ 0 → q.s 1 x ξ = τ x ξ) ∧
      (∀ x ∈ V, smoothAt (q.s 1) x) ∧ (SmoothBoundary (p.s 1) → SmoothBoundary (q.s 1)) := by
  let : CompactSpace U := hu.1
  let : BoundarylessManifold U.model U := ModelWithCorners.Boundaryless.of_boundary_eq_empty hu.2
  obtain ⟨f,H,hf,hb,hi,h1,hH,hsub,_,h0⟩ := cut I U.model K Ω hk op inc iv
  let σ := mix f (p.s 1) τ
  have off (x : U) (hx : x ∉ H) (ξ) : σ x ξ = p.s 1 x ξ := by simp [σ,mix,h0 x hx]
  have hc : rayContinuous σ := by
    intro u v z hz hn
    have c := seamContinuous p u v z hz hn
    by_cases h : z.1 ∈ H
    · have d := (sm _ (hsub h) u hz z.2 hn v).continuousAt
      have e : Continuous (fun y : U × Ray U => (f y.1 : ℂ)) :=
        Complex.continuous_ofReal.comp (hf.continuous.comp continuous_fst)
      simp only [σ,mixCoord]
      exact ((continuousAt_const.sub e.continuousAt).smul c).add (e.continuousAt.smul d)
    apply c.congr_of_eventuallyEq
    filter_upwards [(hH.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds h] with y hy
    simp only [coordinates,extendSym,off _ hy]
  have hr : radial σ := by
    intro x ξ hn c hp
    by_cases h : x ∈ H
    · unfold σ mix
      rw [p.rays _ _ _ (edgeOne hn) c hp,rad _ (hsub h) _ hn c hp]
    rw [off _ h,off _ h,p.rays _ _ _ (edgeOne hn) c hp]
  have he : InvariantSymbol a b σ := by
    intro g x ξ hn
    have eq : symbolOrbit a b σ g x ξ =
        (1-(f x:ℂ)) • symbolOrbit a b (p.s 1) g x ξ + (f x:ℂ) • symbolOrbit a b τ g x ξ := by
      apply LinearMap.ext
      intro w
      let η := push (backMap I g) x ξ
      let z := inverseAct a g x w
      change b.act g x (mix f (p.s 1) τ (g⁻¹ • x) η z) =
        (1-(f x:ℂ)) • b.act g x (p.s 1 (g⁻¹ • x) η z) + (f x:ℂ) • b.act g x (τ (g⁻¹ • x) η z)
      simp only [mix,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,hi]
    rw [eq,p.invariant _ _ _ _ (edgeOne hn)]
    by_cases h : x ∈ H
    · rw [inv _ _ (hsub h) _ hn]; rfl
    simp [off x h,h0 x h]
  have ho : rayConst K σ := by
    intro x hx ξ η hξ hη
    have e := exteriorFlat fp sub _ hx _ _ hξ hη
    by_cases h : x ∈ H
    · unfold σ mix
      rw [e,out _ (hsub h) hx _ _ hξ hη]
    rw [off _ h,off _ h,e]
  have hs : segmentIso (p.s 1) σ := by
    intro x ξ hn t ht
    by_cases h : x ∈ H
    · unfold σ mix
      rw [smul_add,smul_smul,smul_smul,← add_assoc,← add_smul,
        show 1-(t:ℂ)+t*(1-(f x:ℂ)) = 1-(↑(t*f x):ℂ) by push_cast; ring,← Complex.ofReal_mul]
      exact seg _ (hsub h) _ hn _ ⟨mul_nonneg ht.1 (hb x).1,
        (mul_le_of_le_one_right ht.1 (hb x).2).trans ht.2⟩
    rw [off _ h,← add_smul,sub_add_cancel,one_smul]
    exact p.boundaryInvertible _ _ hn
  obtain ⟨q,hq,fq,kq,e⟩ := realize p hu hd hk st hc hr he ho hs
  let V := interior {x | f x = 1}
  have one (x) (hx : x ∈ V) : f x = 1 := show x ∈ {y | f y = 1} from interior_subset hx
  have sv : V ⊆ Ω := by
    intro x hx
    exact hsub (by by_contra h; exact zero_ne_one ((h0 x h).symm.trans (one _ hx)))
  have eq (x) (hx : x ∈ V) (ξ) (hn : ξ ≠ 0) : q.s 1 x ξ = τ x ξ := by
    simp [e _ _ hn,σ,mix,one _ hx]
  refine ⟨q,V,hq,fq,kq,isOpen_interior,h1,sv,
    stableInterior (I := I) (K := {x | f x = 1}) (fun g x hx => (hi g x).trans hx),eq,?_,?_⟩
  · intro x hx
    apply localSmooth (sm x (sv hx))
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact eq y hy
  intro sp
  apply smoothEq (σ := σ) _ e
  apply (smoothAt_iff _).mpr
  intro x
  have s := (smoothAt_iff _).mp sp x
  by_cases h : x ∈ H
  · exact mixSmooth hf s (sm _ (hsub h))
  apply localSmooth s
  filter_upwards [hH.isClosed.isOpen_compl.mem_nhds h] with y hy ξ _
  exact off _ hy _

lemma relativeStep (cut : cutoffSpec) (p : Seam a b) (hu : Closed U) (hd : U.dim ≠ 0)
    (fp : Flat p) {K Ω : Set U} (hk : IsCompact K)
    (st : ∀ g : G, ∀ x ∈ K, g • x ∈ K) (sub : p.K ⊆ interior K)
    (op : IsOpen Ω) (inc : K ⊆ Ω) (iv : ∀ g : G, ∀ x ∈ Ω, g • x ∈ Ω)
    (sm : ∀ x ∈ Ω, smoothAt (p.s 1) x) :
    ∃ (q : Seam a b) (V : Set U), Path p q ∧ Flat q ∧ q.K = K ∧
      IsOpen V ∧ K ⊆ V ∧ V ⊆ Ω ∧ (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧
      (∀ x ∈ V, ∀ ξ, ξ ≠ 0 → q.s 1 x ξ = p.s 1 x ξ) ∧ SmoothBoundary (q.s 1) := by
  obtain ⟨r,pr,fr,kr,sr,seg⟩ := smoothStep p hu hd fp hk st sub
  have rev : segmentIso (r.s 1) (p.s 1) := by
    intro x ξ hn t ht
    have h := seg x ξ hn (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_sub_cancel,add_comm] at h
    exact h
  obtain ⟨q,V,rq,fq,kq,ho,hk',hv,hi,he,_,hs⟩ := splice cut r hu hd fr hk st kr.subset op inc iv
    (p.s 1) sm (fun g x _ ξ hn => p.invariant g x 1 ξ (edgeOne hn))
    (fun x _ ξ hn => p.rays x 1 ξ (edgeOne hn))
    (fun x _ => exteriorFlat fp (sub.trans interior_subset) x) (fun x _ => rev x)
  exact ⟨q,V,pr.trans rq,fq,kq,ho,hk',hv,hi,he,hs sr⟩

lemma imageStable (i : Inclusion U M) (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    {K : Set U} (st : ∀ g : G, ∀ x ∈ K, g • x ∈ K) :
    ∀ g : G, ∀ x ∈ i.f '' K, g • x ∈ i.f '' K := by
  rintro g _ ⟨x,hx,rfl⟩
  exact ⟨g • x,st g x hx,hi g x⟩

lemma imageInterior (i : Inclusion U M) {K L : Set U} (h : K ⊆ interior L) :
    i.f '' K ⊆ interior (i.f '' L) :=
  (image_mono h).trans (interior_maximal (image_mono interior_subset)
    (i.embedding.isOpenMap _ isOpen_interior))

lemma edgeOutside (i : Inclusion U M) {K : Set U} {x : U} {r : ℝ} {ξ : Cotangent U x}
    (he : Edge K x r ξ) (hx : x ∉ K) {p : Seam α β} (kp : p.K = i.f '' K) (fp : Flat p)
    {η : Cotangent U x} (hn : η ≠ 0) :
    p.s r (i.f x) (push i x ξ) = p.s 1 (i.f x) (push i x η) := by
  have y : i.f x ∉ p.K := by rw [kp,i.embedding.injective.mem_set_image]; exact hx
  exact (fp _ y _ _ ⟨he.1,Or.inr y,he.2.2.imp_right (pushNe i x)⟩).trans
    (fp _ y _ _ (edgeOne (pushNe i x hn))).symm

lemma replaceRegular (cut : cutoffSpec) (hm : Closed M) (hn : Closed N)
    (du : U.dim ≠ 0) (dm : M.dim ≠ 0) (dn : N.dim ≠ 0)
    {p : Seam α β} {q : Seam γ δ} (m : PatchMatch i j p q)
    (fp : Flat p) (fq : Flat q) (reg : RegularMatch m) : m.SmoothReplacement := by
  let : CompactSpace M := hm.1
  let : LocallyCompactSpace U := i.embedding.locallyCompactSpace
  let : BoundarylessManifold U.model U := openBoundary i hm (fun h => i.smoothInverse h)
  obtain ⟨K,hk,inc,sub,st⟩ := buffer (I := I) cut m.compact m.opened m.sub m.invariant
  obtain ⟨s,ps,fs,ks,ss,seg⟩ := smoothStep p hm dm fp (hk.image i.embedding.continuous)
    (imageStable i m.hi st) (m.srcCore.subset.trans (imageInterior i inc))
  have sinv : InvariantSymbol α β (s.s 1) := fun g x ξ h => s.invariant g x 1 ξ (edgeOne h)
  have srad : radial (s.s 1) := fun x ξ h => s.rays x 1 ξ (edgeOne h)
  obtain ⟨t,V,qt,ft,kt,ov,kv,sv,iv,eq,sm,_⟩ :=
    splice cut q hn dn fq (hk.image j.embedding.continuous) (imageStable j m.hj st)
      (m.dstCore.subset.trans (image_mono (inc.trans interior_subset)))
      (j.embedding.isOpenMap _ m.opened) (image_mono sub) (imageStable j m.hj m.invariant)
      (transfer m (s.s 1)) (transferSmooth m reg ss) (transferInv m sinv)
      (transferRadial m srad) (transferConst m (exteriorFlat fs ks.subset)) (transferSeg m seg)
  obtain ⟨L,hL,kl,lv,il⟩ := buffer (G := G) (I := I) cut hk (ov.preimage j.embedding.continuous)
    (fun x hx => kv ⟨x,hx,rfl⟩) (by
      intro g x hx
      change j.f (g • x) ∈ V
      rw [m.hj]
      exact iv _ _ hx)
  have sl : s.K ⊆ i.f '' L := ks.subset.trans (image_mono (kl.trans interior_subset))
  obtain ⟨p',sp',kp',ep⟩ := s.enlarge (hL.image i.embedding.continuous) (imageStable i m.hi il) sl
  have fp' : Flat p' := by
    intro x hx r ξ he
    rw [ep]
    have h := sl.trans kp'.symm.subset
    exact fs x (mt (@h x) hx) _ _ (he.mono h)
  obtain ⟨q',Z,tq',fq',kq',oz,lz,zv,iz,eq',sq'⟩ :=
    relativeStep cut t hn dn ft (hL.image j.embedding.continuous) (imageStable j m.hj il)
      (kt.subset.trans (imageInterior j kl)) ov (image_subset_iff.mpr lv) iv sm
  let O := j.f ⁻¹' Z
  have subO : O ⊆ m.W := fun x hx => j.embedding.injective.mem_set_image.mp (sv (zv hx))
  have stO : ∀ g : G, ∀ x ∈ O, g • x ∈ O := by
    intro g x hx
    change j.f (g • x) ∈ Z
    rw [m.hj]
    exact iz _ _ hx
  have bd (x) (hx : x ∈ O) (ξ : Cotangent U x) (hξ : ξ ≠ 0) (v) :
      q'.s 1 (j.f x) (push j x ξ) (m.src.toMap.f x v) =
        m.dst.toMap.f x (p'.s 1 (i.f x) (push i x ξ) v) := by
    rw [eq' _ hx _ (pushNe j x hξ),eq _ (zv hx) _ (pushNe j x hξ),transfer_push,
      m.src.left x (subO hx),ep]
  let r : PatchMatch i j p' q' :=
    ⟨m.hi,m.hj,L,hL,il,O,oz.preimage j.embedding.continuous,stO,
      fun x hx => lz ⟨x,hx,rfl⟩,kp',kq',restrictEquiv m.src m.hi m.hj subO stO,
      restrictEquiv m.dst m.hi m.hj subO stO,by
        intro x hx r ξ he v
        rcases he.2.1 with h|h
        · subst r
          exact bd x hx ξ (he.2.2.resolve_left one_ne_zero) v
        obtain ⟨η,hη⟩ := existsRay du x
        rw [edgeOutside j he h kq' fq' hη,edgeOutside i he h kp' fp' hη]
        exact bd x hx η hη v⟩
  exact ⟨p',q',r,subO,ps.trans sp',qt.trans tq',⟨fp',by rw [ep]; exact ss⟩,⟨fq',sq'⟩,
    restrictRegular reg.src subO,restrictRegular reg.srcInv subO,restrictRegular reg.dst subO,
    restrictRegular reg.dstInv subO⟩

lemma emptySmooth (p : Seam a b) (hu : Closed U) (fp : Flat p) (e : p.K = ∅) :
    ∃ q : Seam a b, Path p q ∧ q.K = p.K ∧ Flat q ∧ SmoothBoundary (q.s 1) := by
  by_cases h : U.dim = 0
  · exact ⟨p,Path.refl p,rfl,fp,(smoothFlatZeroDim h p).2.1⟩
  obtain ⟨q,pq,fq,kq,sq,_⟩ := smoothStep p hu h fp p.compact p.stable (by simp [e])
  exact ⟨q,pq,kq,fq,sq⟩

lemma emptyReplacement [IsEmpty U] (hm : Closed M) (hn : Closed N)
    {p : Seam α β} {q : Seam γ δ} (m : PatchMatch i j p q)
    (fp : Flat p) (fq : Flat q) : m.SmoothReplacement := by
  obtain ⟨p',pp',kp',fp',sp'⟩ := emptySmooth p hm fp (by rw [m.srcCore]; simp [Set.eq_empty_of_isEmpty m.K])
  obtain ⟨q',qq',kq',fq',sq'⟩ := emptySmooth q hn fq (by rw [m.dstCore]; simp [Set.eq_empty_of_isEmpty m.K])
  let r : PatchMatch i j p' q' :=
    ⟨m.hi,m.hj,m.K,m.compact,m.stable,m.W,m.opened,m.invariant,m.sub,kp'.trans m.srcCore,
      kq'.trans m.dstCore,m.src,m.dst,fun x => isEmptyElim x⟩
  refine ⟨p',q',r,Subset.rfl,pp',qq',⟨fp',sp'⟩,⟨fq',sq'⟩,?_,?_,?_,?_⟩
  all_goals intro y z w l x; exact isEmptyElim x

end PatchApprox

theorem patchComparison : ComparisonSpec.patchComparison := by
  intro cut split _ _ unit strong path ci L H G ι _ _ _ I _ _ _ _ _ _ _ _ ρ hc hmul hinj
    U _ _ M N _ _ _ _ A B C E α β γ δ hm hn i j p q m
  cases isEmpty_or_nonempty U with
  | inl h =>
    exact m.ofFlatSmoothing cut unit strong path ci hm hn fun _ _ r => PatchApprox.emptyReplacement hm hn r
  | inr h =>
    obtain ⟨x⟩ := h
    have em := KernelTransfer.dim_eq i x
    have en := KernelTransfer.dim_eq j x
    by_cases du : U.dim = 0
    · exact m.zeroDimComparison cut unit strong path ci hm hn du (em.symm.trans du) (en.symm.trans du)
    apply m.ofFlatSmoothing cut unit strong path ci hm hn
    intro p₀ q₀ r fp fq
    obtain ⟨t,s,qt,ft,_,sub,reg⟩ := PatchApprox.regularize cut split ρ hc hmul hinj hm hn r fq
    obtain ⟨p',q',r',sub',pp',tq',rest⟩ := PatchApprox.replaceRegular cut hm hn du
      (em ▸ du) (en ▸ du) s fp ft reg
    exact ⟨p',q',r',sub'.trans sub,pp',qt.trans tq',rest⟩

end IndexGeometry.GEO12.Equivariant.Relative
