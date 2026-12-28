import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DThomCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.OrdinaryDuality
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
open CategoryTheory HomologicalComplex
open scoped TensorProduct
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.LocalOrientation P202Specs.CompactOrientation P202Specs.CupProduct
open P202Specs.RelativeCupProduct P202Specs.CapProducts
namespace JointTopology.SubmanifoldDual
universe u
variable (R : Type u) [CommRing R]

/-- On a projected absolute cycle the relative cap uses the original
chain as lift, so it computes the ordinary cap with the forgotten class. -/
lemma cap_forget (d : PairProducts.{u,0} R) (P : Pair.{0}) (r n : ℕ)
    (G : homology R R P.space n)
    (D : ∀ p : ℤ, ordinaryCohomology R R P.space p ≃ₗ[R] homology R R P.space ((n : ℤ)-p))
    (hd : ByCap R P.space n G D) (a : HR R P r) :
    D r (forget R P r a) = d.relative P r (n : ℤ)
      (a ⊗ₜ[R] homologyMap (projection (ordinaryFunctor R R) P) (n : ℤ) G) := by
  let K := ordinaryComplex R R P.space
  let q := projection (ordinaryFunctor R R) P
  obtain ⟨b,rfl⟩ := DCup.lift_class (relativeCochains R R P) (r : ℤ) a
  obtain ⟨z,hz⟩ := DCup.lift_class K (n : ℤ) G
  obtain ⟨v,hv,ev⟩ := hd r (cyclesMap (relativeToAbsolute R R P) _ b) z hz
  obtain ⟨w,hw,ew⟩ := d.relative_represents P r n b (cyclesMap q _ z)
    (K.iCycles _ z) (DCup.push_i q _ z).symm
  erw [DCup.forget_rep,ev,← hz,DCup.push q (n : ℤ) z,ew]
  apply congrArg (fun t => K.homologyπ ((n : ℤ)-r) t)
  apply P202.CapProducts.cycles_injective _ _
  erw [hv,hw,DCup.forget_value]
  rfl

lemma shift_natural {X Y : TopCat.{0}} (f : X ⟶ Y) {m n : ℤ} (e : m = n)
    (x : homology R R X m) :
    DCupSpec.shiftH R _ e (homologyMap ((ordinaryFunctor R R).map f) m x) =
      (homologyFunctor R R n).map f (DCupSpec.shiftH R _ e x) := by
  subst n
  rfl

theorem dual : dualType.{u} := by
  intro R _ _ _ r k S Y _ _ _ _ M N o t i _ F G hF hG a ha
  obtain ⟨D,hd⟩ := OrdinaryDuality.duality R (r+k) Y N t isCompact_univ G hG
  refine ⟨D,hd,?_⟩
  obtain ⟨Z,hz,hs,hc,ht⟩ := ha
  let E : P202Specs.Excision.Data := ⟨supportedPair Y (Set.range i),Z,hs,
    by change closure Z ⊆ interior (Set.range i)ᶜ
       rw [hz.closure_eq,hc.isOpen_compl.interior_eq]
       exact hs⟩
  obtain ⟨π,_,⟨H⟩,hn⟩ := ht
  let n : ℤ := ((r+k : ℕ) : ℤ)
  let j := relativeMap (ordinaryFunctor R R) E.inclusion
  have : QuasiIso j := Singular.ordinaryExcision R E
  obtain ⟨μ,hμ⟩ := (ModuleCat.epi_iff_surjective (homologyMap j n)).mp inferInstance
    (homologyMap (projection (ordinaryFunctor R R) E.pair) n G)
  obtain ⟨d⟩ := P202.CapProducts.pairProducts.{u,0} R
  have hp := ThomCap.projection R r k S M o F hF E.excised.space
    (E.inclusion.map ⁻¹' Set.range i) (hc.preimage E.inclusion.map.hom.continuous)
    π (relativePullback R E.inclusion r a) μ (hn μ hμ) d
  have hnat := (DCup.natural R d E.inclusion r n μ).1 a
  have he := (Singular.homology R R H (k : ℤ)).1
  erw [cap_forget R d E.pair r (r+k) G D hd a,← hμ,← hnat,shift_natural,
    he,Functor.map_comp,ConcreteCategory.comp_apply]
  exact congrArg (fun x => (homologyFunctor R R (k : ℤ)).map i x) hp

open SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
  SmoothManifolds.AbstractTubularData P202Specs.ThomClass ThomCap
attribute [local instance] normalTopology

theorem modTwo : modTwoType := by
  intro r k S Y _ _ _ _ T U i hi N K hk o O
  obtain ⟨ν,_,_⟩ := ThomLocal.modTwo N (d := r) (fun _ => by omega)
  exact ⟨ν,canonical_signs N K hi hk o O ν⟩

variable {r k : ℕ} {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {T : SmoothManifold k .euclidean S} {U : SmoothManifold (r+k) .euclidean Y}
  {i : S → Y} (N : NormalBundle T U i) (K : TubularNeighborhood N)

lemma contraction (hi : Continuous i) :
    Nonempty (TopCat.Homotopy (tubeIn N K).map (tubeProj N K ≫ TopCat.ofHom ⟨i,hi⟩)) := by
  let shrink (t : unitInterval) (v : K.target) : K.domain :=
    ⟨normalScale N (1 - t.val) (K.homeomorph.symm v).val,
      K.star _ (K.homeomorph.symm v).property _
        ⟨sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩⟩
  have hc : Continuous (fun z : ℝ × NormalTotal N => normalScale N z.1 z.2) :=
    SmoothManifolds.AbstractTubular.bundle_scale_continuous (normalBundle N)
  have hs : Continuous (fun z : unitInterval × K.target => shrink z.1 z.2) :=
    (hc.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (K.homeomorph.symm.continuous.comp continuous_snd)))).subtype_mk _
  refine ⟨{ toFun := fun z => (K.homeomorph (shrink z.1 z.2)).val
            continuous_toFun := continuous_subtype_val.comp (K.homeomorph.continuous.comp hs)
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro v
    change (K.homeomorph (shrink 0 v)).val = v.val
    rw [show shrink 0 v = K.homeomorph.symm v by
          apply Subtype.ext
          simp [shrink,normalScale], K.homeomorph.apply_symm_apply]
  · intro v
    change (K.homeomorph (shrink 1 v)).val = i (K.homeomorph.symm v).val.proj
    rw [show shrink 1 v = ⟨normalZero N (K.homeomorph.symm v).val.proj,K.zero_mem _⟩ by
          apply Subtype.ext
          simp [shrink,normalScale,normalZero], K.zero_eq]

lemma project_support (A : Set Y) (n : ℕ) (G : homology R R (TopCat.of Y) n) :
    (relativeHomologyFunctor R R (n : ℤ)).map (supportMap (Set.subset_univ A))
      (absoluteToSupported R Y n G) =
    homologyMap (projection (ordinaryFunctor R R) (supportedPair Y A)) (n : ℤ) G := by
  let j := supportMap (Set.subset_univ A)
  change homologyMap (relativeMap (ordinaryFunctor R R) j) (n : ℤ)
    (homologyMap (projection (ordinaryFunctor R R) (supportedPair Y Set.univ)) (n : ℤ) G) = _
  have h : (ordinaryFunctor R R).map j.map = 𝟙 ((ordinaryFunctor R R).obj (TopCat.of Y)) :=
    (ordinaryFunctor R R).map_id (TopCat.of Y)
  erw [← ConcreteCategory.comp_apply,← homologyMap_comp,projection_map,h,Category.id_comp]
  rfl

def onOpen (f : TopCat.of S ⟶ TopCat.of Y) (W : Set Y) (r k : ℕ)
    (o : LocalChoice R k S) (G : homology R R (TopCat.of Y) ((r+k : ℕ) : ℤ))
    (a : HR R (supportedPair Y (Set.range f)) r) : Prop :=
  let A : Set W := Subtype.val ⁻¹' Set.range f
  let j : (⟨TopCat.of W,Aᶜ⟩ : Pair) ⟶ supportedPair Y (Set.range f) :=
    ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun _ h => h⟩
  ∃ π : TopCat.of W ⟶ TopCat.of S,
    (∀ s : S, ∀ h : f s ∈ W, π ⟨f s,h⟩ = s) ∧
    Nonempty (TopCat.Homotopy j.map (π ≫ f)) ∧
    ∀ μ : Hrel R ⟨TopCat.of W,Aᶜ⟩ (r+k),
      homologyMap (relativeMap (ordinaryFunctor R R) j) ((r+k : ℕ) : ℤ) μ =
        homologyMap (projection (ordinaryFunctor R R) (supportedPair Y (Set.range f)))
          ((r+k : ℕ) : ℤ) G →
      NormalFirst R A π r k o (relativePullback R j r a) μ

theorem smooth : smoothType.{u} := by
  intro R _ _ _ r k S Y _ _ _ _ T U i hi N K hk o O ν hν F G hF hG a ha
  let := U.topologicalManifold.hausdorff
  have ci : Continuous i := continuous_iff_continuousAt.mpr fun p => (hi.1 p).1
  let f : TopCat.of S ⟶ TopCat.of Y := TopCat.ofHom ⟨i,ci⟩
  obtain ⟨e,he⟩ := hi.2.2.2
  have hf : Topology.IsEmbedding f := by
    rw [show (⇑f) = Subtype.val ∘ e from funext fun x => (he x).symm]
    exact Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  refine dual R r k S Y (forgetSmooth T) (forgetSmooth U) o O f
    hf F G hF hG a ?_
  have hw : onOpen R f K.target r k o.val G a := by
    refine ⟨tubeProj N K,?_,contraction N K ci,?_⟩
    · intro s h
      change (K.homeomorph.symm ⟨i s,h⟩).val.proj = s
      rw [show (⟨i s,h⟩ : K.target) = K.homeomorph ⟨normalZero N s,K.zero_mem s⟩ from
        Subtype.ext (K.zero_eq s).symm,K.homeomorph.symm_apply_apply]
      rfl
    · intro μ hμ
      exact (geometric R r k S Y T U i hi N K hk o O ν hν F G hF hG a ha μ
        (hμ.trans (project_support R (Set.range i) (r+k) G).symm)).1
  have hs : K.targetᶜ ⊆ (Set.range f)ᶜ := Set.compl_subset_compl.mpr K.inclusion_mem
  refine ⟨K.targetᶜ,K.isOpen_target.isClosed_compl,hs,(isCompact_range ci).isClosed,?_⟩
  have hw' : onOpen R f K.targetᶜᶜ r k o.val G a := by rwa [compl_compl]
  obtain ⟨π,hπ,H,h⟩ := hw'
  exact ⟨π,fun s => hπ s _,H,h⟩

open P202.LocalOrientation DiskSpec LinearSignSpec DLinearSign OrientationSpec
  SmoothManifolds.ModelData

lemma integralChart {n : ℕ} {X : Type} [TopologicalSpace X]
    (M : P202Specs.LocalOrientation.Manifold n X)
    (o : P202Specs.LocalOrientation.Orientation ℤ M)
    (c : Chart n X) (p : c.source) :
    ∃ s : ℤˣ, chartValue ℤ c p s (o.val p.val) := by
  let H := relativeHomologyFunctor ℤ ℤ n
  let f := H.map (centered c p)
  let g := H.map (chartInclusion c p)
  have : IsIso f := Orientation.centered_iso c p ℤ
  have : IsIso g := chartExcision ℤ n X M c p n
  let ef := LinearEquiv.ofBijective f.hom
    ⟨(ModuleCat.mono_iff_injective f).mp inferInstance,
      (ModuleCat.epi_iff_surjective f).mp inferInstance⟩
  let eg := LinearEquiv.ofBijective g.hom
    ⟨(ModuleCat.mono_iff_injective g).mp inferInstance,
      (ModuleCat.epi_iff_surjective g).mp inferInstance⟩
  obtain ⟨a,ha⟩ := eg.surjective (o.val p.val)
  have h : IsGenerator ℤ (ef a) := (generator_map_iff ℤ ef a).mpr
    ((generator_map_iff ℤ eg a).mp (ha.symm ▸ o.property.1 p.val))
  obtain ⟨x,⟨hx,hg⟩,_⟩ := generators ℤ n _ (frame n) 1
  obtain ⟨s,hs,_⟩ := generator_change ℤ _ _ h hg
  refine ⟨s,a,ha,?_⟩
  change Oriented ℤ (frame n) s (ef a)
  rw [← hs,oriented_eq ℤ _ _ hx,Units.val_one,one_smul]
  rcases Int.units_eq_one_or s with h|h <;> simpa [h] using oriented ℤ (frame n) s

def modelManifold (n : ℕ) : P202Specs.LocalOrientation.Manifold n (E n) :=
  let e := (frame n).toHomeomorph.trans (Homeomorph.Set.univ _).symm
  ⟨inferInstance,inferInstance,Set.univ,fun _ =>
    ⟨e.toOpenPartialHomeomorph,Set.mem_univ _,Set.mem_univ _⟩⟩

lemma dualGenerator (r : ℕ) (b : ℤˣ) :
    ∃ g : HR ℤ (punctured r) r, IsGenerator ℤ g ∧
      ∀ x, Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E r)) b x →
        ev ℤ (punctured r) r g x = 1 := by
  let B := ContinuousLinearEquiv.refl ℝ (E r)
  obtain ⟨x,⟨hx,hg⟩,_⟩ := generators ℤ r _ B b
  have h : Function.Bijective (ev ℤ (punctured r) r) :=
    FiniteSupport.eval_bijective ℤ r (modelManifold r) {0} (Set.finite_singleton _)
  let l : HR ℤ (punctured r) r →ₗ[ℤ] ℤ :=
    (LinearMap.applyₗ x).comp (ev ℤ (punctured r) r)
  let e := LinearEquiv.ofBijective l ((FiniteSupport.generator_dual ℤ x hg).comp h)
  refine ⟨e.symm 1,(generator_map_iff ℤ e.symm 1).mpr (generator_one ℤ),?_⟩
  intro y hy
  rw [show y = x from (oriented_eq ℤ _ _ hy).trans (oriented_eq ℤ _ _ hx).symm]
  exact e.apply_symm_apply 1

def fiberSign (o : LocalChoice R k S) (O : LocalChoice R (r+k) Y)
    (p : S) (z : HR R (fiberPair N p) r) : Prop :=
  ∃ (a : S) (ha : p ∈ (normalBundle N).baseSet a)
    (c : Chart k S) (_ : c ∈ T.smoothStructure.val) (hp : p ∈ c.source)
    (d : Chart (r+k) Y) (hd : d ∈ U.smoothStructure.val) (hi : i p ∈ d.source)
    (L : Euclidean (r+k-k) →L[ℝ] Euclidean (r+k))
    (B : E r ≃L[ℝ] Euclidean (r+k-k)) (A : E (r+k) ≃L[ℝ] Euclidean (r+k))
    (s t b : ℤˣ) (g : HR R (modelPair.{0} (r+k-k)) r),
    HasFDerivAt (fun v => (d (fiberImage N K a p ha v)).val) L 0 ∧
    (∀ v, (LinearMap.range (N.differential p)).mkQ
      ((N.ambientTangent.fiberCoordinates.equiv d hd (i p) hi).symm (L v)) =
        (fiberLinearCoordinates N a p ha).symm v) ∧
    (∀ x : E r, ∀ y : E k, A ((joinLocal r k).map (x,y)) =
      L (B x) + SmoothManifolds.FiniteRegularityData.chartDerivative c d i p (frame k y)) ∧
    chartValue R c ⟨p,hp⟩ s (o p) ∧ chartValue R d ⟨i p,hi⟩ t (O (i p)) ∧
    b.val * s.val * sign (A.trans (frame (r+k)).symm) = t.val ∧
    relativePullback R (fiberCoordinates N a p ha) r g = z ∧
    ∀ x, Oriented R (ContinuousLinearEquiv.refl ℝ (E r)) b x →
      ev R (punctured r) r (relativePullback R (upFrame B) r g) x = 1


/-- At each point the two local homology orientations determine a
positive generator on the normal fiber. -/
lemma integralFibers (hi : SmoothManifolds.MapClassData.IsSmoothEmbedding T U i)
    (hk : NormalCompatible N K)
    (o : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth T))
    (O : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth U)) :
    ∀ p, ∃ z : HR ℤ (fiberPair N p) r, IsGenerator ℤ z ∧
      fiberSign ℤ N K o.val O.val p z := by
  choose a ha d hd hy L hL hl using hk
  choose c hc hp using T.smoothStructure.property.1.1
  let B : E r ≃L[ℝ] Euclidean (r+k-k) := (Nat.add_sub_cancel r k).symm ▸ frame r
  choose A hA using fun p => block_frame N p (a p) (ha p) (c p) (hc p) (hp p)
    (d p) (L p) B hi.1 (hd p) (hy p) (hl p)
  choose s hs using fun p => integralChart _ o (c p) ⟨p,hp p⟩
  choose t ht using fun p => integralChart _ O (d p) ⟨i p,hy p⟩
  let b (p : S) : ℤˣ := t p * s p *
    (if 0 < (LinearEquiv.det ((A p).trans (frame (r+k)).symm).toLinearEquiv).val
      then 1 else -1)
  choose w hw he using fun p => dualGenerator r (b p)
  let C := relativeCohomologyFunctor ℤ ℤ r
  let e := (C.mapIso (upIso B).op).toLinearEquiv
  let f (p : S) := (C.mapIso (P202.ThomClass.fiberCoordinatesIso N (a p) p (ha p)).op).toLinearEquiv
  let g (p : S) := e.symm (w p)
  intro p
  refine ⟨f p (g p), (generator_map_iff ℤ (f p) _).mpr
    ((generator_map_iff ℤ e.symm _).mpr (hw p)),?_⟩
  refine ⟨a p,ha p,c p,hc p,hp p,d p,hd p,hy p,L p,B,A p,s p,t p,b p,g p,
    hL p,hl p,hA p,hs p,ht p,?_,rfl,?_⟩
  · unfold b sign
    split <;> rcases Int.units_eq_one_or (s p) with h|h <;> simp [h]
  · intro x hx
    change ev ℤ (punctured r) r (e (e.symm (w p))) x = 1
    rw [e.apply_symm_apply]
    exact he p x hx

lemma integralDiscrete [DiscreteTopology S]
    (hi : SmoothManifolds.MapClassData.IsSmoothEmbedding T U i)
    (hk : NormalCompatible N K)
    (o : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth T))
    (O : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth U)) :
    ∃ ν : P202Specs.ThomClass.Orientation ℤ N r, normalSigns ℤ N K o.val O.val ν := by
  choose z hz he using integralFibers N K hi hk o O
  refine ⟨⟨z,hz,?_⟩,he⟩
  intro p
  obtain ⟨a,ha⟩ := (normalBundle N).covers p
  let C := relativeCohomologyFunctor ℤ ℤ r
  let e := (C.mapIso (P202.ThomClass.fiberCoordinatesIso N a p ha).op).toLinearEquiv
  refine ⟨a,{p},isOpen_discrete _,rfl,Set.singleton_subset_iff.mpr ha,e.symm (z p),?_⟩
  rintro q (rfl : q = p)
  exact e.apply_symm_apply _

open Filter Topology
lemma chart_near {n : ℕ} {X : Type} [TopologicalSpace X]
    (M : P202Specs.LocalOrientation.Manifold n X)
    (o : P202Specs.LocalOrientation.Orientation ℤ M)
    (c : Chart n X) (p : c.source) (s : ℤˣ) (hs : chartValue ℤ c p s (o.val p.val)) :
    ∀ᶠ q in 𝓝 p.val, ∃ h : q ∈ c.source, chartValue ℤ c ⟨q,h⟩ s (o.val q) := by
  let A : P202Specs.LocalOrientation.Manifold n X :=
    ⟨M.hausdorff,M.secondCountable,Set.univ,fun x => by
      obtain ⟨d,_,h⟩ := M.covers x
      exact ⟨d,Set.mem_univ _,h⟩⟩
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (c.open_target.mem_nhds (c.map_source p.property))
  let B : CoordinateBall A := ⟨c,Set.mem_univ _,c p.val,r,hr,hr'⟩
  have hp : p.val ∈ B.interior := ⟨p.property,Metric.mem_ball_self hr⟩
  obtain ⟨g,hg,_⟩ := Orientation.compact ℤ n X M o B.closed (ball_closed_compact B)
  let F := relativeHomologyFunctor ℤ ℤ n
  let j := openSupportInclusion B.chart.source B.closed
  have : IsIso (F.map j) := openSupportInclusion_isIso ℤ B.chart.source
    B.chart.open_source B.closed (ball_closed_closed B) (fun _ h => h.1) n
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (F.map j)).mp inferInstance g
  have value (q : X) (hq : q ∈ B.interior) :
      F.map (chartInclusion B.chart ⟨q,hq.1⟩) (F.map (Orientation.onBall B q hq) z) = o.val q := by
    rw [← ModuleCat.comp_apply,← Functor.map_comp,show Orientation.onBall B q hq ≫
      chartInclusion B.chart ⟨q,hq.1⟩ = j ≫ pointMap (B.interior_subset_closed hq) from
        PairMap.ext _ _ rfl,Functor.map_comp,ModuleCat.comp_apply,hz]
    exact hg q _
  obtain ⟨a,ha,ho⟩ := hs
  have eq : F.map (Orientation.onBall B p.val hp) z = a := by
    have : IsIso (F.map (chartInclusion c p)) := chartExcision ℤ n X M c p n
    apply (ModuleCat.mono_iff_injective (F.map (chartInclusion c p))).mp inferInstance
    exact (value p.val hp).trans ha.symm
  filter_upwards [(ball_interior_open B).mem_nhds hp] with q hq
  refine ⟨hq.1,_,value q hq,?_⟩
  have h := (P202.PrismHomotopy.relativeHomology ℤ ℤ
    (Orientation.ballHomotopy B p.val q hp hq) n).1
  rw [Functor.map_comp,Functor.map_comp] at h
  have he : F.map (centered c ⟨q,hq.1⟩) (F.map (Orientation.onBall B q hq) z) =
      F.map (centered c p) (F.map (Orientation.onBall B p.val hp) z) :=
    congrArg (fun f => f z) h.symm
  rw [eq] at he
  exact he.symm ▸ (show Oriented ℤ (frame n) s (F.map (centered c p) a) from ho)

open SmoothManifolds.FiniteRegularityData

/-! The normal-first sign on a single fiber is intrinsic. We first compare
the two tangent frames and the two normal frames on a chart overlap. -/

def splitFrame (r k : ℕ) : E (r+k) ≃ₗ[ℝ] E r × E k :=
  { (blocks r k).toLinearMap with
    invFun := fun z => (joinLocal r k).map z
    left_inv := fun z => congrArg (WithLp.toLp 2) (Fin.append_castAdd_natAdd (f := z.ofLp))
    right_inv := by
      rintro ⟨x,y⟩
      apply Prod.ext
      · ext j
        exact Fin.append_left (⇑x) (⇑y) j
      · ext j
        exact Fin.append_right (⇑x) (⇑y) j }

def parity (x : ℝ) : ℤ := if 0 < x then 1 else -1

lemma parity_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    parity (x*y) = parity x * parity y := by
  rcases lt_or_gt_of_ne hx with h|h <;> rcases lt_or_gt_of_ne hy with g|g
  · simp [parity,h.not_gt,g.not_gt,mul_pos_of_neg_of_neg h g]
  · simp [parity,h.not_gt,g,(mul_neg_of_neg_of_pos h g).not_gt]
  · simp [parity,h,g.not_gt,(mul_neg_of_pos_of_neg h g).not_gt]
  · simp [parity,h,g,mul_pos h g]

def coord {n : ℕ} (C : Euclidean n ≃L[ℝ] Euclidean n) :=
  ((frame n).trans C).trans (frame n).symm

lemma det_blocks (A A' : E (r+k) ≃L[ℝ] Euclidean (r+k))
    (D : Euclidean (r+k) ≃L[ℝ] Euclidean (r+k)) (H : E r ≃L[ℝ] E r)
    (C : Euclidean k ≃L[ℝ] Euclidean k)
    (h : ∀ x : E r, ∀ y : E k, D (A ((joinLocal r k).map (x,y))) =
      A' ((joinLocal r k).map (H x,coord C y))) :
    sign (coord D) * sign (A.trans (frame (r+k)).symm) =
    sign (A'.trans (frame (r+k)).symm) * (sign H * sign (coord C)) := by
  let a := (A.trans (frame (r+k)).symm).toLinearEquiv
  let a' := (A'.trans (frame (r+k)).symm).toLinearEquiv
  let d := (coord D).toLinearEquiv
  let e := splitFrame r k
  let j := H.toLinearEquiv.prodCongr (coord C).toLinearEquiv
  have he : a.trans d = ((e.trans j).trans e.symm).trans a' := by
    apply LinearEquiv.ext
    intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := e.symm.surjective z
    change (frame _).symm (D (frame _ ((frame _).symm (A ((joinLocal r k).map (x,y))))) ) =
      a' (e.symm (j (e (e.symm (x,y)))))
    rw [ContinuousLinearEquiv.apply_symm_apply,h,e.apply_symm_apply]
    rfl
  have hj : (LinearEquiv.det j).val = (LinearEquiv.det H.toLinearEquiv).val *
      (LinearEquiv.det (coord C).toLinearEquiv).val := by
    simp only [LinearEquiv.coe_det]
    exact LinearMap.det_prodMap H.toLinearEquiv.toLinearMap (coord C).toLinearEquiv.toLinearMap
  have hdet := congrArg (fun l => parity (LinearEquiv.det l).val) he
  change parity (LinearEquiv.det (a.trans d)).val =
    parity (LinearEquiv.det (((e.trans j).trans e.symm).trans a')).val at hdet
  rw [LinearEquiv.det_trans,LinearEquiv.det_trans,show LinearEquiv.det
    ((e.trans j).trans e.symm) = LinearEquiv.det j from LinearEquiv.det_conj j e.symm,
    Units.val_mul,Units.val_mul,parity_mul (Units.ne_zero _) (Units.ne_zero _),
    parity_mul (Units.ne_zero _) (Units.ne_zero _),hj,
    parity_mul (Units.ne_zero _) (Units.ne_zero _)] at hdet
  exact hdet

open SmoothManifolds.FiniteRegularity (derivative_cocycle chartDerivative_id chartDerivative_comp chartDerivative_exists coordinateDerivative_eq)
open scoped ENat
section Changes
variable {n : ℕ} {X : Type} [TopologicalSpace X] (M : SmoothManifold n .euclidean X)
  {c d : Chart n X} {p : X}

lemma change_chart (hc : c ∈ M.smoothStructure.val) (hd : d ∈ M.smoothStructure.val)
    (hp : p ∈ c.source) (hq : p ∈ d.source)
    (o : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth M)) {s t : ℤˣ}
    (hs : chartValue ℤ c ⟨p,hp⟩ s (o.val p)) (ht : chartValue ℤ d ⟨p,hq⟩ t (o.val p)) :
    ∃ C : Euclidean n ≃L[ℝ] Euclidean n, C.toContinuousLinearMap = chartDerivative c d id p ∧
      s.val * t.val * sign (coord C) = 1 := by
  let J := chartDerivative c d id p
  let J' := chartDerivative d c id p
  have h : J'.comp J = ContinuousLinearMap.id ℝ _ :=
    (derivative_cocycle (⊤ : ℕ∞) (by simp) _ M.smoothStructure.property.1
      c d c hc hd hc p hp hq hp).symm.trans (chartDerivative_id c p hp)
  have h' : J.comp J' = ContinuousLinearMap.id ℝ _ :=
    (derivative_cocycle (⊤ : ℕ∞) (by simp) _ M.smoothStructure.property.1
      d c d hd hc hd p hq hp hq).symm.trans (chartDerivative_id d p hq)
  let C : Euclidean n ≃L[ℝ] Euclidean n :=
    { J with invFun := J'
             left_inv := fun x => DFunLike.congr_fun h x
             right_inv := fun x => DFunLike.congr_fun h' x
             continuous_toFun := J.continuous
             continuous_invFun := J'.continuous }
  refine ⟨C,rfl,?_⟩
  let v : c.source := ⟨p,hp⟩
  let w : d.source := ⟨p,hq⟩
  let e := c.symm.trans d
  have hm : c p ∈ e.source := ⟨c.map_source hp,by simpa [c.left_inv hp] using hq⟩
  obtain ⟨U,hu,hmem,F,hF,hagree⟩ := (M.smoothStructure.property.1.2 c hc d hd).1 (c p) hm
  have fe : (fun q => F (c q).val) =ᶠ[𝓝 p] (fun q => (d q).val) := by
    have hc' := continuous_subtype_val.continuousAt.comp (c.continuousAt hp)
    filter_upwards [c.open_source.mem_nhds hp,d.open_source.mem_nhds hq,
      hc'.preimage_mem_nhds (hu.mem_nhds hmem)] with q hq₁ hq₂ hqu
    have he : c q ∈ e.source := ⟨c.map_source hq₁,by simpa [c.left_inv hq₁] using hq₂⟩
    exact (hagree _ he hqu).trans (by simp [c.left_inv hq₁])
  have hcd : ContDiffAt ℝ 1 F (c p).val :=
    (hF.contDiffAt (hu.mem_nhds hmem)).of_le (by simp)
  have hj : HasFDerivAt F C.toContinuousLinearMap (c p).val := by
    have hf := (hcd.differentiableAt one_ne_zero).hasFDerivAt
    have eq : C.toContinuousLinearMap = fderiv ℝ F (c p).val :=
      coordinateDerivative_eq c (fun q => (d q).val) p hp _ ⟨F,hf,fe⟩
    rwa [eq]
  let f := fun z : Euclidean n => F (z + (c p).val) - (d p).val
  have germ : ChartSignSpec.Germ f C := by
    have h0 : ContDiffAt ℝ 1 F (0 + (c p).val) := by rwa [zero_add]
    refine ⟨by simp [f,fe.eq_of_nhds],(h0.comp 0 (contDiffAt_id.add contDiffAt_const)).sub
      contDiffAt_const,?_⟩
    have hf : HasFDerivAt F C.toContinuousLinearMap (0 + (c p).val) := by rwa [zero_add]
    have hg := ((hf.comp (0 : Euclidean n)
      ((hasFDerivAt_id _).add_const (c p).val)).sub_const (d p).val)
    simp only [ContinuousLinearMap.comp_id] at hg
    exact hg
  have matchCharts : ∀ᶠ z in 𝓝 (0 : Euclidean n),
      ∀ a : (Orientation.domain c v).cut.excised.space, a.val = z →
      ∀ b : (Orientation.domain d w).cut.excised.space, b.val = f z →
      (Orientation.inverseChart c v).map a = (Orientation.inverseChart d w).map b := by
    have h0 : Orientation.shift c v 0 = c p := Subtype.ext (zero_add _)
    have hcon : Continuous (Orientation.shift c v) :=
      (continuous_id.add continuous_const).subtype_mk _
    have hlim : Tendsto (fun z => c.symm (Orientation.shift c v z)) (𝓝 0) (𝓝 p) := by
      have hl := (c.symm.continuousAt (show Orientation.shift c v 0 ∈ c.target by
        rw [h0]; exact c.map_source hp)).tendsto.comp (hcon.tendsto 0)
      rwa [h0,c.left_inv hp] at hl
    filter_upwards [hlim.eventually fe,hlim (d.open_source.mem_nhds hq),
      hcon.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds
        (show Orientation.shift c v 0 ∈ c.target by rw [h0]; exact c.map_source hp))]
      with z hz hzd hzc a ha b hb
    change c.symm (Orientation.shift c v a.val) = d.symm (Orientation.shift d w b.val)
    change F (c (c.symm (Orientation.shift c v z))).val = _ at hz
    rw [c.right_inv hzc] at hz
    have e' : Orientation.shift d w (f z) = d (c.symm (Orientation.shift c v z)) :=
      Subtype.ext ((sub_add_cancel _ _).trans hz)
    rw [ha,hb,e',d.left_inv hzd]
  obtain ⟨a,ha,oa⟩ := hs
  obtain ⟨b,hb,ob⟩ := ht
  let H := relativeHomologyFunctor ℤ ℤ n
  have tr := DChartSign.transition ℤ n _ _ f C germ _ _ X p
    (Orientation.inverseChart c v) (Orientation.inverseChart d w) matchCharts
    (frame n) (frame n) s t (H.map (Orientation.chartIso c v).hom a)
      (H.map (Orientation.chartIso d w).hom b)
  have eq := (tr (by rw [← ModuleCat.comp_apply,← Functor.map_comp]; exact oa)
    (by rw [← ModuleCat.comp_apply,← Functor.map_comp]; exact ob)).1
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← Functor.map_comp,
    ← Functor.map_comp] at eq
  simp only [Orientation.inverseChart,Iso.hom_inv_id_assoc] at eq
  change H.map (chartInclusion c v) a = (s.val*t.val*sign (coord C)) • H.map (chartInclusion d w) b at eq
  erw [ha,hb] at eq
  apply (o.property.1 p).1
  dsimp only
  rw [one_smul]
  rw [← Int.cast_smul_eq_zsmul ℤ,Int.cast_id] at eq
  exact eq.symm
end Changes

open SmoothManifolds.MapData

lemma id_smooth {n : ℕ} {X : Type} [TopologicalSpace X] (M : SmoothManifold n .euclidean X) :
    IsSmoothMap M M id :=
  SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _ M.smoothStructure.property.1

section
variable {p a a' : S} (ha : p ∈ (normalBundle N).baseSet a)
    (ha' : p ∈ (normalBundle N).baseSet a')
    {d d' : Chart (r+k) Y} (hd : d ∈ U.smoothStructure.val) (hd' : d' ∈ U.smoothStructure.val)
    (hy : i p ∈ d.source) (hy' : i p ∈ d'.source)

def normalChange (B B' : E r ≃L[ℝ] Euclidean (r+k-k)) : E r ≃L[ℝ] E r :=
  (B.trans (((fiberLinearCoordinates N a p ha).symm.trans
    (fiberLinearCoordinates N a' p ha')).toContinuousLinearEquiv)).trans B'.symm

lemma normalChange_apply (B B' : E r ≃L[ℝ] Euclidean (r+k-k)) (x : E r) :
    B' (normalChange N ha ha' B B' x) =
      fiberLinearCoordinates N a' p ha' ((fiberLinearCoordinates N a p ha).symm (B x)) :=
  B'.apply_symm_apply _

lemma fiber_limit : Tendsto (fiberImage N K a p ha) (𝓝 0) (𝓝 (i p)) := by
  obtain ⟨F,_,hF,_,he,_⟩ := P202.ThomClass.tubular_smoothRepresentatives N K p
  let z := fun v => (⟨p,(fiberLinearCoordinates N a p ha).symm v⟩ : NormalTotal N)
  have hz : z 0 = normalZero N p := by simp [z,normalZero]
  have hc : Continuous z := P202.ThomClass.continuous_fiberLinearCoordinates_symm N a p ha
  have h0 : z 0 ∈ K.domain := hz.symm ▸ K.zero_mem p
  have hl := (hF _ h0).1.tendsto.comp (hc.tendsto 0)
  rw [hz,he _ (K.zero_mem p),K.zero_eq] at hl
  apply hl.congr'
  filter_upwards [hc.continuousAt.preimage_mem_nhds (K.isOpen_domain.mem_nhds h0)] with v hv
  change F (z v) = _
  rw [he _ hv]
  exact (dite_eq_left (show z v ∈ K.domain from hv) : fiberImage N K a p ha v = _).symm

include hd hd' hy hy' in
lemma vertical_change
    {L L' : Euclidean (r+k-k) →L[ℝ] Euclidean (r+k)}
    (hL : HasFDerivAt (fun v => (d (fiberImage N K a p ha v)).val) L 0)
    (hL' : HasFDerivAt (fun v => (d' (fiberImage N K a' p ha' v)).val) L' 0)
    (B B' : E r ≃L[ℝ] Euclidean (r+k-k)) (x : E r) :
    chartDerivative d d' id (i p) (L (B x)) =
      L' (B' (normalChange N ha ha' B B' x)) := by
  obtain ⟨G,hG,hg⟩ := chartDerivative_exists (⊤ : ℕ∞) (by simp) d d' id (i p)
    (((id_smooth U) _).2 d hd d' hd' hy hy')
  let M := ((fiberLinearCoordinates N a p ha).symm.trans
    (fiberLinearCoordinates N a' p ha')).toContinuousLinearEquiv
  have h0 : fiberImage N K a p ha 0 = i p := by
    unfold fiberImage
    simp only [map_zero]
    split
    · exact K.zero_eq p
    · rfl
  rw [← h0] at hG
  have h₁ : HasFDerivAt (fun v => (d' (fiberImage N K a p ha v)).val)
      ((chartDerivative d d' id (fiberImage N K a p ha 0)).comp L) 0 :=
    (hG.comp 0 hL).congr_of_eventuallyEq (hg.comp_tendsto (fiber_limit N K ha)).symm
  rw [h0] at h₁
  have h₂ : HasFDerivAt (fun v => (d' (fiberImage N K a p ha v)).val)
      (L'.comp M.toContinuousLinearMap) 0 := by
    have h' : HasFDerivAt (fun v => (d' (fiberImage N K a' p ha' v)).val) L' (M 0) := by
      rwa [map_zero]
    apply (h'.comp 0 M.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards with v
    have he : (fiberLinearCoordinates N a' p ha').symm (M v) =
        (fiberLinearCoordinates N a p ha).symm v := LinearEquiv.symm_apply_apply _ _
    classical
    let f (z : NormalTotal N) := if h : z ∈ K.domain then (K.homeomorph ⟨z,h⟩).val else i p
    exact congrArg (fun u => (d' (f ⟨p,u⟩)).val) he.symm
  rw [normalChange_apply]
  exact DFunLike.congr_fun (h₁.unique h₂) (B x)

include hd hd' hy hy' in
lemma horizontal_change (hi : IsSmoothMap T U i)
    {c c' : Chart k S} (hc : c ∈ T.smoothStructure.val) (hc' : c' ∈ T.smoothStructure.val)
    (hp : p ∈ c.source) (hp' : p ∈ c'.source) (y : Euclidean k) :
    chartDerivative d d' id (i p) (chartDerivative c d i p y) =
      chartDerivative c' d' i p (chartDerivative c c' id p y) := by
  have h := chartDerivative_comp (⊤ : ℕ∞) (by simp) c d d' i id p hp (hi p).1
    ((hi p).2 c hc d hd hp hy) ((id_smooth U (i p)).2 d hd d' hd' hy hy')
  have h' := chartDerivative_comp (⊤ : ℕ∞) (by simp) c c' d' id i p hp continuousAt_id
    ((id_smooth T p).2 c hc c' hc' hp hp') ((hi p).2 c' hc' d' hd' hp' hy')
  exact DFunLike.congr_fun (h.symm.trans h') y
end

lemma sign_cancel_blocks {s s' t t' b b' a a' c d h : ℤ}
    (hs : s*s'*c = 1) (ht : t*t'*d = 1) (hb : b*s*a = t)
    (hb' : b'*s'*a' = t') (ha : a'*a' = 1) (hd : d*a = a'*(h*c)) :
    b*b'*h = 1 := by
  calc
    _ = b*b'*(s*s'*c)*(a'*a')*h := by rw [hs,ha]; ring
    _ = b*s*(b'*s'*a')*(a'*(h*c)) := by ring
    _ = b*s*a*(b'*s'*a')*d := by rw [← hd]; ring
    _ = 1 := by rw [hb,hb',ht]

lemma signed_dual_change (H : E r ≃L[ℝ] E r)
    (b b' : ℤˣ) (hb : b.val*b'.val*sign H = 1)
    (w w' : HR ℤ (punctured r) r)
    (hw : ∀ x, Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E r)) b x →
      ev ℤ (punctured r) r w x = 1)
    (hw' : ∀ x, Oriented ℤ (ContinuousLinearEquiv.refl ℝ (E r)) b' x →
      ev ℤ (punctured r) r w' x = 1) :
    w = relativePullback ℤ (induced H) r w' := by
  let B := ContinuousLinearEquiv.refl ℝ (E r)
  obtain ⟨x,⟨hx,hg⟩,_⟩ := generators ℤ r _ B b
  obtain ⟨y,⟨hy,_⟩,_⟩ := generators ℤ r _ B b'
  have he := action ℤ r _ _ B B H b b' x y hx hy
  rw [show (B.trans H).trans B.symm = H by ext; rfl,hb,one_smul] at he
  have h : Function.Bijective (ev ℤ (punctured r) r) :=
    FiniteSupport.eval_bijective ℤ r (modelManifold r) {0} (Set.finite_singleton _)
  apply h.1
  apply (FiniteSupport.generator_dual ℤ x hg).1
  dsimp only
  erw [eval_pull ℤ (induced H) r w' x,he,hw _ hx,hw' _ hy]

lemma fiber_change {p a a' : S} (ha : p ∈ (normalBundle N).baseSet a)
    (ha' : p ∈ (normalBundle N).baseSet a')
    (B B' : E r ≃L[ℝ] Euclidean (r+k-k))
    (g g' : HR ℤ (modelPair.{0} (r+k-k)) r)
    (h : relativePullback ℤ (upFrame B) r g =
      relativePullback ℤ (induced (normalChange N ha ha' B B')) r
        (relativePullback ℤ (upFrame B') r g')) :
    relativePullback ℤ (fiberCoordinates N a p ha) r g =
      relativePullback ℤ (fiberCoordinates N a' p ha') r g' := by
  let e := P202.ThomClass.fiberCoordinatesIso N a p ha
  let j := (upIso B) ≪≫ e.symm
  let H := normalChange N ha ha' B B'
  have h₁ : j.hom ≫ fiberCoordinates N a p ha = upFrame B := by
    change ((upIso B).hom ≫ e.inv) ≫ e.hom = (upIso B).hom
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have h₂ : j.hom ≫ fiberCoordinates N a' p ha' = induced H ≫ upFrame B' := by
    apply PairMap.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    apply ULift.ext
    let z : Fiber N p := ⟨⟨p,(fiberLinearCoordinates N a p ha).symm (B x)⟩,rfl⟩
    have he : j.hom.map x = z := by
      change (P202Specs.ThomClass.fiberChart N a p ha).symm (ULift.up (B x)) = z
      apply (P202Specs.ThomClass.fiberChart N a p ha).injective
      rw [Homeomorph.apply_symm_apply]
      exact ULift.ext ((fiberLinearCoordinates N a p ha).apply_symm_apply (B x)).symm
    change ((P202Specs.ThomClass.fiberChart N a' p ha') (j.hom.map x)).down = B' (H x)
    rw [he]
    exact (normalChange_apply N ha ha' B B' x).symm
  apply ((relativeCohomologyFunctor ℤ ℤ r).mapIso j.op).toLinearEquiv.injective
  change relativePullback ℤ j.hom r _ = relativePullback ℤ j.hom r _
  rw [pull_comp,pull_comp,h₁,h₂,← pull_comp]
  exact h

lemma fiber_unique (hi : IsSmoothMap T U i)
    (o : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth T))
    (O : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth U))
    {p : S} {z z' : HR ℤ (fiberPair N p) r}
    (hz : fiberSign ℤ N K o.val O.val p z)
    (hz' : fiberSign ℤ N K o.val O.val p z') : z = z' := by
  obtain ⟨a,ha,c,hc,hp,d,hd,hy,L,B,A,s,t,b,g,hL,_,hA,hs,ht,hb,rfl,hw⟩ := hz
  obtain ⟨a',ha',c',hc',hp',d',hd',hy',L',B',A',s',t',b',g',hL',_,hA',hs',ht',hb',rfl,hw'⟩ := hz'
  obtain ⟨C,hC,sc⟩ := change_chart T hc hc' hp hp' o hs hs'
  obtain ⟨D,hD,sd⟩ := change_chart U hd hd' hy hy' O ht ht'
  let H := normalChange N ha ha' B B'
  have eq : ∀ x : E r, ∀ y : E k, D (A ((joinLocal r k).map (x,y))) =
      A' ((joinLocal r k).map (H x,coord C y)) := by
    intro x y
    rw [hA,hA',map_add]
    have cy : frame k (coord C y) = chartDerivative c c' id p (frame k y) :=
      ((frame k).apply_symm_apply (C (frame k y))).trans (DFunLike.congr_fun hC _)
    rw [cy]
    exact congrArg₂ (· + ·)
      ((DFunLike.congr_fun hD _).trans
        (vertical_change N K ha ha' hd hd' hy hy' hL hL' B B' x))
      ((DFunLike.congr_fun hD _).trans
        (horizontal_change hd hd' hy hy' hi hc hc' hp hp' (frame k y)))
  have hsign := sign_cancel_blocks sc sd hb hb' (by unfold sign; split <;> simp)
    (det_blocks A A' D H C eq)
  exact fiber_change N ha ha' B B' g g' (signed_dual_change H b b' hsign _ _ hw hw')

/-! Once the frames are fixed locally, the determinant is continuous and
nonzero at the center. This permits gluing the pointwise generators. -/

lemma vertical_exists (hk : NormalCompatible N K) {a p : S}
    (ha : p ∈ (normalBundle N).baseSet a)
    {d : Chart (r+k) Y} (hd : d ∈ U.smoothStructure.val) (hy : i p ∈ d.source) :
    ∃ L : Euclidean (r+k-k) →L[ℝ] Euclidean (r+k),
      HasFDerivAt (fun v => (d (fiberImage N K a p ha v)).val) L 0 ∧
      ∀ v, (LinearMap.range (N.differential p)).mkQ
        ((N.ambientTangent.fiberCoordinates.equiv d hd (i p) hy).symm (L v)) =
          (fiberLinearCoordinates N a p ha).symm v := by
  obtain ⟨F,_,hF,_,he,_⟩ := P202.ThomClass.tubular_smoothRepresentatives N K p
  obtain ⟨L,hL,hl⟩ := P202.ThomClass.normalCompatible_fiber_derivative_in_charts
    N K hk F hF he p a ha d hd hy
  refine ⟨L,hL.congr_of_eventuallyEq ?_,hl⟩
  let z := fun v => (⟨p,(fiberLinearCoordinates N a p ha).symm v⟩ : NormalTotal N)
  have hz : z 0 = normalZero N p := by simp [z,normalZero]
  have hc : Continuous z := P202.ThomClass.continuous_fiberLinearCoordinates_symm N a p ha
  have h0 : z 0 ∈ K.domain := hz.symm ▸ K.zero_mem p
  filter_upwards [hc.continuousAt.preimage_mem_nhds (K.isOpen_domain.mem_nhds h0)] with v hv
  change (d (fiberImage N K a p ha v)).val = (d (F (z v))).val
  rw [he _ hv]
  exact congrArg (fun y => (d y).val)
    (dite_eq_left (show z v ∈ K.domain from hv) : fiberImage N K a p ha v = _)

section
variable (B : E r ≃L[ℝ] Euclidean (r+k-k))
  (F : Euclidean k × Euclidean (r+k-k) → Euclidean (r+k))

def arrange (k : ℕ) (B : E r ≃L[ℝ] Euclidean (r+k-k)) :
    E (r+k) →L[ℝ] Euclidean k × Euclidean (r+k-k) :=
  ((frame k).toContinuousLinearMap.prodMap B.toContinuousLinearMap).comp
    ((ContinuousLinearEquiv.prodComm ℝ (E r) (E k)).toContinuousLinearMap.comp (blocks r k))

def jac (x : Euclidean k × Euclidean (r+k-k)) :=
  ((frame (r+k)).symm.toContinuousLinearMap.comp
    ((fderiv ℝ F x).comp (arrange k B))).det

lemma jac_eq {x : Euclidean k × Euclidean (r+k-k)}
    {J : Euclidean k →L[ℝ] Euclidean (r+k)} {L : Euclidean (r+k-k) →L[ℝ] Euclidean (r+k)}
    (h : HasFDerivAt F (J.coprod L) x)
    (A : E (r+k) ≃L[ℝ] Euclidean (r+k))
    (ha : ∀ u : E r, ∀ v : E k, A ((joinLocal r k).map (u,v)) =
      L (B u) + J (frame k v)) :
    jac B F x = (LinearEquiv.det (A.trans (frame (r+k)).symm).toLinearEquiv).val := by
  have eq : (J.coprod L).comp (arrange k B) = A.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z
    have hz : (joinLocal r k).map (blocks r k z) = z := (splitFrame r k).symm_apply_apply z
    exact (add_comm _ _).trans ((ha _ _).symm.trans (congrArg A hz))
  rw [jac,h.fderiv,eq,LinearEquiv.coe_det]
  rfl

lemma jac_near {x : Euclidean k × Euclidean (r+k-k)}
    (hf : ContDiffAt ℝ 1 F x) (hx : jac B F x ≠ 0) :
    ∀ᶠ y in 𝓝 x, (0 < jac B F y ↔ 0 < jac B F x) := by
  have h : ContinuousAt (jac B F) x := by
    unfold jac
    apply ContinuousLinearMap.continuous_det.continuousAt.comp
    exact continuousAt_const.clm_comp ((hf.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const)
  rcases lt_or_gt_of_ne hx with hn|hp
  · filter_upwards [h.eventually (gt_mem_nhds hn)] with y hy
    exact iff_of_false (not_lt.mpr (le_of_lt hy)) hn.not_gt
  · filter_upwards [h.eventually (lt_mem_nhds hp)] with y hy
    exact iff_of_true hy hp
end

/-- A signed normal generator extends with constant coordinates. Work in
one fixed product chart for the tube, so the determinant varies continuously. -/
lemma local_fiber (hi : IsSmoothMap T U i) (hk : NormalCompatible N K)
    (o : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth T))
    (O : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth U))
    (p : S) {z : HR ℤ (fiberPair N p) r} (hz : fiberSign ℤ N K o.val O.val p z) :
    ∃ (a : S) (g : HR ℤ (modelPair.{0} (r+k-k)) r),
      ∀ᶠ q in 𝓝 p, ∃ h : q ∈ (normalBundle N).baseSet a,
        fiberSign ℤ N K o.val O.val q (relativePullback ℤ (fiberCoordinates N a q h) r g) := by
  obtain ⟨a,ha,c,hc,hp,d,hd,hy,L,B,A,s,t,b,g,hL,_,hA,hs,ht,hb,_,hw⟩ := hz
  obtain ⟨F,hF,he⟩ := expression N K p a ha c hc hp d hd hy
  have hdF := block_deriv N K p a ha c hp d L F hF he hL
  have e := jac_eq B F hdF A hA
  have hn := jac_near B F hF (e.symm ▸ (LinearEquiv.det
    (A.trans (frame (r+k)).symm).toLinearEquiv).ne_zero)
  have hc' : Tendsto (fun q => ((c q).val,(0 : Euclidean (r+k-k)))) (𝓝 p)
      (𝓝 ((c p).val,0)) :=
    (continuous_subtype_val.continuousAt.comp (c.continuousAt hp)).tendsto.prodMk_nhds
      tendsto_const_nhds
  have hl : Tendsto (fun q => (q,(0 : Euclidean (r+k-k)))) (𝓝 p) (𝓝 (p,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨a,g,?_⟩
  filter_upwards [chart_near _ o c ⟨p,hp⟩ s hs,
    (hi p).1.tendsto.eventually (chart_near _ O d ⟨i p,hy⟩ t ht),
    hl.eventually he.eventually_nhds,hc'.eventually (hF.eventually (by simp)),
    hc'.eventually hn] with q hq hq' hnear hdiff hsign
  obtain ⟨hp',hs'⟩ := hq
  obtain ⟨hy',ht'⟩ := hq'
  have ha' : q ∈ (normalBundle N).baseSet a := hnear.self_of_nhds.1
  obtain ⟨L',hL',hl'⟩ := vertical_exists N K hk ha' hd hy'
  obtain ⟨A',hA'⟩ := block_frame N q a ha' c hc hp' d L' B hi hd hy' hl'
  have e' := jac_eq B F (block_deriv N K q a ha' c hp' d L' F hdiff hnear hL') A' hA'
  refine ⟨ha',a,ha',c,hc,hp',d,hd,hy',L',B,A',s,t,b,g,hL',hl',hA',hs',ht',?_,rfl,hw⟩
  unfold sign at hb ⊢
  rw [← e',if_congr hsign rfl rfl,e]
  exact hb

theorem integral : integralType := by
  intro r k S Y _ _ _ _ T U i hi N K hk o O
  choose z hg hs using integralFibers N K hi hk o O
  refine ⟨⟨z,hg,?_⟩,hs⟩
  intro p
  obtain ⟨a,g,hl⟩ := local_fiber N K hi.1 hk o O p (hs p)
  obtain ⟨V,hV,ho,hp⟩ := eventually_nhds_iff.mp hl
  refine ⟨a,V,ho,hp,fun q hq => (hV q hq).choose,g,?_⟩
  intro q hq
  exact fiber_unique N K hi.1 o O (hV q hq).choose_spec (hs q)
end JointTopology.SubmanifoldDual
