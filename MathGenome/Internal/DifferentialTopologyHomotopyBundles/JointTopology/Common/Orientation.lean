import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Orientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DChartSign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DetOrientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactOrientation
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory Filter Topology HomologicalComplex
open P202Specs.LocalOrientation P202Specs.CompactOrientation
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open JointTopology.DiskSpec JointTopology.LinearSignSpec JointTopology.ChartSignSpec
open JointTopology.OrientationSpec P202.LocalOrientation
namespace JointTopology.Orientation
universe u v w

theorem compact : compactType.{u,w} := P202.CompactOrientation.compactClass
theorem ordinary : ordinaryType.{u,w} := P202.CompactOrientation.ordinaryFundamentalClass
theorem detection : detectionType.{u,w} := P202.CompactOrientation.localDetection
theorem modTwo : modTwoType.{w} := modTwoOrientation
theorem «local» : localType.{u,w} := localHomology

theorem top : topType.{u,w} := by
  intro R _ n M _ A o _ _ g hg
  let L := absoluteToSupported R M n
  have hL := (ordinary R n M A o isCompact_univ).1
  let r (x : M) := restrictPoint R (Set.mem_univ x) n
  let x := Classical.arbitrary M
  constructor
  · intro a b he
    apply (o.property.1 x).1
    have h := congrArg (fun z => r x (L z)) he
    change r x (L (a • g)) = r x (L (b • g)) at h
    simp only [map_smul, show r x (L g) = o.val x from hg x _] at h
    exact h
  intro z
  choose a ha using fun y => (o.property.1 y).2 (r y (L z))
  have hc : IsLocallyConstant a := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro y
    obtain ⟨B,hy,b,_,hb⟩ := o.property.2 y
    have h : supportLinear R (Set.subset_univ B.closed) n (L z) = a y • b := by
      apply ((ballRestriction R n M A B).2 y hy).1
      rw [restrictPoint_supportLinear,map_smul,hb y hy]
      exact (ha y).symm
    filter_upwards [(ball_interior_open B).mem_nhds hy] with t ht
    apply (o.property.1 t).1
    have e := congrArg (restrictPoint R (B.interior_subset_closed ht) n) h
    rw [restrictPoint_supportLinear,map_smul,hb t ht] at e
    exact (ha t).trans e
  refine ⟨a x,hL.1 ?_⟩
  apply detection R n M A Set.univ isCompact_univ
  funext y
  change r y.val (L (a x • g)) = r y.val (L z)
  rw [map_smul,map_smul,show r y.val (L g) = o.val y.val from hg _ _,
    hc.apply_eq_of_preconnectedSpace x y.val]
  exact ha _

theorem degree : degreeType.{u,w} := by
  intro R _ n X Y _ _ A B o p _ _ _ f
  obtain ⟨x,hx,ux⟩ := (ordinary R n X A o isCompact_univ).2
  obtain ⟨y,hy,uy⟩ := (ordinary R n Y B p isCompact_univ).2
  have gen := top R n Y B p y hy
  obtain ⟨d,hd⟩ := gen.2 ((homologyFunctor R R n).map (TopCat.ofHom f) x)
  refine ⟨d, ?_, fun e he => gen.1 ((he x y hx hy).symm.trans hd.symm)⟩
  intro a b ha hb
  rw [ux a ha,uy b hb]
  exact hd.symm

open DiskProduct
open private coeff coeff_single supported act decompose modBd mod_rep mod_support mod_boundary
  of_rel_zero rel_supported represents_unique from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
section Change
variable {R : Type u} [CommRing R] {T : Type v} [CommRing T] (φ : R →+* T)
  {P Q : Pair.{0}} {n : ℕ}

private lemma change_bd (X : TopCat.{0}) (n : ℕ) (a : Chains R X (n+1)) :
    coeff φ _ (P202Specs.SingularChains.boundary R R X n a) =
      P202Specs.SingularChains.boundary T T X n (coeff φ _ a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s r => simp only [P202.SingularChains.boundary_single,map_sum,map_zsmul,coeff_single]

private lemma change_support {a : Chains R P.space n} (h : supported R P a) :
    supported T P (coeff φ _ a) := by
  obtain ⟨b,rfl⟩ := h
  refine ⟨coeff φ _ b,?_⟩
  let Q : Pair := ⟨P.sub,∅⟩
  let f : Q ⟶ P := ⟨P.inclusion,fun _ h => h.elim⟩
  exact (change_push φ Q P f n b).symm

private lemma change_same {a b : Chains R P.space n} (h : Same R P a b)
    {y : relativeHomology T T P n} (hb : Represents T P (change R φ b) y) :
    Represents T P (change R φ a) y := by
  obtain ⟨z,w,hw,he⟩ := decompose R h
  rw [mod_rep] at hb ⊢
  rw [hb]
  symm
  apply sub_eq_zero.mp
  change modBd T P n (coeff φ _ a) - modBd T P n (coeff φ _ b) = 0
  rw [← map_sub, ← map_sub, he,map_add,change_bd,map_add,mod_boundary,
    mod_support T P (change_support φ hw),add_zero]

private lemma change_cycle {a : Chains R P.space n} {x : relativeHomology R R P n}
    (ha : Represents R P a x) : ∃ y, Represents T P (change R φ a) y := by
  suffices hz : (P202Specs.RelativeSingularChains.ordinary T T P).d n ((n : ℤ)-1)
      (rel T P (change R φ a)) = 0 from ⟨_,hz,rfl⟩
  obtain ⟨h,_⟩ := ha
  cases n with
  | zero =>
    have e := (projection (ordinaryFunctor T T) P).comm 0 (-1)
    erw [P202.SingularChains.ordinary_boundary_zero T T P.space (-1), Limits.zero_comp] at e
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e)
      ((ordinaryNonnegativeIso T T P.space 0).inv (change R φ a))
  | succ n =>
    rw [show ((n+1 : ℕ) : ℤ)-1 = (n : ℤ) by omega,rel_boundary] at h ⊢
    have e := change_support φ (of_rel_zero R P _ h)
    rw [change_bd] at e
    exact rel_supported T P e

private lemma representative (x : relativeHomology R R P n) :
    ∃ a : Chains R P.space n, Represents R P a x := by
  obtain ⟨z,hz,hx⟩ := P202.MayerVietoris.classOf_surjective.{u,0}
    (P202Specs.RelativeSingularChains.ordinary R R P) n x
  obtain ⟨c,hc⟩ := (P202.RelativeSingularChains.ordinary_short_exact R R P n).surjective_g z
  let a : Chains R P.space n := (ordinaryNonnegativeIso R R P.space n).hom c
  have e : rel R P a = z := by
    unfold rel a
    rw [← ModuleCat.comp_apply,Iso.hom_inv_id]
    exact hc
  refine ⟨a,?_⟩
  unfold Represents
  rw [e]
  exact ⟨hz,hx⟩
end Change

open SmoothManifolds.ModelData
section Charts
variable {n : ℕ} {M : Type} [TopologicalSpace M] (c : Chart n M) (x : c.source)

def shift (z : Euclidean n) : Coordinate n := ⟨z + (c x.val).val, Set.mem_univ _⟩

def domain : Patch (Euclidean n) where
  carrier := shift c x ⁻¹' c.target
  isOpen := c.open_target.preimage ((continuous_id.add continuous_const).subtype_mk _)
  origin := by
    have e : shift c x 0 = c x.val := Subtype.ext (zero_add _)
    exact show shift c x 0 ∈ c.target from e.symm ▸ c.map_source x.property

private lemma shift_sub (y : c.source) :
    shift c x ((c y.val).val - (c x.val).val) = c y.val :=
  Subtype.ext (sub_add_cancel _ _)

private lemma mem_shift (z : (domain c x).cut.excised.space) :
    shift c x z.val ∈ c.target := not_not.mp z.property

def chartIso : chartLocalPair c x ≅ (domain c x).cut.excised where
  hom := {
    map := TopCat.ofHom ⟨fun y : c.source => ⟨(c y.val).val - (c x.val).val,
      not_not.mpr (show shift c x _ ∈ c.target by rw [shift_sub c x y]; exact c.map_source y.property)⟩,
      (centered c x).map.hom.continuous.subtype_mk _⟩
    mapsTo := fun _ h => (centered c x).mapsTo h }
  inv := {
    map := TopCat.ofHom ⟨fun z => ⟨c.symm (shift c x z.val),c.map_target (mem_shift c x z)⟩,
      (c.continuousOn_symm.comp_continuous
        ((continuous_subtype_val.add continuous_const).subtype_mk _) (mem_shift c x)).subtype_mk _⟩
    mapsTo := by
      intro z h e
      change c.symm (shift c x z.val) = x.val at e
      have he := c.right_inv (mem_shift c x z)
      rw [e] at he
      exact h (add_left_cancel (a := (c x.val).val) (by
        rw [add_comm,add_zero]
        exact congrArg Subtype.val he.symm)) }
  hom_inv_id := by
    apply PairMap.ext
    ext y
    apply Subtype.ext
    change c.symm (shift c x ((c y.val).val - (c x.val).val)) = y.val
    rw [shift_sub c x y,c.left_inv y.property]
  inv_hom_id := by
    apply PairMap.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change (c (c.symm (shift c x z.val))).val - (c x.val).val = z.val
    rw [c.right_inv (mem_shift c x z)]
    exact add_sub_cancel_right _ _

lemma centered_iso (R : Type u) [CommRing R] :
    IsIso ((relativeHomologyFunctor R R n).map (centered c x)) := by
  have e : centered c x = (chartIso c x).hom ≫ (domain c x).cut.inclusion :=
    PairMap.ext _ _ rfl
  have := excision_integer R (domain c x).cut n
  rw [e,Functor.map_comp]
  infer_instance
end Charts

theorem coefficients : coefficientsType.{u,v} := by
  intro R _ T _ φ n M _ S s o p ho hp K hK g h hg hh a ha
  obtain ⟨y,hy⟩ := change_cycle φ ha
  suffices y = h by rwa [← this]
  apply detection T n M (forgetSmooth S) K hK
  funext x
  change restrictPoint T x.property n y = restrictPoint T x.property n h
  rw [hh]
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x.val
  let t : c.source := ⟨x.val,hx⟩
  obtain ⟨b,hb,ob⟩ := ho c hc t
  obtain ⟨d,hd,od⟩ := hp c hc t
  obtain ⟨l,hl⟩ := representative (P := chartLocalPair c t) (n := n) b
  obtain ⟨m,hm⟩ := change_cycle φ hl
  obtain ⟨f,hf⟩ := radial n
  have e : m = d := by
    have := centered_iso c t T
    apply (ModuleCat.mono_iff_injective ((relativeHomologyFunctor T T n).map (centered c t))).mp inferInstance
    have h1 := represents_push R (centered c t) hl
    have h2 := represents_push T (centered c t) hm
    rw [← change_push] at h2
    have h3 := change_same φ (P := localPair (Euclidean n) 0)
      (a := orientedChain R (frame n) (unitSign (s.sign c hc t)) f)
      ⟨_,ob f hf,h1⟩ h2
    rw [DLinearSign.extension R T φ n _ _ _ _] at h3
    exact represents_unique T h3 (od f hf) rfl
  subst m
  have h1 := represents_push R (chartInclusion c t) hl
  have h2 := represents_push T (chartInclusion c t) hm
  rw [hb] at h1
  rw [← change_push,hd] at h2
  have h3 := represents_push R (pointMap x.property) ha
  have h4 := represents_push T (pointMap x.property) hy
  change Represents R _ _ (restrictPoint R x.property n g) at h3
  rw [hg] at h3
  rw [← change_push] at h4
  exact represents_unique T h4 (change_same φ ⟨_,h3,h1⟩ h2) rfl

open SmoothManifolds.OrientationData
section Transition
variable {n : ℕ} {M : Type} [TopologicalSpace M] {S : JointTopology.Manifold n .euclidean M}
  (s : SignedCharts S)
private lemma sign_cancel (a b : Bool) (A : Euclidean n ≃L[ℝ] Euclidean n)
    (h : signValue b = signValue a * SignType.sign (LinearMap.det A.toLinearEquiv.toLinearMap)) :
    (unitSign a).val * (unitSign b).val *
      LinearSignSpec.sign (((frame n).trans A).trans (frame n).symm) = 1 := by
  unfold LinearSignSpec.sign
  rw [show LinearEquiv.det (((frame n).trans A).trans (frame n).symm).toLinearEquiv =
    LinearEquiv.det A.toLinearEquiv from LinearEquiv.det_conj _ (frame n).toLinearEquiv.symm,
    LinearEquiv.coe_det]
  have hn : LinearMap.det A.toLinearEquiv.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  rcases lt_or_gt_of_ne hn with hδ|hδ
  · cases a <;> cases b <;> simp [signValue,unitSign,sign_neg hδ,hδ.not_gt] at h ⊢ <;> linarith
  · cases a <;> cases b <;> simp [signValue,unitSign,sign_pos hδ,hδ] at h ⊢ <;> linarith

def inverseChart (c : Chart n M) (x : c.source) :
    (domain c x).cut.excised ⟶ localPair M x.val :=
  (chartIso c x).inv ≫ chartInclusion c x

include s in
lemma overlap (c d : Chart n M) (hc : c ∈ S.smoothStructure.val)
    (hd : d ∈ S.smoothStructure.val) (x : M) (hx : x ∈ c.source) (hy : x ∈ d.source) :
    let a : c.source := ⟨x,hx⟩
    let b : d.source := ⟨x,hy⟩
    ∃ (f : Euclidean n → Euclidean n) (A : Euclidean n ≃L[ℝ] Euclidean n), Germ f A ∧
      (∀ᶠ z in 𝓝 (0 : Euclidean n), ∀ u : (domain c a).cut.excised.space, u.val = z →
        ∀ v : (domain d b).cut.excised.space, v.val = f z →
        (inverseChart c a).map u = (inverseChart d b).map v) ∧
      (unitSign (s.sign c hc a)).val * (unitSign (s.sign d hd b)).val *
        LinearSignSpec.sign (((frame n).trans A).trans (frame n).symm) = 1 := by
  intro a b
  let e := c.symm.trans d
  have hm : c x ∈ e.source := ⟨c.map_source hx, by simpa [c.left_inv hx] using hy⟩
  obtain ⟨U,hU,hu,F,hF,hagree⟩ :=
    (S.smoothStructure.property.1.2 c hc d hd).1 (c x) hm
  have eq : (fun q => F (c q).val) =ᶠ[𝓝 x] (fun q => (d q).val) := by
    have ht := continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
    filter_upwards [c.open_source.mem_nhds hx,d.open_source.mem_nhds hy,
      ht.preimage_mem_nhds (hU.mem_nhds hu)] with q hq hq' hqu
    have he : c q ∈ e.source := ⟨c.map_source hq, by simpa [c.left_inv hq] using hq'⟩
    exact (hagree _ he hqu).trans (by simp [c.left_inv hq])
  obtain ⟨K⟩ := SmoothManifolds.TangentBundle.fiberCoordinates_exists S
  let p : ↥(c.source ∩ d.source) := ⟨x,hx,hy⟩
  have hj := DetOrientation.transition_jacobian S K c d hc hd p U F hU hu hF eq
  have hdet : IsUnit (fderiv ℝ F (c x).val).toLinearMap.det := by
    rw [← show transitionDeterminant K c d hc hd p = _ from hj]
    unfold transitionDeterminant
    rw [← LinearEquiv.coe_det]
    exact Units.isUnit _
  let A := (LinearMap.equivOfIsUnitDet hdet).toContinuousLinearEquiv
  have hA : A.toLinearEquiv.toLinearMap = (fderiv ℝ F (c x).val).toLinearMap := LinearMap.coe_equivOfIsUnitDet hdet
  have hAc : A.toContinuousLinearMap = fderiv ℝ F (c x).val := ContinuousLinearMap.ext fun y => DFunLike.congr_fun hA y
  let f := fun z : Euclidean n => F (z + (c x).val) - (d x).val
  refine ⟨f,A,?_,?_,sign_cancel _ _ A ?_⟩
  · have h0 : ContDiffAt ℝ 1 F (0 + (c x).val) := by
      rw [zero_add]
      exact (hF.contDiffAt (hU.mem_nhds hu)).of_le (by simp)
    refine ⟨by simp [f,eq.eq_of_nhds],(h0.comp 0 (contDiffAt_id.add contDiffAt_const)).sub
      contDiffAt_const,?_⟩
    have h := ((h0.differentiableAt one_ne_zero).hasFDerivAt.comp (0 : Euclidean n)
      ((hasFDerivAt_id _).add_const (c x).val)).sub_const (d x).val
    rw [hAc]
    simp only [zero_add,ContinuousLinearMap.comp_id] at h
    exact h
  · have ht : Continuous (shift c a) :=
      (continuous_id.add continuous_const).subtype_mk _
    have h0 : shift c a 0 = c x := Subtype.ext (zero_add _)
    filter_upwards [ht.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (h0.symm ▸ hm)),
      (continuous_subtype_val.comp ht).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (by rw [Function.comp_apply,h0]; exact hu))] with z hz hz' u eu v ev
    change c.symm (shift c a u.val) = d.symm (shift d b v.val)
    have he : shift d b (f z) = d (c.symm (shift c a z)) :=
      Subtype.ext ((sub_add_cancel _ _).trans (hagree _ hz hz'))
    rw [eu,ev,he]
    exact (d.left_inv hz.2).symm
  · have hs := s.compatible K c d hc hd p
    rw [hj] at hs
    rw [hA]
    exact hs

variable (R : Type u) [CommRing R]

private lemma lift_chart (c : Chart n M) (hc : c ∈ S.smoothStructure.val) (x : c.source) :
    ∃ z : relativeHomology R R (chartLocalPair c x) n,
      Oriented R (frame n) (unitSign (s.sign c hc x))
        ((relativeHomologyFunctor R R n).map (centered c x) z) ∧ IsGenerator R z := by
  obtain ⟨g,⟨hg,gen⟩,_⟩ := DLinearSign.generators R n _ (frame n) (unitSign (s.sign c hc x))
  let f := (relativeHomologyFunctor R R n).map (centered c x)
  have : IsIso f := centered_iso c x R
  have sur := (ModuleCat.epi_iff_surjective f).mp inferInstance
  obtain ⟨z,hz⟩ := sur g
  let e := LinearEquiv.ofBijective f.hom ⟨(ModuleCat.mono_iff_injective f).mp inferInstance,sur⟩
  refine ⟨z,?_,(generator_map_iff R e z).mp ?_⟩
  · exact hz.symm ▸ hg
  · change IsGenerator R (f z)
    rwa [hz]

private lemma compare_chart (c d : Chart n M) (hc : c ∈ S.smoothStructure.val)
    (hd : d ∈ S.smoothStructure.val) (x : M) (hx : x ∈ c.source) (hy : x ∈ d.source)
    (a : relativeHomology R R (chartLocalPair c ⟨x,hx⟩) n)
    (b : relativeHomology R R (chartLocalPair d ⟨x,hy⟩) n) :
    let F := relativeHomologyFunctor R R n
    Oriented R (frame n) (unitSign (s.sign c hc ⟨x,hx⟩)) (F.map (centered c ⟨x,hx⟩) a) →
    Oriented R (frame n) (unitSign (s.sign d hd ⟨x,hy⟩)) (F.map (centered d ⟨x,hy⟩) b) →
    F.map (chartInclusion c ⟨x,hx⟩) a = F.map (chartInclusion d ⟨x,hy⟩) b := by
  intro F ha hb
  obtain ⟨f,A,hf,hp,hs⟩ := overlap s c d hc hd x hx hy
  let u : c.source := ⟨x,hx⟩
  let v : d.source := ⟨x,hy⟩
  have ht := DChartSign.transition R n _ _ f A hf (domain c u) (domain d v) M x
    (inverseChart c u) (inverseChart d v) hp (frame n) (frame n)
    (unitSign (s.sign c hc u)) (unitSign (s.sign d hd v))
    (F.map (chartIso c u).hom a) (F.map (chartIso d v).hom b)
  have e := (ht (by rw [← ModuleCat.comp_apply,← Functor.map_comp]; exact ha)
    (by rw [← ModuleCat.comp_apply,← Functor.map_comp]; exact hb)).1
  rw [hs,one_smul,← ModuleCat.comp_apply,← ModuleCat.comp_apply,
    ← Functor.map_comp,← Functor.map_comp] at e
  simp only [inverseChart,Iso.hom_inv_id_assoc] at e
  exact e

lemma signed_choice : ∃ o : LocalChoice R n M, Matches R s o ∧ ∀ x, IsGenerator R (o x) := by
  choose c hc hx using S.smoothStructure.property.1.1
  let u (x : M) : (c x).source := ⟨x,hx x⟩
  choose z hz gen using fun x => lift_chart s R (c x) (hc x) (u x)
  let F := relativeHomologyFunctor R R n
  refine ⟨fun x => F.map (chartInclusion (c x) (u x)) (z x),?_,?_⟩
  · intro d hd y
    obtain ⟨b,hb,_⟩ := lift_chart s R d hd y
    exact ⟨b,compare_chart s R d (c y.val) hd (hc y.val) y.val y.property
      (hx y.val) b (z y.val) hb (hz y.val),hb⟩
  · intro x
    let f := F.map (chartInclusion (c x) (u x))
    have : IsIso f := chartExcision R n M (forgetSmooth S) (c x) (u x) n
    let e := LinearEquiv.ofBijective f.hom
      ⟨(ModuleCat.mono_iff_injective f).mp inferInstance,
        (ModuleCat.epi_iff_surjective f).mp inferInstance⟩
    exact (generator_map_iff R e _).mpr (gen x)
end Transition

section Ball
variable {n : ℕ} {M : Type} [TopologicalSpace M]
  {A : P202Specs.LocalOrientation.Manifold n M} (B : CoordinateBall A)

def onBall (x : M) (hx : x ∈ B.interior) :
    supportedPair B.chart.source (Subtype.val ⁻¹' B.closed) ⟶
    chartLocalPair B.chart ⟨x,hx.1⟩ where
  map := 𝟙 _
  mapsTo := by
    intro y hy e
    change y.val = x at e
    exact hy (show y.val ∈ B.closed from e.symm ▸ B.interior_subset_closed hx)

def ballHomotopy (x y : M) (hx : x ∈ B.interior) (hy : y ∈ B.interior) :
    P202Specs.PrismHomotopy.PairHomotopy
      (onBall B x hx ≫ centered B.chart ⟨x,hx.1⟩)
      (onBall B y hy ≫ centered B.chart ⟨y,hy.1⟩) where
  homotopy := {
    toFun := fun z => (B.chart z.2.val).val -
      ((1 - (z.1 : ℝ)) • (B.chart x).val + (z.1 : ℝ) • (B.chart y).val)
    continuous_toFun := by
      change Continuous (fun z : unitInterval × B.chart.source => (B.chart z.2.val).val -
        ((1 - (z.1 : ℝ)) • (B.chart x).val + (z.1 : ℝ) • (B.chart y).val))
      have h : Continuous (fun z : B.chart.source => (B.chart z.val).val) :=
        continuous_subtype_val.comp B.chart.continuousOn.domRestrict
      apply (h.comp continuous_snd).sub
      fun_prop
    map_zero_left := by
      intro z
      change (B.chart z.val).val - ((1 - (0 : ℝ)) • (B.chart x).val + (0 : ℝ) • (B.chart y).val) = _
      simp
      rfl
    map_one_left := by
      intro z
      change (B.chart z.val).val - ((1 - (1 : ℝ)) • (B.chart x).val + (1 : ℝ) • (B.chart y).val) = _
      simp
      rfl }
  preserves := by
    intro t z e
    change (B.chart z.val.val).val - ((1 - (t : ℝ)) • (B.chart x).val +
      (t : ℝ) • (B.chart y).val) = 0 at e
    apply z.property
    refine ⟨z.val.property,?_⟩
    change (B.chart z.val.val).val ∈ Metric.closedBall B.center.val B.radius
    rw [sub_eq_zero.mp e]
    exact convex_closedBall B.center.val B.radius
      (show (B.chart x).val ∈ Metric.closedBall B.center.val B.radius from (B.interior_subset_closed hx).2)
      (show (B.chart y).val ∈ Metric.closedBall B.center.val B.radius from (B.interior_subset_closed hy).2)
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

variable {S : JointTopology.Manifold n .euclidean M} (s : SignedCharts S)
  (R : Type u) [CommRing R]

lemma ball_values (hc : B.chart ∈ S.smoothStructure.val)
    (o : LocalChoice R n M) (ho : Matches R s o) (x : M) (hx : x ∈ B.interior)
    (g : SupportedGroup R M B.closed n)
    (hg : restrictPoint R (B.interior_subset_closed hx) n g = o x)
    (y : M) (hy : y ∈ B.interior) :
    restrictPoint R (B.interior_subset_closed hy) n g = o y := by
  let F := relativeHomologyFunctor R R n
  let i := openSupportInclusion B.chart.source B.closed
  have : IsIso (F.map i) := openSupportInclusion_isIso R B.chart.source
    B.chart.open_source B.closed (ball_closed_closed B) (fun _ h => h.1) n
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (F.map i)).mp inferInstance g
  let t (p : B.interior) : B.chart.source := ⟨p.val,p.property.1⟩
  have hsq (p : B.interior) :
      F.map (chartInclusion B.chart (t p)) (F.map (onBall B p.val p.property) z) =
      restrictPoint R (B.interior_subset_closed p.property) n g := by
    have eq : onBall B p.val p.property ≫ chartInclusion B.chart (t p) =
        i ≫ pointMap (B.interior_subset_closed p.property) := PairMap.ext _ _ rfl
    rw [← ModuleCat.comp_apply,← Functor.map_comp,eq,Functor.map_comp,ModuleCat.comp_apply,hz]
    rfl
  let a : B.interior := ⟨x,hx⟩
  let b : B.interior := ⟨y,hy⟩
  obtain ⟨u,hu,ou⟩ := ho B.chart hc (t a)
  obtain ⟨v,hv,ov⟩ := ho B.chart hc (t b)
  have eu : F.map (onBall B x hx) z = u := by
    have : IsIso (F.map (chartInclusion B.chart (t a))) := chartExcision R n M A _ _ n
    apply (ModuleCat.mono_iff_injective (F.map (chartInclusion B.chart (t a)))).mp inferInstance
    exact (hsq a).trans (hg.trans hu.symm)
  have hs : s.sign B.chart hc (t a) = s.sign B.chart hc (t b) := by
    let := Subtype.preconnectedSpace (P202.CompactOrientation.ball_interior_isPreconnected A B)
    have ht : Continuous t := continuous_subtype_val.subtype_mk _
    exact ((s.locallyConstant B.chart hc).comp_continuous ht).apply_eq_of_preconnectedSpace a b
  rw [hs] at ou
  have ev : F.map (onBall B y hy) z = v := by
    have : IsIso (F.map (centered B.chart (t b))) := centered_iso _ _ R
    apply (ModuleCat.mono_iff_injective (F.map (centered B.chart (t b)))).mp inferInstance
    have ht := (P202.PrismHomotopy.relativeHomology R R (ballHomotopy B x y hx hy) n).1
    rw [Functor.map_comp,Functor.map_comp] at ht
    have eq : F.map (centered B.chart (t b)) (F.map (onBall B y hy) z) =
        F.map (centered B.chart (t a)) (F.map (onBall B x hx) z) :=
      congrArg (fun f => f z) ht.symm
    rw [eq,eu]
    exact (DLinearSign.oriented_eq R _ _ ou).trans (DLinearSign.oriented_eq R _ _ ov).symm
  exact (hsq b).symm.trans ((congrArg (fun w => F.map (chartInclusion B.chart (t b)) w) ev).trans hv)
end Ball

theorem conversion : conversionType.{u} := by
  intro R _ n M _ S r
  obtain ⟨s,hs,_⟩ := (DetOrientation.signed_charts S r.val).mp r.property
  obtain ⟨o,ho,hg⟩ := signed_choice s R
  refine ⟨s,hs,⟨o,?_⟩,ho⟩
  let A : P202Specs.LocalOrientation.Manifold n M :=
    { S.topologicalManifold with atlas := S.smoothStructure.val
                                 covers := S.smoothStructure.property.1.1 }
  apply (atlasIndependence R n M A (forgetSmooth S) o).mp
  refine ⟨hg,?_⟩
  intro x
  obtain ⟨B,hx,_⟩ := coordinateBall_basis A x isOpen_univ (Set.mem_univ x)
  let e := LinearEquiv.ofBijective (restrictPoint R (B.interior_subset_closed hx) n)
    ((ballRestriction R n M A B).2 x hx)
  obtain ⟨g,h⟩ := e.surjective (o x)
  refine ⟨B,hx,g,(generator_map_iff R e g).mp ?_,ball_values B s R B.chart_mem o ho x hx g h⟩
  rw [h]
  exact hg x

end JointTopology.Orientation
