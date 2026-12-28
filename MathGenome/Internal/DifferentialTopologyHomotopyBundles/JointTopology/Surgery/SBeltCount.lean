import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Transverse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SBeltCount
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCocoreReadout
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_2
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace JointTopology.BeltCount
open CategoryTheory Topology Set HandleData SurgeryData DiskCopies DiskSpec Filter
open Surgery.SDeckAction.Spec P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open LocalDegree ChartSignSpec
open private JointTopology.LayerLift.diskCompact from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerLift

theorem face : faceType := by
  intro d k q L M W Y F G f ms batch
  induction batch with
  | start => simp
  | @add X N H f ms prev Y M G a b step tr apart loc ih =>
    rintro m hm z hz ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := step.endMap.quotientMap.surjective y
    rcases List.mem_cons.mp hm with rfl|hm
    · cases w with
      | inl v =>
        obtain ⟨t,_,ht⟩ := (step.glue.meet _ z).mp ((step.oldEnd v).symm.trans hy)
        change z.1.val = 0 at hz
        rw [← ht] at hz
        have h := t.1.property
        change t.1.val = 0 at hz
        simp [hz] at h
      | inr v =>
        have h := step.glue.blockEmb.injective ((step.newEnd v).symm.trans hy)
        exact ⟨hz, h ▸ (show free v ∈ freeFace k q from v.1.property)⟩
    obtain ⟨m,hm0,rfl⟩ := List.mem_map.mp hm
    apply ih m hm0 z hz
    cases w with
    | inl v => exact ⟨v.val,step.glue.oldEmb.injective ((step.oldEnd v).symm.trans hy)⟩
    | inr v =>
      obtain ⟨t,ht,_⟩ := (step.glue.meet (m.2 z) (free v)).mp (hy.symm.trans (step.newEnd v))
      exact ⟨b.a t,ht⟩

theorem regular : regularType := by
  intro X _ _ k P hc f a h
  have invs (x : P) : ∃ A : E k ≃L[ℝ] E k, Germ (f ∘ (a x).e) A ∧
      ∃ e : OpenPartialHomeomorph (E k) (E k), 0 ∈ e.source ∧ ⇑e = f ∘ (a x).e := by
    obtain ⟨hx,hd,hs⟩ := h x
    let D := (fderiv ℝ (f ∘ (a x).e) 0).toLinearMap
    have bij : Function.Bijective D :=
      ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
    let A := (LinearEquiv.ofBijective D bij).toContinuousLinearEquiv
    have der : HasFDerivAt (f ∘ (a x).e) A.toContinuousLinearMap 0 :=
      (hd.differentiableAt one_ne_zero).hasFDerivAt
    exact ⟨A,⟨by rw [Function.comp_apply,(a x).center,hx],hd,der⟩,
      hd.toOpenPartialHomeomorph _ der one_ne_zero,
      hd.mem_toOpenPartialHomeomorph_source der one_ne_zero,rfl⟩
  refine ⟨hc.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_),invs⟩
  intro y hy
  let x : P := ⟨y,hy⟩
  obtain ⟨_,hg,e,h0,he⟩ := invs x
  let U := (a x).e.source ∩ e.source
  refine ⟨(a x).e '' U, ((a x).e.isOpen_image_iff_of_subset_source inter_subset_left).mpr
    ((a x).e.open_source.inter e.open_source),?_⟩
  apply Subset.antisymm
  · rintro _ ⟨⟨z,hz,rfl⟩,hP⟩
    have ez : z = 0 := e.injOn hz.2 h0 (by rw [he,hg.1]; exact (h ⟨_,hP⟩).1)
    rw [ez]
    exact (a x).center
  · exact singleton_subset_iff.mpr ⟨⟨0,⟨(a x).mem,h0⟩,(a x).center⟩,hy⟩

lemma closedBelt (k q : ℕ) : IsClosed (belt k q) :=
  (isClosed_eq continuous_fst.subtype_val continuous_const).inter
    (isClosed_eq continuous_snd.subtype_val.norm continuous_const)

theorem sheets : sheetsType := by
  classical
  intro B D X _ _ _ _ _ _ p hp k q b hb l hl pl c hc P f hf a ha
  let := JointTopology.LayerLift.diskCompact k
  let := JointTopology.LayerLift.diskCompact q
  have cl : IsClosed P := ((closedBelt k q).isCompact.image hb.continuous).isClosed.preimage
    ((P202.Topology.covering_to_library hp.1).continuous.comp hc)
  have fin := (regular P cl f a (fun x => ⟨by
    obtain ⟨z,hz,e⟩ := x.property
    exact (hf _ z e.symm).trans hz.1,ha x⟩)).1
  have lift := ((LayerLift.copies hp hb).2 l hl pl).2.2.1
  have down (g : deckGroup p) z : p ((g.val ∘ l) z) = b z :=
    (g.property _).trans (congrFun pl z)
  have uniq (x : P) : ∃! g : deckGroup p, c x.val ∈ (g.val ∘ l) '' belt k q := by
    obtain ⟨z,hz,e⟩ := x.property
    obtain ⟨g,⟨w,hw⟩,hu⟩ := lift (c x.val) ⟨z,e⟩
    have eq := hb.injective (((down g w).symm.trans (congrArg p hw)).trans e.symm)
    exact ⟨g,⟨w,eq.symm ▸ hz,hw⟩,fun j ⟨v,_,hv⟩ => hu j ⟨v,hv⟩⟩
  refine ⟨fin,uniq,?_⟩
  let := fin.fintype
  apply (finite_range (fun x : P => (x.val,(uniq x).choose))).subset
  rintro ⟨y,g⟩ ⟨z,hz,e⟩
  let x : P := ⟨y,z,hz,(down g z).symm.trans (congrArg p e)⟩
  exact ⟨x,Prod.ext rfl ((uniq x).choose_spec.2 g ⟨z,hz,e⟩).symm⟩

variable {X : Type} [TopologicalSpace X] {k : ℕ} {P : Set X}

private lemma sumLocal [T2Space X] (hp : P.Finite) [Fintype P]
    (z : SupportedGroup ℤ X P k)
    (w : P → SupportedGroup ℤ X P k)
    (hw : ∀ x, restrictPoint ℤ x.property k (w x) = restrictPoint ℤ x.property k z)
    (hoff : ∀ x y, x ≠ y → restrictPoint ℤ y.property k (w x) = 0) :
    z = ∑ x, w x := by
  classical
  apply (FiniteSupport.finite_bijective ℤ k P hp).1
  funext y
  change restrictPoint ℤ y.property k z = restrictPoint ℤ y.property k (∑ x, w x)
  rw [map_sum,Finset.sum_eq_single y,hw]
  · exact fun x _ h => hoff x y h
  · simp

private lemma other {x y : P} (hne : x ≠ y) (a : Chart k x.val)
    (U : Patch (E k)) (m : U.cut.excised ⟶ supportedPair X P)
    (hm : ∀ v, m.map v = a.e v.val) (w : H U.cut.excised k) :
    restrictPoint ℤ y.property k (pushH k m w) = 0 := by
  have h : pushH k (m ≫ pointMap y.property) = 0 := by
    apply P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset
    intro v
    change m.map v ≠ y.val
    intro he
    by_cases hv : v.val = (0 : E k)
    · rw [hm,hv,a.center] at he
      exact hne (Subtype.ext he)
    · exact m.mapsTo (show v ∈ U.cut.excised.subspace from hv) (he.symm ▸ y.property)
  change (pushH k m ≫ pushH k (pointMap y.property)) w = 0
  unfold pushH at h ⊢
  rw [← Functor.map_comp,h]
  rfl

private lemma cont {x : X} (a : Chart k x) (f : X → E k)
    (hd : ContDiffAt ℝ 1 (f ∘ a.e) 0) : ContinuousAt f x := by
  have hx : x ∈ a.e.target := (congrArg (· ∈ a.e.target) a.center).mp (a.e.map_source a.mem)
  have h0 : a.e.symm x = 0 := (congrArg a.e.symm a.center.symm).trans (a.e.left_inv a.mem)
  have h : ContinuousAt (f ∘ a.e) (a.e.symm x) := h0.symm ▸ hd.continuousAt
  apply (h.comp (a.e.symm.continuousAt hx)).congr
  filter_upwards [a.e.open_target.mem_nhds hx] with y hy
  exact congrArg f (a.e.right_inv hy)

private lemma localTerm [T1Space X] {q : ℕ} {T : Pair.{0}} (d : supportedPair X P ⟶ T)
    (u : Cocore.product k q ⟶ T) [IsIso (pushH k u)]
    (hu : IsEmbedding u.map) (x : P) (a : Chart k x.val)
    (near : ∀ᶠ y in 𝓝 x.val, d.map y ∈ range u.map)
    (f : X → E k) (hf : ∀ y w, d.map y = u.map w → f y = w.1.val)
    (hz : ∀ y : P, f y.val = 0)
    (L : E k ≃L[ℝ] E k) (hg : Germ (f ∘ a.e) L)
    (e : OpenPartialHomeomorph (E k) (E k)) (he : 0 ∈ e.source)
    (ee : ⇑e = f ∘ a.e)
    (z : SupportedGroup ℤ X P k) (o : H (punctured k) k)
    (s t : ℤˣ) (hs : Signed ℤ a s (restrictPoint ℤ x.property k z))
    (ht : Signed ℤ (standard k) t o) :
    ∃ w : SupportedGroup ℤ X P k,
      restrictPoint ℤ x.property k w = restrictPoint ℤ x.property k z ∧
      (∀ y : P, x ≠ y → restrictPoint ℤ y.property k w = 0) ∧
      (pushH k d ≫ inv (pushH k u) ≫ pushH k (Cocore.normal k q)) w =
        (s.val * t.val * LinearSignSpec.sign L) • o := by
  classical
  have hn : ∀ᶠ v in 𝓝 (0 : E k), d.map (a.e v) ∈ range u.map :=
    (a.e.continuousAt a.mem).eventually (by rw [a.center]; exact near)
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp
    (inter_mem (a.e.open_source.mem_nhds a.mem) (inter_mem (e.open_source.mem_nhds he) hn))
  let B : Patch (E k) := ⟨U,ho,h0⟩
  have sub : B.carrier ⊆ a.e.source := fun _ h => (hU h).1
  have mem (v : B.cut.excised.space) : v.val ∈ U := not_not.mp v.property
  have nz (v : B.cut.excised.space) (hv : v.val ≠ (0 : E k)) : f (a.e v.val) ≠ 0 := by
    intro h
    exact hv (e.injOn (hU (mem v)).2.1 he (by rw [ee,hg.1]; exact h))
  let m : B.cut.excised ⟶ supportedPair X P :=
    ⟨(a.param B sub).map,fun v hv hy => nz v hv (hz ⟨_,hy⟩)⟩
  have exist (v : B.cut.excised.space) : ∃ w, u.map w = d.map (a.e v.val) :=
    (hU (mem v)).2.2
  choose l hl using exist
  have cl : Continuous l := hu.continuous_iff.mpr (by
    rw [show u.map ∘ l = d.map ∘ m.map from funext hl]
    exact d.map.hom.continuous.comp m.map.hom.continuous)
  have fl (v) : f (a.e v.val) = (l v).1.val := hf _ _ (hl v).symm
  let j : B.cut.excised ⟶ Cocore.product k q :=
    ⟨TopCat.ofHom ⟨l,cl⟩,fun v hv h => nz v hv ((fl v).trans h)⟩
  have square : m ≫ d = j ≫ u := PairMap.ext _ _ (ConcreteCategory.hom_ext _ _ fun v => (hl v).symm)
  let F := relativeHomologyFunctor ℤ ℤ (k : ℤ)
  obtain ⟨iso,R,⟨eq,deg⟩,_⟩ :=
    (localDegree ℤ k X (E k) x.val 0 a (standard k) f (hz x) (cont a f hg.2.1) L hg).2
      B sub (j ≫ Cocore.normal k q) (fun v => (fl v).symm)
  obtain ⟨v,hv⟩ := (ModuleCat.epi_iff_surjective (F.map (a.param B sub))).mp
    (by infer_instance) (restrictPoint ℤ x.property k z)
  refine ⟨F.map m v,?_,fun y h => other h a B m (fun _ => rfl) v,?_⟩
  · change (F.map m ≫ F.map (pointMap x.property)) v = _
    rw [← F.map_comp]
    exact hv
  · have val := (deg s t _ _ hs ht).1
    rw [← hv,← ModuleCat.comp_apply,eq] at val
    change (F.map m ≫ F.map d ≫ inv (F.map u) ≫ F.map (Cocore.normal k q)) v = _
    rw [← Category.assoc,← F.map_comp,square,F.map_comp,Category.assoc,
      IsIso.hom_inv_id_assoc,← F.map_comp]
    exact val

theorem count : countType := by
  classical
  intro B D X _ _ _ _ p V A k q Q b hb Z T op r u hr hu iso read c faceCond P
    f hf a ha z o s t hs ht
  have cp : Continuous (fun x : X => (c.map x).val) :=
    continuous_subtype_val.comp c.map.hom.continuous
  have cl : IsClosed P := (hb.isClosedMap _ (closedBelt k q)).preimage cp
  have zero (x : P) : f x.val = 0 := by
    obtain ⟨w,hw,h⟩ := x.property
    exact (hf _ _ h.symm).trans hw.1
  obtain ⟨hp,hL⟩ := regular P cl f a (fun x => ⟨zero x,ha x⟩)
  choose L hL using hL
  refine ⟨hp,L,fun x => (hL x).1,?_⟩
  let := hp.fintype
  let i := supportMap (subset_univ P)
  let d : supportedPair X P ⟶ T := ⟨c.map,by
    intro y hy
    change (c.map y).val ∉ Z
    rintro ⟨w,hw,eq⟩
    exact hy ⟨w,faceCond y w hw eq.symm,eq⟩⟩
  have square : c ≫ r = i ≫ d := by
    apply PairMap.ext
    change c.map ≫ r.map = _
    rw [hr,Category.comp_id]
    rfl
  have emb : IsEmbedding u.map := IsEmbedding.of_comp u.map.hom.continuous
    (continuous_subtype_val : Continuous (Subtype.val : T.space → D))
    (by rw [show Subtype.val ∘ u.map = b from funext hu]; exact hb.isEmbedding)
  have near (x : P) : ∀ᶠ y in 𝓝 x.val, d.map y ∈ range u.map := by
    have mem : (c.map x.val).val ∈ b '' {w : Handle k q | ‖w.1.val‖ < 1} := by
      obtain ⟨w,hw,eq⟩ := x.property
      refine ⟨w,?_,eq⟩
      change ‖w.1.val‖ < 1
      rw [show w.1.val = 0 from hw.1,norm_zero]
      exact zero_lt_one
    filter_upwards [(op.preimage c.map.hom.continuous).mem_nhds mem] with y hy
    obtain ⟨w,_,eq⟩ := hy
    exact ⟨w,Subtype.ext ((hu w).trans eq)⟩
  let z' := pushH k i z
  let R := pushH k d ≫ inv (pushH k u) ≫ pushH k (Cocore.normal k q)
  have signs (x : P) : Signed ℤ (a x) (s x) (restrictPoint ℤ x.property k z') := by
    change Signed _ _ _ ((pushH k i ≫ pushH k (pointMap x.property)) z)
    unfold pushH
    rw [← Functor.map_comp]
    exact hs x
  have terms (x : P) : ∃ w : SupportedGroup ℤ X P k,
      restrictPoint ℤ x.property k w = restrictPoint ℤ x.property k z' ∧
      (∀ y : P, x ≠ y → restrictPoint ℤ y.property k w = 0) ∧
      R w = ((s x).val * t.val * LinearSignSpec.sign (L x)) • o := by
    obtain ⟨hg,e,he,ee⟩ := hL x
    exact localTerm d u emb x (a x) (near x) f
      (fun y w h => hf y w ((congrArg Subtype.val h).trans (hu w))) zero
      (L x) hg e he ee z' o (s x) t (signs x) ht
  choose w hw using terms
  have eq : read (pushH k c z) = R z' := by
    change (pushH k c ≫ pushH k r ≫ inv (pushH k u) ≫ pushH k (Cocore.normal k q)) z = _
    unfold pushH
    rw [← Category.assoc,← Functor.map_comp,square,Functor.map_comp,Category.assoc]
    rfl
  rw [eq,sumLocal hp z' w (fun x => (hw x).1) (fun x => (hw x).2.1)]
  change R.hom (∑ x, w x) = _
  refine (map_sum R.hom w Finset.univ).trans ?_
  let g : ℤ →+ H (punctured k) k := ⟨⟨fun n => n • o,zero_zsmul o⟩,fun m n => add_zsmul o m n⟩
  refine Eq.trans ?_ (map_sum g (fun x : P => (s x).val * t.val * LinearSignSpec.sign (L x)) Finset.univ).symm
  exact Finset.sum_congr rfl fun x _ => (hw x).2.2

open SmoothManifolds SmoothManifolds.InteriorInverse
  SmoothManifolds.FiniteRegularityData

private lemma injFace {d} {M : Closed.{0} d} {Y : Body (d+1)} (G : Face Y M) :
    Function.Injective G.map := Subtype.val_injective.comp G.embedding.2.1

private def inside (q k : ℕ) : Set (Wall q k) := {v | ‖v.2.val‖ < 1}

/-- At later attachments the whole old free face misses the new foot.
The open part thus stays open in the replacement quotient. -/
private theorem transportWall {d k q : ℕ} {L M : Closed.{0} d} {W Y : Body (d+1)}
    {F : Face W L} {G : Face Y M} {j ms} (batch : Batch F k q G j ms) :
    ∀ m ∈ ms, ∃ i : Wall q k → M.X, (∀ v, G.map (i v) = m.2 (free v)) ∧
      (∀ v, matchesAt (wallPlots q k) (charts M.smooth) i v) ∧ IsOpen (i '' inside q k) := by
  induction batch with
  | start => simp
  | @add X N H f ms prev Y M G a b step tr apart loc ih =>
    let R := step.endMap
    intro m hm
    rcases List.mem_cons.mp hm with rfl|hm
    · refine ⟨R.insert,step.newEnd,R.insertSmooth,?_⟩
      apply R.quotientMap.isCoinducing.isOpen_preimage.mp
      apply isOpen_sum_iff.mpr
      constructor
      · change IsOpen (R.keep ⁻¹' (R.insert '' inside q k))
        rw [show R.keep ⁻¹' (R.insert '' inside q k) = ∅ from eq_empty_of_forall_notMem (by
          rintro x ⟨y,hy,eq⟩
          obtain ⟨z,_,rfl⟩ := (R.meet x y).mp eq.symm
          exact (ne_of_lt (show ‖z.1.val‖ < 1 from hy)) z.1.property)]
        exact isOpen_empty
      · change IsOpen (R.insert ⁻¹' (R.insert '' inside q k))
        rw [Set.preimage_image_eq _ R.inserted.injective]
        exact isOpen_lt continuous_snd.subtype_val.norm continuous_const
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
    obtain ⟨i,hi,hs,ho⟩ := ih n hn
    have away (v) : i v ∉ range b.a := by
      rintro ⟨z,hz⟩
      have e : f (F.map (a.a z)) = n.2 (free v) :=
        (congrFun tr z).symm.trans ((congrArg H.map hz).trans (hi v))
      obtain ⟨t,ht,_⟩ := (((LayerRetract.batchMotion prev).1.2.1 n hn).2 _ _).mp e
      exact Set.disjoint_left.mp (apart n hn) ⟨z,rfl⟩ ⟨t,injFace F ht⟩
    let l : Wall q k → complement b := fun v =>
      ⟨i v,fun ⟨z,_,hz⟩ => away v ⟨z,hz⟩⟩
    refine ⟨R.keep ∘ l,fun v => (step.oldEnd (l v)).trans (congrArg step.glue.old (hi v)),?_,?_⟩
    · intro v r s g x hx
      exact (hs v r s g x hx).trans (R.keepSmooth (l v) r s (l ∘ g) x (congrArg l hx))
    apply R.quotientMap.isCoinducing.isOpen_preimage.mp
    apply isOpen_sum_iff.mpr
    constructor
    · change IsOpen (R.keep ⁻¹' ((R.keep ∘ l) '' inside q k))
      rw [Set.image_comp,Set.preimage_image_eq _ R.kept.injective]
      have eq : l '' inside q k = Subtype.val ⁻¹' (i '' inside q k) :=
        Set.ext fun x => ⟨fun ⟨y,hy,e⟩ => ⟨y,hy,congrArg Subtype.val e⟩,
          fun ⟨y,hy,e⟩ => ⟨y,hy,Subtype.ext e⟩⟩
      rw [eq]
      exact ho.preimage continuous_subtype_val
    · change IsOpen (R.insert ⁻¹' ((R.keep ∘ l) '' inside q k))
      rw [show R.insert ⁻¹' ((R.keep ∘ l) '' inside q k) = ∅ from eq_empty_of_forall_notMem (by
        rintro y ⟨v,_,eq⟩
        obtain ⟨z,hz,_⟩ := (R.meet (l v) y).mp eq
        exact away v ⟨_,hz.symm⟩)]
      exact isOpen_empty

open scoped ContDiff
private lemma whole {n} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : Euclidean n → B} {x : Euclidean n}
    (h : ambient id univ (g ∘ Subtype.val) (⟨x,mem_univ x⟩ : (univ : Set (Euclidean n)))) :
    ContDiffAt ℝ 1 g x := by
  obtain ⟨U,ho,hx,f,hf,he⟩ := h
  have ct : Continuous (fun z : Euclidean n => (⟨z,mem_univ z⟩ : (univ : Set (Euclidean n)))) :=
    continuous_id.subtype_mk _
  apply ((hf.contDiffAt (ho.mem_nhds hx)).of_le (by simp)).congr_of_eventuallyEq
  exact (he.comp_tendsto (ct.tendsto x)).symm

/-- Test the inverse wall parametrization on an ambient chart plot,
then use the section with fixed sphere coordinate to split the derivative. -/
private lemma projection {d k q} {M : Closed.{0} d}
    (i : Wall q k → M.X) (hs : ∀ v, matchesAt (wallPlots q k) (charts M.smooth) i v)
    (ho : IsOpen (i '' inside q k)) (p : M.X → E k) (hp : ∀ v, p (i v) = v.2.val)
    (v : Wall q k) (hv : v.2.val = 0)
    (D : ModelChart d M.kind M.X) (hd : D ∈ M.smooth.smoothStructure.val)
    (hy : i v ∈ (ambientChart D).source) :
    let y := (D (i v)).val
    let P := p ∘ (ambientChart D).symm
    ContDiffAt ℝ 1 P y ∧ Function.Surjective (fderiv ℝ P y) := by
  classical
  intro y P
  let C := ambientChart D
  have ey : C.symm y = i v := C.left_inv hy
  have cy : ContinuousAt C.symm y := C.symm.continuousAt (C.map_source hy)
  have mem : i v ∈ i '' inside q k :=
    ⟨v,show ‖v.2.val‖ < 1 by simp [hv],rfl⟩
  let : Nonempty (Wall q k) := ⟨v⟩
  let g := Function.invFun i ∘ C.symm
  have eg : i ∘ g =ᶠ[𝓝 y] C.symm := by
    filter_upwards [cy.preimage_mem_nhds (ho.mem_nhds (ey.symm ▸ mem))] with z hz
    obtain ⟨w,_,hw⟩ := hz
    exact Function.invFun_eq ⟨w,hw⟩
  let s := (univ : Set (Euclidean d))
  let t : s := ⟨y,mem_univ _⟩
  let a := g ∘ (Subtype.val : s → Euclidean d)
  have eq : i ∘ a =ᶠ[𝓝 t] C.symm ∘ Subtype.val :=
    eg.comp_tendsto (continuous_subtype_val.tendsto t)
  have et : (i ∘ a) t = i v := eq.eq_of_nhds.trans ey
  have hplot : charts M.smooth s (i ∘ a) t := by
    have ct : ContinuousAt (i ∘ a) t :=
      (cy.comp (continuous_subtype_val.continuousAt (x := t))).congr eq.symm
    refine ⟨ct,?_⟩
    intro B hb hB
    have hd' : (i ∘ a) t ∈ D.source := et.symm ▸ hy.1
    obtain ⟨U,hu,hx,f,hf,he⟩ :=
      (manifoldContDiff_id ⊤ _ M.smooth.smoothStructure.property.1 ((i ∘ a) t)).2
        D hd B hb hd' hB
    have ee : (D ((i ∘ a) t)).val = t.val := by rw [et]
    refine ⟨U,hu,ee ▸ hx,f,hf,?_⟩
    filter_upwards [ct.eventually he,eq,continuous_subtype_val.continuousAt.preimage_mem_nhds
      (C.open_target.mem_nhds (C.map_source hy))] with z hz ez tz
    change f (C ((i ∘ a) z)) = _ at hz
    change f z.val = (B ((i ∘ a) z)).val
    rw [← show C ((i ∘ a) z) = z.val from (congrArg C ez).trans (C.right_inv tz)]
    exact hz
  obtain ⟨U,hu,hx,f,hf,he⟩ := (hs (a t) d s a t rfl).mpr hplot
  have diff : ContDiffAt ℝ 1 P y := by
    apply whole
    refine ⟨U,hu,hx,Prod.snd ∘ f,hf.snd,?_⟩
    filter_upwards [he,eq] with z hz ez
    change (f z.val).2 = p (C.symm z.val)
    rw [hz,← show i (a z) = C.symm z.val from ez,hp]
    rfl
  refine ⟨diff,?_⟩
  let L := (EuclideanSpace.equiv (Fin k) ℝ).symm
  let b : Euclidean k → Wall q k := fun z =>
    (v.1,if h : ‖L z‖ ≤ 1 then ⟨L z,h⟩ else v.2)
  have eb : ∀ᶠ z in 𝓝 (0 : Euclidean k), (b z).2.val = L z := by
    filter_upwards [(isOpen_lt L.continuous.norm (continuous_const (y := (1:ℝ)))).mem_nhds
      (show ‖L 0‖ < 1 by simp)] with z hz
    simp [b,dite_eq_left (le_of_lt hz)]
  have bz : b 0 = v := Prod.ext rfl (Subtype.ext (eb.self_of_nhds.trans ((map_zero L).trans hv.symm)))
  let u : (univ : Set (Euclidean k)) := ⟨0,mem_univ _⟩
  have pl : wallPlots q k univ (b ∘ Subtype.val) u := by
    refine ⟨univ,isOpen_univ,mem_univ _,fun z => (v.1.val,L z),
      (contDiff_const.prodMk L.contDiff).contDiffOn,?_⟩
    filter_upwards [(continuous_subtype_val.tendsto u).eventually eb] with z hz
    exact Prod.ext rfl hz.symm
  have h := (hs _ k univ (b ∘ Subtype.val) u rfl).mp pl
  let l := i ∘ b
  have l0 : l 0 = i v := congrArg i bz
  have cl : ContinuousAt l 0 :=
    by
      have ct : Continuous (fun x : Euclidean k => (⟨x,mem_univ x⟩ : (univ : Set (Euclidean k)))) := continuous_id.subtype_mk _
      have hh := h.1.comp (ct.continuousAt (x := 0))
      exact hh
  have dl : ContDiffAt ℝ 1 (C ∘ l) 0 :=
    whole (h.2 D hd (show l 0 ∈ D.source from l0.symm ▸ hy.1))
  have eq0 : C (l 0) = y := congrArg C l0
  have re : P ∘ (C ∘ l) =ᶠ[𝓝 0] ⇑L := by
    filter_upwards [eb,cl.preimage_mem_nhds (C.open_source.mem_nhds (l0.symm ▸ hy))] with z hz hz'
    change p (C.symm (C (l z))) = L z
    rw [C.left_inv hz']
    exact (hp (b z)).trans hz
  have der := (diff.differentiableAt one_ne_zero).hasFDerivAt
  have der' : HasFDerivAt P (fderiv ℝ P y) ((C ∘ l) 0) := by rw [Function.comp_apply,eq0]; exact der
  have ee := ((der'.comp 0 (dl.differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq
    re.symm).unique L.hasFDerivAt
  intro w
  exact ⟨fderiv ℝ (C ∘ l) 0 (L.symm w),
    (DFunLike.congr_fun ee (L.symm w)).trans (L.apply_symm_apply _)⟩
private lemma interiorAt {n a X} [TopologicalSpace X] (A : Manifold n a X)
    (ha : IsBoundaryless A) (x : X) : x ∈ manifoldInterior A := by
  rw [← compl_intrinsicBoundary]
  change x ∉ boundary A
  rw [ha]
  simp

private lemma inCoords {n m a b X Y} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold n a X) (T : Manifold m b Y) (c : X → Y) (hc : IsSmooth A T c)
    (e : ModelChart n a X) (D : ModelChart m b Y) (x : X)
    (he : e ∈ A.smoothStructure.val) (hd : D ∈ T.smoothStructure.val)
    (hx : x ∈ (ambientChart e).source) (hy : c x ∈ D.source) :
    let g := ambientChart D ∘ c ∘ (ambientChart e).symm
    ContDiffAt ℝ 1 g (e x).val ∧ HasFDerivAt g (chartDerivative e D c x) (e x).val := by
  intro g
  let C := ambientChart e
  obtain ⟨U,ho,hu,f,hf,eq⟩ := (hc x).2 e he D hd hx.1 hy
  have diff : ContDiffAt ℝ 1 f (e x).val := (hf.contDiffAt (ho.mem_nhds hu)).of_le (by simp)
  have der := (diff.differentiableAt one_ne_zero).hasFDerivAt
  have hder : chartDerivative e D c x = fderiv ℝ f (e x).val :=
    FiniteRegularity.coordinateDerivative_eq e _ x hx.1 _ ⟨f,der,eq⟩
  have eg : g =ᶠ[𝓝 (e x).val] f := by
    have ev : Tendsto C.symm (𝓝 (C x)) (𝓝 x) := by
      simpa only [C.left_inv hx] using (C.symm.continuousAt (C.map_source hx)).tendsto
    filter_upwards [ev.eventually eq,C.open_target.mem_nhds (C.map_source hx)] with z hz h
    change f (C (C.symm z)) = g z at hz
    rw [C.right_inv h] at hz
    exact hz.symm
  rw [hder]
  exact ⟨diff.congr_of_eventuallyEq eg,der.congr_of_eventuallyEq eg⟩

private lemma composeNormal {n m a b X Y k} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold n a X) (T : Manifold m b Y) (c : X → Y) (hc : IsSmooth A T c)
    (e : ModelChart n a X) (D : ModelChart m b Y) (x : X)
    (he : e ∈ A.smoothStructure.val) (hd : D ∈ T.smoothStructure.val)
    (hx : x ∈ (ambientChart e).source) (hy : c x ∈ (ambientChart D).source)
    (p : Y → E k) (hp : ContDiffAt ℝ 1 (p ∘ (ambientChart D).symm) (D (c x)).val) :
    let g := p ∘ c ∘ (ambientChart e).symm
    let P := fderiv ℝ (p ∘ (ambientChart D).symm) (D (c x)).val
    ContDiffAt ℝ 1 g (e x).val ∧ HasFDerivAt g (P.comp (chartDerivative e D c x)) (e x).val := by
  intro g P
  let C := ambientChart e
  let B := ambientChart D
  let F := B ∘ c ∘ C.symm
  obtain ⟨df,der⟩ := inCoords A T c hc e D x he hd hx hy.1
  have ev : Tendsto C.symm (𝓝 (C x)) (𝓝 x) := by
    simpa only [C.left_inv hx] using (C.symm.continuousAt (C.map_source hx)).tendsto
  have eg : g =ᶠ[𝓝 (C x)] (p ∘ B.symm) ∘ F := by
    filter_upwards [ev.eventually ((hc x).1.preimage_mem_nhds (B.open_source.mem_nhds hy))] with z hz
    exact congrArg p (B.left_inv hz).symm
  have eq : F (C x) = B (c x) := congrArg (B ∘ c) (C.left_inv hx)
  have d : ContDiffAt ℝ 1 (p ∘ B.symm) (F (C x)) := eq.symm ▸ hp
  have h : HasFDerivAt (p ∘ B.symm) P (F (C x)) := by
    rw [eq]
    exact (hp.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨(d.comp _ df).congr_of_eventuallyEq eg,(h.comp _ der).congr_of_eventuallyEq eg⟩

private lemma centered {k X} [TopologicalSpace X] (x : X) (C : OpenPartialHomeomorph X (Euclidean k))
    (hx : x ∈ C.source) (f : X → E k) (P : Euclidean k →L[ℝ] E k)
    (hd : ContDiffAt ℝ 1 (f ∘ C.symm) (C x))
    (der : HasFDerivAt (f ∘ C.symm) P (C x)) (sur : Function.Surjective P) :
    ∃ e : Chart k x, transverse e f := by
  let L := EuclideanSpace.equiv (Fin k) ℝ
  let H := L.toHomeomorph.trans (Homeomorph.addLeft (C x))
  have hz : H 0 = C x := by change C x + L 0 = _; simp
  let e := H.toOpenPartialHomeomorph.trans C.symm
  have h0 : 0 ∈ e.source := ⟨mem_univ _,show H 0 ∈ C.target from hz.symm ▸ C.map_source hx⟩
  have he : e 0 = x := (congrArg C.symm hz).trans (C.left_inv hx)
  have d : ContDiffAt ℝ 1 (f ∘ C.symm) (H 0) := hz.symm ▸ hd
  have r : HasFDerivAt (f ∘ C.symm) P (H 0) := hz.symm ▸ der
  have a : ContDiffAt ℝ 1 H 0 := (contDiff_const.add L.contDiff).contDiffAt
  have b : HasFDerivAt H L.toContinuousLinearMap 0 := L.hasFDerivAt.const_add _
  refine ⟨⟨e,h0,he⟩,d.comp 0 a,?_⟩
  change Function.Surjective (fderiv ℝ ((f ∘ C.symm) ∘ H) 0)
  rw [(r.comp 0 b).fderiv]
  exact sur.comp L.surjective
/-- Use the tangent sum form of transversality. The normal derivative
annihilates the tangent image of the belt since the projection vanishes
there. Together with the section this suffices without a dimension count. -/
theorem geometric : geometricType := by
  classical
  intro d k q L M W Y F G j ms batch m hm S X _ a r A R c ha hr emb hc ht
  obtain ⟨i,hi,hs,ho⟩ := transportWall batch m hm
  have inj := ((LayerRetract.batchMotion batch).1.2.1 m hm).1.injective
  let z : Handle k q := (⟨0,by simp⟩,⟨0,by simp⟩)
  let : Nonempty (Handle k q) := ⟨z⟩
  let p : M.X → E k := fun y => (Function.invFun m.2 (G.map y)).1.val
  have hp (y w) (h : G.map y = m.2 w) : p y = w.1.val := by
    unfold p
    rw [h,Function.leftInverse_invFun inj w]
  have zero (y : S) : p y.val = 0 := by
    obtain ⟨w,hw,eq⟩ := y.property
    exact (hp _ _ eq.symm).trans hw.1
  refine ⟨p ∘ c,fun x => hp (c x),?_⟩
  intro x h
  obtain ⟨w,hw,eq⟩ := show G.map (c x) ∈ m.2 '' belt k q from h
  let v : Wall q k := (⟨w.2.val,hw.2⟩,w.1)
  have iv : i v = c x := injFace G ((hi v).trans eq)
  let y : S := ⟨c x,h⟩
  obtain ⟨e,he,hx,hxe⟩ := interiorAt A ha x
  obtain ⟨D,hd,hy,hyd⟩ := interiorAt M.smooth M.closed.2 (c x)
  obtain ⟨B,hb,hz,hzb⟩ := interiorAt R hr y
  have hD : c x ∈ (ambientChart D).source := ⟨hy,hyd⟩
  have pr := projection (M := M) i hs ho p (fun t => hp _ _ (hi t)) v hw.1 D hd (iv.symm ▸ hD)
  dsimp only at pr
  rw [iv] at pr
  let P := fderiv ℝ (p ∘ (ambientChart D).symm) (D (c x)).val
  let J := chartDerivative e D c x
  let I := chartDerivative B D Subtype.val y
  have kill : P.toLinearMap.comp I.toLinearMap = 0 := by
    have der := (composeNormal R M.smooth Subtype.val emb.1 B D y hb hd
      ⟨hz,hzb⟩ hD p pr.1).2
    have eq0 : p ∘ Subtype.val ∘ (ambientChart B).symm = fun _ => (0 : E k) :=
      funext fun z => zero ((ambientChart B).symm z)
    rw [eq0] at der
    have h0 : P.comp I = 0 := der.unique (hasFDerivAt_const _ _)
    exact LinearMap.ext fun z => DFunLike.congr_fun h0 z
  have span := (DTransversality.chartTest A M.smooth R c hc emb x h e D B
    he hd hb hx hy hz).1.mp (ht x)
  have sur := TransversePreimage.surjective_comp_of_transverse J.toLinearMap I.toLinearMap
    P.toLinearMap pr.2 kill span
  obtain ⟨df,der⟩ := composeNormal A M.smooth c hc e D x he hd ⟨hx,hxe⟩ hD p pr.1
  exact centered x (ambientChart e) ⟨hx,hxe⟩ (p ∘ c) (P.comp J) df der sur


/-- Simultaneous application to a lifted attaching sphere at the cut.
Each translated readout uses the same downstairs disk coordinates. -/
theorem liftedCount {B D : Type} [TopologicalSpace B] [T2Space B]
    [TopologicalSpace D] [ConnectedSpace D] {p : D → B} (hp : regularCover p)
    {d k q : ℕ} {L M : Closed.{0} d} {W Y : Body (d+1)}
    {F : Face W L} {G : Face Y M} {j ms} (batch : Batch F k q G j ms)
    (m : Mark L Y k q) (hm : m ∈ ms) {i : Y.X → B} (hi : IsEmbedding i)
    (l : Handle k q → D) (hl : Continuous l) (pl : p ∘ l = i ∘ m.2)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {a r}
    (A : Manifold k a X) (R : Manifold (q-1) r (levelBelt G m.2)) (c : X → M.X)
    (ha : IsBoundaryless A) (hr : IsBoundaryless R)
    (emb : IsSmoothEmbedding R M.smooth Subtype.val)
    (hc : IsSmooth A M.smooth c) (ht : IsTransverse A M.smooth R c)
    (C : supportedPair X univ ⟶ liftedPair p (range i) (i '' range j))
    (lift : ∀ x, p (C.map x).val = i (G.map (c x))) :
    let Q := liftedPair p (range i) (i '' range j)
    let P := c ⁻¹' levelBelt G m.2
    let U := fun g : deckGroup p => {x : X | (C.map x).val ∈ (g.val ∘ l) '' belt k q}
    P.Finite ∧ (∀ x : P, ∃! g, x.val ∈ U g) ∧
    Set.Finite {w : X × deckGroup p | w.1 ∈ U w.2} ∧
    ∃ f : X → E k, (∀ x w, G.map (c x) = m.2 w → f x = w.1.val) ∧
    ∀ g : deckGroup p, let b := g.val ∘ l
    let T : Pair := ⟨Q.space, {y | y.val ∉ b '' cocore k q}⟩
    ∃ e : ∀ x : U g, Chart k x.val,
    IsOpen {y : Q.space | y.val ∈ b '' {w : Handle k q | ‖w.1.val‖ < 1}} →
    ∀ (v : Q ⟶ T) (u : Cocore.product k q ⟶ T),
    v.map = 𝟙 _ → (∀ w, (u.map w).val = b w) →
    ∀ iso : IsIso (pushH k u),
    letI := iso
    let read := pushH k v ≫ inv (pushH k u) ≫ pushH k (Cocore.normal k q)
    ∀ (z : SupportedGroup ℤ X univ k) (o : H (punctured k) k)
      (s : U g → ℤˣ) (t : ℤˣ),
    (∀ x : U g, Signed ℤ (e x) (s x) (restrictPoint ℤ (mem_univ x.val) k z)) →
    Signed ℤ (standard k) t o →
    ∃ (h : (U g).Finite) (K : U g → E k ≃L[ℝ] E k),
      (∀ x, Germ (f ∘ (e x).e) (K x)) ∧
      letI := h.fintype
      read (pushH k C z) =
        (∑ x : U g, (s x).val * t.val * LinearSignSpec.sign (K x)) • o := by
  classical
  intro Q P U
  obtain ⟨f,hf,h⟩ := geometric batch m hm A R c ha hr emb hc ht
  let b := i ∘ m.2
  have hb : IsEmbedding b :=
    hi.comp ((LayerRetract.batchMotion batch).1.2.1 m hm).1.isEmbedding
  let w := fun x : X => (C.map x).val
  have cw : Continuous w := continuous_subtype_val.comp C.map.hom.continuous
  have down (x z) (e : p (w x) = b z) : G.map (c x) = m.2 z :=
    hi.injective ((lift x).symm.trans e)
  let V := (p ∘ w) ⁻¹' (b '' belt k q)
  have sub (x : X) (hx : x ∈ V) : x ∈ P := by
    obtain ⟨z,hz,e⟩ := hx
    exact ⟨z,hz,(down x z e.symm).symm⟩
  have back (x : X) (hx : x ∈ P) : x ∈ V := by
    obtain ⟨z,hz,e⟩ := hx
    exact ⟨z,hz,(congrArg i e).trans (lift x).symm⟩
  choose a' da using fun x : V => h x.val (sub _ x.property)
  obtain ⟨fin,uniq,all⟩ := sheets hp hb l hl pl w cw f
    (fun x z e => hf x z (down _ _ e)) a' da
  refine ⟨fin.subset (fun x hx => back x hx),fun x => uniq ⟨_,back _ x.property⟩,
    all,f,hf,?_⟩
  intro g b' T
  have matchBlock (x z) (e : w x = b' z) : G.map (c x) = m.2 z :=
    down x z ((congrArg p e).trans ((g.property _).trans (congrFun pl z)))
  have tog (x : U g) : x.val ∈ P := by
    obtain ⟨z,hz,e⟩ := x.property
    exact ⟨z,hz,(matchBlock _ _ e.symm).symm⟩
  choose e de using fun x : U g => h x.val (tog x)
  refine ⟨e,?_⟩
  intro op v u hv hu iso
  exact count b' (((LayerLift.copies hp hb).2 l hl pl).2.1 g) op v u hv hu iso C
    (fun x z hz eq => face batch m hm z hz ⟨c x,matchBlock _ _ eq⟩)
    f (fun x z eq => hf x z (matchBlock _ _ eq)) e de

end JointTopology.BeltCount
