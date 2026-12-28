import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDiskCopies
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularChains

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
open CategoryTheory Topology Set HomologicalComplex
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open JointTopology.DiskSpec P202.Cellular P202.Homology.CellLocalization P202.Homology.CellSums
namespace JointTopology.DiskCopies
variable {P Q : Pair.{0}} {f : P ⟶ Q}

lemma outside (h : Attachment f) {y : Q.space} (hy : y ∉ Q.subspace) :
    ∃ x, f.map x = y := by
  obtain ⟨a|x, e⟩ := h.quotient.surjective y
  · exact (hy (e ▸ a.property : y ∈ Q.subspace)).elim
  · exact ⟨x,e⟩

lemma openTest (h : Attachment f) (U : Set Q.space)
    (ha : IsOpen ((Subtype.val : Q.sub → Q.space) ⁻¹' U))
    (hb : IsOpen (f.map ⁻¹' U)) : IsOpen U :=
  h.quotient.isCoinducing.isOpen_preimage.mp (isOpen_sum_iff.mpr ⟨ha,hb⟩)

lemma restrictedOpen (h : Attachment f) {N : Set Q.space} (hn : IsOpen N)
    (U : Set N)
    (ha : IsOpen ((Subtype.val : Q.sub → Q.space) ⁻¹' (Subtype.val '' U)))
    (hb : IsOpen ((N.restrictPreimage f.map) ⁻¹' U)) : IsOpen U := by
  have hu : IsOpen (Subtype.val '' U : Set Q.space) := by
    apply openTest h _ ha
    have e : f.map ⁻¹' (Subtype.val '' U) =
        Subtype.val '' ((N.restrictPreimage f.map) ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨⟨y,hy⟩,hu,eq⟩
        change y = f.map x at eq
        subst y
        exact ⟨⟨x,hy⟩,hu,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨_,hx,rfl⟩
    rw [e]
    exact (hn.preimage f.map.hom.continuous).isOpenMap_subtype_val _ hb
  simpa only [Set.preimage_image_eq _ Subtype.val_injective] using
    hu.preimage (continuous_subtype_val (p := fun x => x ∈ N))


lemma descend (h : Attachment f) {N : Set Q.space} (hn : IsOpen N)
    (ha : Q.subspace ⊆ N)
    (hd : StrongDeformationRetracts P.subspace (f.map ⁻¹' N)) :
    StrongDeformationRetracts Q.subspace N := by
  classical
  obtain ⟨_,D,h0,h1,hfix⟩ := hd
  let W := f.map ⁻¹' N
  let a : Q.sub → N := fun x => ⟨x.val,ha x.property⟩
  let b : W → N := N.restrictPreimage f.map
  have ca : Continuous a := continuous_subtype_val.subtype_mk _
  have cb : Continuous b := (f.map.hom.continuous.comp continuous_subtype_val).subtype_mk _
  let q := Sum.elim a b
  have sur (y : N) (hy : y.val ∉ Q.subspace) : ∃ x, b x = y := by
    obtain ⟨x,e⟩ := outside h hy
    exact ⟨⟨x,show f.map x ∈ N from e.symm ▸ y.property⟩,Subtype.ext e⟩
  have hq : IsQuotientMap q := by
    refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen fun U => ⟨fun hu => ?_,
      fun hu => hu.preimage (continuous_sumElim.mpr ⟨ca,cb⟩)⟩, ?_⟩
    · obtain ⟨u,v⟩ := isOpen_sum_iff.mp hu
      apply restrictedOpen h hn U _ v
      have e : (Subtype.val : Q.sub → Q.space) ⁻¹' (Subtype.val '' U) = a ⁻¹' U := by
        ext x
        constructor
        · rintro ⟨y,hy,e⟩
          change a x ∈ U
          exact (show y = a x from Subtype.ext e) ▸ hy
        · exact fun hx => ⟨a x,hx,rfl⟩
      rw [e]
      exact u
    · intro y
      by_cases hy : y.val ∈ Q.subspace
      · exact ⟨.inl ⟨_,hy⟩,rfl⟩
      obtain ⟨x,hx⟩ := sur y hy
      exact ⟨.inr x,hx⟩
  let K : N × Interval → N := fun p =>
    if hy : p.1.val ∈ Q.subspace then p.1 else b (D ((sur p.1 hy).choose,p.2))
  have ka (x : N) (t : Interval) (hx : x.val ∈ Q.subspace) : K (x,t) = x :=
    dite_eq_left hx
  have kb (x : W) (t : Interval) : K (b x,t) = b (D (x,t)) := by
    by_cases hx : (b x).val ∈ Q.subspace
    · rw [ka _ _ hx,hfix _ _ ((h.wall _).mp hx)]
    have e : (sur (b x) hx).choose = x := by
      have he := (sur (b x) hx).choose_spec
      apply Subtype.ext
      apply h.injective _ _ (congrArg Subtype.val he)
      · exact fun hx' => hx (he ▸ (show (b _).val ∈ Q.subspace from f.mapsTo hx'))
      · exact fun hx' => hx (f.mapsTo hx')
    change (if hy : (b x).val ∈ Q.subspace then b x else
      b (D ((sur (b x) hy).choose,t))) = _
    rw [dite_eq_right hx,e]
  have ck : Continuous K := by
    apply hq.continuous_lift_prod_left
    let e : (Q.sub ⊕ W) × Interval ≃ₜ (Q.sub × Interval) ⊕ (W × Interval) :=
      Homeomorph.sumProdDistrib
    suffices hc : Continuous (fun p => K (q (e.symm p).1,(e.symm p).2)) by
      simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using hc.comp e.continuous
    apply continuous_sum_dom.mpr
    constructor
    · exact (ca.comp continuous_fst).congr fun p => (ka (a p.1) p.2 p.1.property).symm
    · exact (cb.comp D.continuous).congr fun p => (kb p.1 p.2).symm
  refine ⟨ha,⟨K,ck⟩,?_,?_,ka⟩
  · intro y
    by_cases hy : y.val ∈ Q.subspace
    · exact ka y 0 hy
    obtain ⟨x,rfl⟩ := sur y hy
    exact (kb x 0).trans (congrArg b (h0 x))
  · intro y
    change (K (y,1)).val ∈ Q.subspace
    by_cases hy : y.val ∈ Q.subspace
    · rwa [ka _ _ hy]
    obtain ⟨x,rfl⟩ := sur y hy
    rw [kb]
    exact f.mapsTo (h1 x)

open P202Specs.Excision P202Specs.SingularChains

lemma excisionIso (D : Data.{0}) (j : ℤ) : IsIso (pushH j D.inclusion) := by
  have := JointTopology.Singular.ordinaryExcision ℤ D
  exact (quasiIsoAt_iff_isIso_homologyMap _ j).mp (by infer_instance :
    QuasiIsoAt (relativeMap (ordinaryFunctor ℤ ℤ) D.inclusion) j)

lemma attachmentIso (h : Attachment f) (hc : IsClosed P.subspace)
    (W : Set P.space) (hw : IsOpen W) (hd : StrongDeformationRetracts P.subspace W)
    (j : ℤ) : IsIso (pushH j f) := by
  let N := Q.subspace ∪ f.map '' W
  have ha : Q.subspace ⊆ N := subset_union_left
  have eq : f.map ⁻¹' N = W := by
    ext x
    refine ⟨fun hx => ?_, fun hx => Or.inr ⟨x,hx,rfl⟩⟩
    by_cases hx' : x ∈ P.subspace
    · exact hd.1 hx'
    rcases hx with hx | ⟨y,hy,e⟩
    · exact (hx' ((h.wall _).mp hx)).elim
    have hy' : y ∉ P.subspace := fun he => hx' ((h.wall x).mp (e ▸ f.mapsTo he))
    exact h.injective hy' hx' e ▸ hy
  have hn : IsOpen N := by
    apply openTest h
    · exact (eq_univ_of_forall (s := (Subtype.val : Q.sub → Q.space) ⁻¹' N) (fun x => ha x.property)).symm ▸ isOpen_univ
    · rwa [eq]
  have ds : StrongDeformationRetracts P.subspace (f.map ⁻¹' N) := eq.symm ▸ hd
  have dt := descend h hn ha ds
  let D : Data := ⟨⟨P.space,f.map ⁻¹' N⟩,P.subspace,ds.1,by
    rw [hc.closure_eq, (hn.preimage f.map.hom.continuous).interior_eq]
    exact ds.1⟩
  let E : Data := ⟨⟨Q.space,N⟩,Q.subspace,ha,by
    rw [h.closed.closure_eq,hn.interior_eq]
    exact ha⟩
  let m : Map D E := ⟨⟨f.map,fun _ hx => hx⟩,fun x hx he => hx ((h.wall x).mp he)⟩
  have bij : Function.Bijective m.excised.map := by
    constructor
    · intro x y e
      exact Subtype.ext (h.injective x.property y.property (congrArg Subtype.val e))
    · intro y
      obtain ⟨x,hx⟩ := outside h y.property
      exact ⟨⟨x,fun he => y.property (hx ▸ f.mapsTo he)⟩,Subtype.ext hx⟩
  let e : D.excised.space ≃ₜ E.excised.space :=
    (Equiv.ofBijective m.excised.map bij).toHomeomorph (by
      intro U
      refine ⟨fun hu => ?_,fun hu => hu.preimage m.excised.map.hom.continuous⟩
      apply restrictedOpen h h.closed.isOpen_compl U
      · apply isOpen_iff_mem_nhds.mpr
        intro x hx
        obtain ⟨y,_,ey⟩ := hx
        exact (y.property (ey.symm ▸ x.property)).elim
      · let r : (f.map ⁻¹' Q.subspaceᶜ) → D.excised.space :=
          fun x => ⟨x.val,fun hx => x.property (f.mapsTo hx)⟩
        have cr : Continuous r := continuous_subtype_val.subtype_mk _
        exact hu.preimage cr)
  let iso := P202.GoodPairQuotient.pairIsoOfHomeomorph D.excised E.excised e
    (fun _ => Iff.rfl)
  have hi : iso.hom = m.excised := PairMap.ext _ _ rfl
  let F := relativeHomologyFunctor ℤ ℤ j
  have : IsIso (F.map m.excised) := by rw [← hi]; infer_instance
  have : IsIso (F.map D.inclusion) := excisionIso D j
  have : IsIso (F.map E.inclusion) := excisionIso E j
  have : IsIso (F.map D.inclusion ≫ F.map m.pairMap) := by
    rw [← F.map_comp,m.square,F.map_comp]
    infer_instance
  have : IsIso (F.map m.pairMap) := IsIso.of_isIso_comp_left (F.map D.inclusion) _
  let a : P ⟶ D.pair := ⟨𝟙 _,ds.1⟩
  let b : Q ⟶ E.pair := ⟨𝟙 _,ha⟩
  have : IsIso (F.map a) := enlargement_isIso ℤ ℤ P _ ds j
  have : IsIso (F.map b) := enlargement_isIso ℤ ℤ Q _ dt j
  have : IsIso (F.map f ≫ F.map b) := by
    rw [← F.map_comp,show f ≫ b = a ≫ m.pairMap from PairMap.ext _ _ rfl,F.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right (F.map f) (F.map b)

open P202.Topology.Collar

lemma disksIso {I : Type} {k : ℕ} (f : disks I k ⟶ Q) (h : Attachment f)
    (j : ℤ) : IsIso (pushH j f) := by
  let A : Pair := ⟨disk k,{x | 1/2 < ‖x.val‖}⟩
  let W := (sumPair I A).subspace
  apply attachmentIso h _ W _ _ j
  · exact isClosed_sigma_iff.mpr fun _ => isClosed_eq continuous_subtype_val.norm continuous_const
  · exact isOpen_sigma_iff.mpr fun _ => isOpen_lt continuous_const continuous_subtype_val.norm
  let e := sumSubHomeomorph I A
  let d : (Σ _ : I, OuterDisk k) × Interval → (Σ _ : I, OuterDisk k) :=
    fun p => ⟨p.1.1,outerDiskDeformation k (p.1.2,p.2)⟩
  have cd : Continuous d := by
    have c : Continuous (fun p : (Σ _ : I, OuterDisk k × Interval) =>
        (⟨p.1, outerDiskDeformation k p.2⟩ : Σ _ : I, OuterDisk k)) :=
      continuous_sigma fun _ => continuous_sigmaMk.comp (outerDiskDeformation k).continuous
    exact c.comp (Homeomorph.sigmaProdDistrib (X := fun _ : I => OuterDisk k)
      (Y := Interval)).continuous
  refine ⟨?_,⟨fun p => e (d (e.symm p.1,p.2)),e.continuous.comp
    (cd.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd))⟩,?_,?_,?_⟩
  · intro x hx
    change 1/2 < ‖x.2.val‖
    change ‖x.2.val‖ = 1 at hx
    rw [hx]
    norm_num
  · intro x
    change e (d (e.symm x,0)) = x
    exact (congrArg e (show d (e.symm x,0) = e.symm x from
      Sigma.ext rfl (heq_of_eq (outerDiskDeformation_zero k _)))).trans (e.apply_symm_apply x)
  · intro x
    exact outerDiskDeformation_one k (e.symm x).2
  · intro x t hx
    change e (d (e.symm x,t)) = x
    exact (congrArg e (show d (e.symm x,t) = e.symm x from
      Sigma.ext rfl (heq_of_eq (outerDiskDeformation_fixed k (e.symm x).2 t hx)))).trans
      (e.apply_symm_apply x)

lemma coordinates {I : Type} {k : ℕ} (f : disks I k ⟶ Q) (h : Attachment f)
    (j : ℤ) : ∃ e : (I →₀ H (diskPair k) j) ≃ₗ[ℤ] H Q j,
      ∀ i a, e (Finsupp.single i a) = pushH j (summand I k i ≫ f) a := by
  have := disksIso f h j
  refine ⟨AddEquiv.toIntLinearEquiv (M := I →₀ H (diskPair k) j) (M₂ := H Q j) (sumRelativeHomologyIso ℤ ℤ I (diskPair k) j ≪≫
    asIso (pushH j f)).toLinearEquiv.toAddEquiv, ?_⟩
  intro i a
  change pushH j f ((sumRelativeHomologyIso ℤ ℤ I (diskPair k) j).hom
    (Finsupp.single i a)) = _
  rw [sumRelativeHomologyIso_single]
  unfold pushH
  rw [Functor.map_comp]
  rfl

lemma changeGenerators {R I V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (g : I → V) (hg : ∀ i, IsGenerator R (g i)) :
    ∃ b : (I →₀ R) ≃+ (I →₀ V), ∀ i, b (Finsupp.single i 1) = Finsupp.single i (g i) := by
  let e : I → R ≃ₗ[R] V := fun i =>
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton R V (g i)) (hg i)
  let u : (I →₀ R) →ₗ[R] (I →₀ V) :=
    Finsupp.lsum R fun i => (Finsupp.lsingle i).comp (e i).toLinearMap
  let v : (I →₀ V) →ₗ[R] (I →₀ R) :=
    Finsupp.lsum R fun i => (Finsupp.lsingle i).comp (e i).symm.toLinearMap
  have hu (i : I) (x : R) : u (Finsupp.single i x) = Finsupp.single i (e i x) :=
    Finsupp.lsum_single R _ _ _
  have hv (i : I) (x : V) : v (Finsupp.single i x) = Finsupp.single i ((e i).symm x) :=
    Finsupp.lsum_single R _ _ _
  have huv : u.comp v = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i x
    rw [LinearMap.comp_apply,hv,hu,LinearEquiv.apply_symm_apply]
    rfl
  have hvu : v.comp u = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i x
    rw [LinearMap.comp_apply,hu,hv,LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨(LinearEquiv.ofLinearMap u v huv hvu).toAddEquiv,fun i => (hu i 1).trans ?_⟩
  change Finsupp.single i ((1 : R) • g i) = _
  rw [one_smul]


lemma pullGenerator {R V W : Type} [CommRing R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (e : V ≃ₗ[R] W) (x : W) (hx : IsGenerator R x) :
    IsGenerator R (e.symm x) := by
  have eq : (fun r : R => r • e.symm x) = e.symm ∘ (fun r : R => r • x) :=
    funext fun r => (map_smul e.symm r x).symm
  unfold IsGenerator
  rw [eq]
  exact e.symm.bijective.comp hx

theorem copies : copiesType := by
  intro I k Q f hf
  have center : IsIso (pushH k (intoLocal k)) := by
    have := DiskProduct.diskToLocal ℤ k
    exact (quasiIsoAt_iff_isIso_homologyMap _ (k : ℤ)).mp (by infer_instance :
      QuasiIsoAt (relativeMap (ordinaryFunctor ℤ ℤ) (intoLocal k)) (k : ℤ))
  let L : H (diskPair k) k ≃ₗ[ℤ] H (punctured k) k := (asIso (pushH k (intoLocal k))).toLinearEquiv
  refine ⟨coordinates f hf,?_,L.bijective,?_⟩
  · intro j hj
    obtain ⟨e,_⟩ := coordinates f hf j
    have hz : CategoryTheory.Limits.IsZero (H (diskPair k) j) := by
      cases j with
      | ofNat n => exact (P202.SpheresDisks.diskHomology ℤ ℤ k n).2 (fun e => hj (congrArg Nat.cast e))
      | negSucc n => exact (P202.RelativeSingularChains.ordinary_negative ℤ ℤ
          (diskPair k) _ (by omega)).2
    have : Subsingleton (H (diskPair k) j) := ModuleCat.isZero_iff_subsingleton.mp hz
    refine ⟨fun x y => e.symm.injective ?_⟩
    exact Finsupp.ext fun _ => Subsingleton.elim _ _
  · intro o ho
    let g := fun i => L.symm (o i)
    have hg (i : I) : IsGenerator ℤ (g i) := pullGenerator L _ (ho i)
    obtain ⟨b,hb⟩ := changeGenerators g hg
    obtain ⟨e,he⟩ := coordinates f hf k
    refine ⟨g,fun i => L.apply_symm_apply (o i),hg,
      AddEquiv.toIntLinearEquiv (b.trans e.toAddEquiv),fun i => ?_⟩
    exact (congrArg e (hb i)).trans (he i (g i))

end JointTopology.DiskCopies
