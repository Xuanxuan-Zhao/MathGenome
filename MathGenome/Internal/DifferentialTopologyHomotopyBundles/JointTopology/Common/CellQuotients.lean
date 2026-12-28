import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CellQuotients
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularComparison
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Topology
open P202.Cellular P202Specs.RelativeSingularChains P202Specs.CellularChains
open P202Specs.SingularChains P202Specs.CellularComparison
open P202.Homology.CellLocalization P202.Homology.CellSums P202.Homology.DiskSumBridge
open P202.Topology
universe u v w
namespace JointTopology.CellQuotients
open private JointTopology.CWTopology.layer from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology

/-- A presentation of a pair by gluing a family along its second term. -/
structure Gluing {P Q : Pair.{w}} (f : P ⟶ Q) (U : Type w) [TopologicalSpace U] where
  i : U → Q.space
  old : ∀ x, i x ∈ Q.subspace
  quot : IsQuotientMap (Sum.elim i f.map)
  pre : ∀ x, f.map x ∈ Q.subspace ↔ x ∈ P.subspace
  inj : InjOn f.map P.subspaceᶜ

namespace Gluing
variable {P Q : Pair.{w}} {f : P ⟶ Q} {U : Type w} [TopologicalSpace U]
  (g : Gluing f U)

include g in
lemma opens {S : Set Q.space} (h : Q.subspace ⊆ S) (ho : IsOpen (f.map ⁻¹' S)) :
    IsOpen S := by
  apply g.quot.isCoinducing.isOpen_preimage.mp
  apply isOpen_sum_iff.mpr
  refine ⟨?_,ho⟩
  change IsOpen (g.i ⁻¹' S)
  rw [eq_univ_of_forall (fun x => show x ∈ g.i ⁻¹' S from h (g.old x))]
  exact isOpen_univ

include g in
lemma openImage {S : Set P.space} (h : S ⊆ P.subspaceᶜ) (ho : IsOpen S) :
    IsOpen (f.map '' S) := by
  apply g.quot.isCoinducing.isOpen_preimage.mp
  apply isOpen_sum_iff.mpr
  change IsOpen (g.i ⁻¹' (f.map '' S)) ∧ IsOpen (f.map ⁻¹' (f.map '' S))
  have he : g.i ⁻¹' (f.map '' S) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨y,hy,e⟩
    exact h hy ((g.pre y).mp (e.symm ▸ g.old x))
  have he' : f.map ⁻¹' (f.map '' S) = S := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro x ⟨y,hy,e⟩
    have hx : x ∈ P.subspaceᶜ := fun hx =>
      h hy ((g.pre y).mp (e.symm ▸ f.mapsTo hx))
    exact g.inj (h hy) hx e ▸ hy
  rw [he,he']
  exact ⟨isOpen_empty,ho⟩

include g in
lemma cover (x : Q.space) (hx : x ∉ Q.subspace) : ∃ y, f.map y = x := by
  obtain ⟨u|y,rfl⟩ := g.quot.surjective x
  · exact (hx (g.old u)).elim
  · exact ⟨y,rfl⟩

include g in
lemma descend (N : Set P.space) (ho : IsOpen N)
    (hd : StrongDeformationRetracts P.subspace N) :
    ∃ W : Set Q.space, IsOpen W ∧ StrongDeformationRetracts Q.subspace W ∧
      f.map ⁻¹' W = N := by
  classical
  obtain ⟨hn,H,h0,h1,hfix⟩ := hd
  let W := Q.subspace ∪ f.map '' N
  have hw : Q.subspace ⊆ W := subset_union_left
  have he : f.map ⁻¹' W = N := by
    refine Subset.antisymm ?_ (fun x hx => Or.inr ⟨x,hx,rfl⟩)
    rintro x (hx|⟨y,hy,e⟩)
    · exact hn ((g.pre x).mp hx)
    by_cases hx : x ∈ P.subspace
    · exact hn hx
    have hy' : y ∈ P.subspaceᶜ := fun hy' =>
      hx ((g.pre x).mp (e ▸ f.mapsTo hy'))
    exact g.inj hy' hx e ▸ hy
  have ow := g.opens hw (he.symm ▸ ho)
  let q := Sum.elim g.i f.map
  let F (p : (U ⊕ P.space) × Interval) : Q.space :=
    Sum.elim g.i (fun x => if h : x ∈ N then f.map (H (⟨x,h⟩,p.2)).val else f.map x) p.1
  have hc : ContinuousOn F ((q ⁻¹' W) ×ˢ univ) := by
    apply (continuousOn_sum_prod_iff_of_isOpen
      ((ow.preimage g.quot.continuous).prod isOpen_univ) _).mpr
    refine ⟨((g.quot.continuous.comp continuous_inl).comp continuous_fst).continuousOn,?_⟩
    change ContinuousOn _ ((f.map ⁻¹' W) ×ˢ univ)
    rw [he]
    apply (continuousOn_prod_iff_restrict N _).mpr
    apply (f.map.hom.continuous.comp (continuous_subtype_val.comp H.continuous)).congr
    intro p
    simp [F,p.1.property]
  have hm (x : q ⁻¹' W) (t : Interval) : F (x.val,t) ∈ W := by
    rcases x with ⟨x|y,h⟩
    · exact hw (g.old x)
    have hy : y ∈ N := he ▸ (show y ∈ f.map ⁻¹' W from h)
    simp only [F,Sum.elim_inr,dite_eq_left hy]
    exact Or.inr ⟨_,(H (⟨y,hy⟩,t)).property,rfl⟩
  let G : C((q ⁻¹' W) × Interval,W) :=
    ⟨fun p => ⟨_,hm p.1 p.2⟩, ((continuousOn_prod_iff_restrict _ F).mp hc).subtype_mk _⟩
  have fixed (x : q ⁻¹' W) (t : Interval) (h : q x.val ∈ Q.subspace) :
      (G (x,t)).val = q x.val := by
    rcases x with ⟨x|y,hx⟩
    · rfl
    have hy := (g.pre y).mp h
    change F (.inr y,t) = f.map y
    simp [F,hn hy,hfix ⟨y,hn hy⟩ t hy]
  have fiber (x y : q ⁻¹' W) (t : Interval) (e : q x.val = q y.val) :
      G (x,t) = G (y,t) := by
    by_cases h : q x.val ∈ Q.subspace
    · exact Subtype.ext ((fixed x t h).trans (e.trans (fixed y t (e ▸ h)).symm))
    have k : q y.val ∉ Q.subspace := e ▸ h
    rcases x with ⟨a|a,ha⟩
    · exact (h (g.old a)).elim
    rcases y with ⟨b|b,hb⟩
    · exact (k (g.old b)).elim
    cases g.inj (x₁ := a) (fun z => h (f.mapsTo z)) (x₂ := b) (fun z => k (f.mapsTo z)) e
    rfl
  obtain ⟨K,hK⟩ := exists_quotient_homotopy g.quot ow G fiber
  refine ⟨W,ow,⟨hw,K,?_,?_,?_⟩,he⟩
  · rintro ⟨x,hx⟩
    obtain ⟨a|b,rfl⟩ := g.quot.surjective x
    · exact hK ⟨.inl a,hx⟩ 0
    rw [hK ⟨.inr b,hx⟩ 0]
    apply Subtype.ext
    change F (.inr b,0) = f.map b
    simp [F,h0]
  · rintro ⟨x,hx⟩
    obtain ⟨a|b,rfl⟩ := g.quot.surjective x
    · rw [hK ⟨.inl a,hx⟩ 1]
      exact g.old a
    rw [hK ⟨.inr b,hx⟩ 1]
    have hb : b ∈ N := he ▸ (show b ∈ f.map ⁻¹' W from hx)
    change F (.inr b,1) ∈ Q.subspace
    simp only [F,Sum.elim_inr,dite_eq_left hb]
    exact f.mapsTo (h1 _)
  · rintro ⟨x,hx⟩ t h
    obtain ⟨a,rfl⟩ := g.quot.surjective x
    rw [hK ⟨a,hx⟩ t]
    exact Subtype.ext (fixed _ _ h)

include g in
lemma excision (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (hc : IsClosed P.subspace) (N : Set P.space) (ho : IsOpen N)
    (hd : StrongDeformationRetracts P.subspace N) (j : ℕ) :
    IsIso ((relativeHomologyFunctor R M (j : ℤ)).map f) := by
  obtain ⟨W,ow,dw,he⟩ := g.descend N ho hd
  have oc : IsOpen Q.subspaceᶜ := by
    have eq : f.map '' P.subspaceᶜ = Q.subspaceᶜ := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩ hy
        exact hx ((g.pre x).mp hy)
      · intro hy
        obtain ⟨x,rfl⟩ := g.cover y hy
        exact ⟨x,fun hx => hy (f.mapsTo hx),rfl⟩
    rw [← eq]
    exact g.openImage Subset.rfl hc.isOpen_compl
  let D : P202Specs.Excision.Data.{w} :=
    ⟨⟨P.space,N⟩,P.subspace,hd.1,by
      change closure P.subspace ⊆ interior N
      rw [hc.closure_eq,ho.interior_eq]
      exact hd.1⟩
  let E : P202Specs.Excision.Data.{w} :=
    ⟨⟨Q.space,W⟩,Q.subspace,dw.1,by
      change closure Q.subspace ⊆ interior W
      rw [(isOpen_compl_iff.mp oc).closure_eq,ow.interior_eq]
      exact dw.1⟩
  let F : P202Specs.Excision.Map D E :=
    ⟨⟨f.map,fun x hx => show x ∈ f.map ⁻¹' W from he.symm ▸ (show x ∈ N from hx)⟩,
      fun x hx hy => hx ((g.pre x).mp hy)⟩
  have bij : Function.Bijective F.excised.map := by
    constructor
    · exact fun x y h => Subtype.ext (g.inj x.property y.property (congrArg Subtype.val h))
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := g.cover y hy
      exact ⟨⟨x,fun hx => hy (f.mapsTo hx)⟩,rfl⟩
  have op : IsOpenMap F.excised.map := by
    intro S hS
    have hs : IsOpen ((Subtype.val : ↥(P.subspaceᶜ) → P.space) '' S) :=
      hc.isOpen_compl.isOpenMap_subtype_val _ hS
    have hh := g.openImage (image_subset_iff.mpr (fun x _ => x.property)) hs
    have eq : F.excised.map '' S =
        (Subtype.val : ↥(Q.subspaceᶜ) → Q.space) ⁻¹' (f.map '' (Subtype.val '' S)) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
      · rintro ⟨_,⟨x,hx,rfl⟩,e⟩
        exact ⟨x,hx,Subtype.ext e⟩
    rw [eq]
    exact hh.preimage continuous_subtype_val
  let e := (Equiv.ofBijective F.excised.map bij).toHomeomorphOfContinuousOpen
    F.excised.map.hom.continuous op
  let iso := P202.GoodPairQuotient.pairIsoOfHomeomorph D.excised E.excised e
    (fun x => show x.val ∈ N ↔ x.val ∈ f.map ⁻¹' W by rw [he])
  let T := relativeHomologyFunctor R M (j : ℤ)
  have : IsIso (T.map D.inclusion) := P202.Homology.Coefficients.excision R M D j
  have : IsIso (T.map E.inclusion) := P202.Homology.Coefficients.excision R M E j
  have : IsIso (T.map F.excised) := by
    rw [show F.excised = iso.hom from PairMap.ext _ _ rfl]
    infer_instance
  have : IsIso (T.map D.inclusion ≫ T.map F.pairMap) := by
    rw [← Functor.map_comp,F.square,Functor.map_comp]
    infer_instance
  have : IsIso (T.map F.pairMap) := IsIso.of_isIso_comp_left (T.map D.inclusion) _
  let a : P ⟶ D.pair := ⟨𝟙 _,hd.1⟩
  let b : Q ⟶ E.pair := ⟨𝟙 _,dw.1⟩
  have : IsIso (T.map a) := enlargement_isIso R M _ _ hd _
  have : IsIso (T.map b) := enlargement_isIso R M _ _ dw _
  have : IsIso (T.map f ≫ T.map b) := by
    rw [← Functor.map_comp,show f ≫ b = a ≫ F.pairMap from PairMap.ext _ _ rfl,
      Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right (T.map f) (T.map b)
end Gluing

open P202.Topology.Collar

private def collar (I : Type w) (n : ℕ) : Set (unliftedDiskSumPair I n).space :=
  {p | 1 / 2 < ‖p.2.val‖}

private lemma retract (I : Type w) (n : ℕ) :
    StrongDeformationRetracts (unliftedDiskSumPair I n).subspace (collar I n) := by
  let a : (Σ _ : I, OuterDisk n) → (Σ _ : I, Disk n) := fun p => ⟨p.1,p.2.val⟩
  have ha : IsEmbedding a :=
    (isEmbedding_sigmaMap (σ := fun _ : I => OuterDisk n) (τ := fun _ : I => Disk n)
      (f₂ := fun _ => Subtype.val) Function.injective_id).mpr (fun _ => .subtypeVal)
  let b : collar I n → (Σ _ : I, OuterDisk n) := fun p => ⟨p.val.1,⟨p.val.2,p.property⟩⟩
  have hb : Continuous b := ha.isInducing.continuous_iff.mpr continuous_subtype_val
  let D (p : (Σ _ : I, OuterDisk n) × Interval) : Σ _ : I, OuterDisk n :=
    ⟨p.1.1,outerDiskDeformation n (p.1.2,p.2)⟩
  have hD : Continuous D := by
    have h : Continuous (fun p : (Σ _ : I, OuterDisk n × Interval) =>
        (⟨p.1,outerDiskDeformation n p.2⟩ : Σ _ : I, OuterDisk n)) :=
      continuous_sigma (fun _ => continuous_sigmaMk.comp (outerDiskDeformation n).continuous)
    exact h.comp (Homeomorph.sigmaProdDistrib (X := fun _ : I => OuterDisk n)
      (Y := Interval)).continuous
  let H : C(collar I n × Interval,collar I n) :=
    ⟨fun p => ⟨a (D (b p.1,p.2)),(D (b p.1,p.2)).2.property⟩,
      (ha.continuous.comp (hD.comp (hb.prodMap continuous_id))).subtype_mk _⟩
  refine ⟨?_,H,?_,?_,?_⟩
  · intro p h
    change ‖p.2.val‖ = 1 at h
    change 1 / 2 < ‖p.2.val‖
    rw [h]
    norm_num
  · intro p
    apply Subtype.ext
    change a ⟨(b p).1,outerDiskDeformation n ((b p).2,0)⟩ = _
    rw [outerDiskDeformation_zero]
    rfl
  · exact fun p => outerDiskDeformation_one n (b p).2
  · intro p t h
    apply Subtype.ext
    change a ⟨(b p).1,outerDiskDeformation n ((b p).2,t)⟩ = _
    rw [outerDiskDeformation_fixed n (b p).2 t h]
    rfl

variable {X : Type w} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X)

section
variable {Y : Type w} [TopologicalSpace Y] {U V : Set Y} {j : ℕ} (L : CellAttachment U V j)

private def attached : unliftedDiskSumPair L.Index j ⟶
    (⟨TopCat.of V,{x | x.val ∈ U}⟩ : Pair.{w}) where
  map := TopCat.ofHom ⟨fun p => L.disk p.1 p.2, continuous_sigma fun c => (L.disk c).continuous⟩
  mapsTo := by
    rintro ⟨c,x⟩ hx
    change ‖x.val‖ = 1 at hx
    let z : Sphere j := ⟨x.val,by simpa only [Metric.mem_sphere,dist_zero_right] using hx⟩
    change (L.disk c (boundaryInclusion j z)).val ∈ U
    rw [L.boundary]
    exact (L.attach c z).property

private def presentation : Gluing (attached L) U where
  i := Set.inclusion L.le
  old := fun x => x.property
  quot := L.quotient_map
  pre := by
    refine fun p => ⟨?_,fun h => (attached L).mapsTo h⟩
    rcases p with ⟨c,x⟩
    rcases disk_interior_or_boundary j x with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · exact fun h => (L.interior_new c y h).elim
    · intro _
      change ‖y.val‖ = 1
      simpa only [Metric.mem_sphere,dist_zero_right] using y.property
  inj := by
    rintro ⟨c,x⟩ hx ⟨d,y⟩ hy e
    have int (p : Disk j) (hp : ‖p.val‖ ≠ 1) : ∃ z, interiorInclusion j z = p := by
      rcases disk_interior_or_boundary j p with h|⟨z,rfl⟩
      · exact h
      · exact (hp (by change ‖z.val‖ = 1; simpa only [Metric.mem_sphere,dist_zero_right] using z.property)).elim
    obtain ⟨a,rfl⟩ := int x hx
    obtain ⟨b,rfl⟩ := int y hy
    have h : (c,a) = (d,b) := L.interior_distinct
      (show L.disk c (interiorInclusion j a) = L.disk d (interiorInclusion j b) from e)
    cases h
    rfl

end

private def disks (j : ℕ) : unliftedDiskSumPair (Index A j) j ⟶ layer A j :=
  attached (JointTopology.CWTopology.layer A j)

theorem diskSum : Expected.diskSum.{u,v,w} := by
  intro R _ M _ _ X _ _ A j q
  let I := Index A j
  let T := relativeHomologyFunctor R M (q : ℤ)
  have hc : IsClosed (unliftedDiskSumPair I j).subspace :=
    isClosed_sigma_iff.mpr (fun _ => isClosed_eq continuous_subtype_val.norm continuous_const)
  have ho : IsOpen (collar I j) :=
    isOpen_sigma_iff.mpr (fun _ => isOpen_lt continuous_const continuous_subtype_val.norm)
  have : IsIso (T.map (disks A j)) := (presentation (JointTopology.CWTopology.layer A j)).excision R M hc _ ho (retract I j) q
  let f := (diskSumPairIso I j).hom ≫ disks A j
  have : IsIso (T.map f) := by unfold f; rw [Functor.map_comp]; infer_instance
  let e := sumRelativeHomologyIso R M I (referenceDiskPair.{w} j) (q : ℤ) ≪≫ asIso (T.map f)
  refine ⟨e.toLinearEquiv,?_⟩
  intro c a
  change T.map f ((sumRelativeHomologyIso R M I (referenceDiskPair.{w} j) (q : ℤ)).hom
    (Finsupp.single c a)) = _
  rw [sumRelativeHomologyIso_single]
  change (T.map (sumPairInclusion I (referenceDiskPair.{w} j) c) ≫ T.map f) a = _
  rw [← Functor.map_comp]
  rfl

open P202Specs.RelativeFundamentalClass.Triple

lemma layerZero (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (m q : ℕ) (h : q ≠ m) : IsZero (relativeHomology R M (layer A m) (q : ℤ)) := by
  obtain ⟨e,_⟩ := diskSum R M A m q
  have : Subsingleton (relativeHomology R M (referenceDiskPair.{w} m) (q : ℤ)) :=
    ModuleCat.isZero_iff_subsingleton.mp
      ((P202.Homology.DiskBridge.referenceDiskHomology R M m q).2 h)
  exact ModuleCat.isZero_iff_subsingleton.mpr
    ⟨fun x y => e.symm.injective (Finsupp.ext fun _ => Subsingleton.elim _ _)⟩

private def flatten (m : ℕ) :
    subspacePair (stagePair A (m+1)).subspace (layer A m).subspace ≅ stagePair A m :=
  P202.GoodPairQuotient.pairIsoOfHomeomorph _ _
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,(JointTopology.CWTopology.layer A m).le x.property⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    (fun _ => Iff.rfl)

theorem vanishing : Expected.vanishing.{u,v,w} := by
  intro R _ M _ _ X _ _ A m q hm
  let K := ordinaryFunctor R M
  induction m with
  | zero =>
    let P := stagePair A 0
    have hall (x : P.space) : x ∈ P.subspace := by
      have h : x.val ∈ stage A 0 := x.property
      change x.val ∈ A.carrier
      simpa only [stage,HomotopyExtension.skeletonLT_zero,union_empty] using h
    have : IsIso P.inclusion :=
      ⟨⟨TopCat.ofHom ⟨fun x => ⟨x,hall x⟩,continuous_id.subtype_mk _⟩,rfl,rfl⟩⟩
    exact (HomologicalComplex.homologyFunctor _ _ (q : ℤ)).map_isZero
      (isZero_cokernel_of_epi (K.map P.inclusion))
  | succ m ih =>
    have h : (stagePair A (m+1)).subspace ⊆ (layer A m).subspace := fun _ hx => Or.inl hx
    obtain ⟨hs,_⟩ := (Singular.tripleHomology R M (stage A (m+1)) _ _ h).1
    have hex := (HomologicalComplex.shortExact_of_degreewise_shortExact
      (tripleSequence K h) hs).homology_exact₂ (q : ℤ)
    have hz := ((relativeHomologyFunctor R M (q : ℤ)).mapIso (flatten A m)).isZero_iff.mpr
      (ih (by omega))
    exact hex.isZero_of_both_isZero hz (layerZero A R M m q (by omega))

private lemma stageSubcomplex (m : ℕ) :
    ∃ B : Subcomplex X, B.carrier = stage A m ∧ ∀ n < m, ∀ c, c ∈ B.cells n := by
  let S (n : ℕ) : Set (Cell X n) := {c | c ∈ A.cells n ∨ n < m}
  have e : (⋃ n, ⋃ c : S n, openCell X n c.val) = stage A m := by
    ext x
    simp only [stage,Subcomplex.carrier,skeletonLT,mem_union,mem_iUnion]
    constructor
    · rintro ⟨n,⟨c,hc⟩,hx⟩
      rcases hc with h|h
      · exact Or.inl ⟨n,⟨c,h⟩,hx⟩
      · exact Or.inr ⟨n,h,c,hx⟩
    · rintro (⟨n,c,h⟩|⟨n,hn,c,h⟩)
      · exact ⟨n,⟨c.val,Or.inl c.property⟩,h⟩
      · exact ⟨n,⟨c,Or.inr hn⟩,h⟩
  refine ⟨⟨S,?_⟩,e,fun n hn _ => Or.inr hn⟩
  intro n c hc
  rw [e]
  rcases hc with h|h
  · exact (A.contains_closures n c h).trans subset_union_left
  · have hs : closure (openCell X n c) ⊆ (skeletalSubcomplex X m).carrier :=
      (skeletalSubcomplex X m).contains_closures n c h
    rw [skeletalSubcomplex_carrier] at hs
    exact hs.trans subset_union_right

private def ambient (S : Set X) : TopCat.of S ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

open P202.Homology.CellularComparison in
private lemma ambientIso (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
    (m q : ℕ) (hm : q+2 ≤ m) :
    IsIso ((P202Specs.SingularChains.homologyFunctor R M (q : ℤ)).map (ambient (stage A m))) := by
  obtain ⟨B,he,hc⟩ := stageSubcomplex A m
  rw [← he]
  obtain ⟨C,e,heq⟩ := CWTopology.induced B
  have forward (x : skeletalSpace B m) : x.val.val ∈ skeletonLT X m := by
    have hx := x.property
    simp only [skeletonLT,mem_iUnion,openCell,mem_range] at hx ⊢
    obtain ⟨n,hn,c,z,hz⟩ := hx
    obtain ⟨d,rfl⟩ := (e n).surjective c
    exact ⟨n,hn,d.val,z,(heq n d (interiorInclusion n z)).symm.trans
      (congrArg Subtype.val hz)⟩
  have backward (x : skeletalSpace X m) :
      ∃ y : skeletalSpace B m, y.val.val = x.val := by
    have hx := x.property
    simp only [skeletonLT,mem_iUnion,openCell,mem_range] at hx
    obtain ⟨n,hn,c,z,hz⟩ := hx
    let d : B.cells n := ⟨c,hc n hn c⟩
    refine ⟨⟨interiorMap B n (e n d) z,mem_iUnion.mpr ⟨n,mem_iUnion.mpr
      ⟨hn,mem_iUnion.mpr ⟨e n d,⟨z,rfl⟩⟩⟩⟩⟩,?_⟩
    exact (heq n d (interiorInclusion n z)).trans hz
  choose b hb using backward
  let E : skeletalSpace B m ≃ₜ skeletalSpace X m :=
    { toFun := fun x => ⟨x.val.val,forward x⟩
      invFun := b
      left_inv := fun x => Subtype.ext (Subtype.ext (hb _))
      right_inv := fun x => Subtype.ext (hb x)
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        apply IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
        apply IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
        exact continuous_subtype_val.congr (fun x => (hb x).symm) }
  let T := P202Specs.SingularChains.homologyFunctor R M (q : ℤ)
  have : IsIso (T.map (skeletonToSpace X m)) := skeletalStabilization X R M q m hm
  have : IsIso (T.map (skeletonToSpace B m)) := skeletalStabilization B R M q m hm
  have : IsIso (T.map (skeletonToSpace B m) ≫ T.map (ambient B.carrier)) := by
    rw [← Functor.map_comp,show skeletonToSpace B m ≫ ambient B.carrier =
      (TopCat.isoOfHomeo E).hom ≫ skeletonToSpace X m from rfl,Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left (T.map (skeletonToSpace B m)) (T.map (ambient B.carrier))

theorem stabilization : Expected.stabilization.{u,v,w} := by
  intro R _ M _ _ X _ _ A m q hm
  let P := stagePair A m
  let Q : Pair.{w} := ⟨TopCat.of X,A.carrier⟩
  let f : P ⟶ Q := toUnion A m
  have : IsIso f.restrict := by
    let g : Q.sub ⟶ P.sub := TopCat.ofHom
      ⟨fun x => ⟨⟨x.val,Or.inl x.property⟩,x.property⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    exact ⟨⟨g,rfl,rfl⟩⟩
  let K := ordinaryFunctor R M
  let hs (D : Pair.{w}) := HomologicalComplex.shortExact_of_degreewise_shortExact
    (P202Specs.RelativeSingularChains.sequence K D)
    (P202.RelativeSingularChains.sequence_shortExact (ordinaryFunctor R M) D)
  change IsIso (homologyMap (relativeMap K f) (q : ℤ))
  apply HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃
    (sequenceMap K f) (hs P) (hs Q) (q : ℤ)
  · change Epi ((P202Specs.SingularChains.homologyFunctor R M (q : ℤ)).map f.restrict)
    infer_instance
  · exact ambientIso A R M m q hm
  · intro i _
    change IsIso ((P202Specs.SingularChains.homologyFunctor R M i).map f.restrict)
    infer_instance
  · intro i hi
    change i + 1 = (q : ℤ) at hi
    change Mono ((P202Specs.SingularChains.homologyFunctor R M i).map (ambient (stage A m)))
    by_cases h : i < 0
    · exact (P202.SingularChains.ordinary_negative_homology R M _ i h).mono _
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
    have := ambientIso A R M m n (by omega)
    infer_instance

end JointTopology.CellQuotients
