import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Excision
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import Mathlib.Topology.UrysohnsLemma
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionTools
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelWeak
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Tubes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativeCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KernelGenerators
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TubeTarget
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TubeAdapted
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TubeModels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TubeBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TubeLocalKernels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TubeCenterImages

section
open Set Topology Filter
open scoped unitInterval
noncomputable section
namespace IndexGeometry.TOP08.Tubes.Track
open P202.JordanBrouwer
set_option maxHeartbeats 1000000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def wall (A : Set X) : Set (I × X) := {p | p.1 = 0 ∨ p.2 ∈ A}

lemma basePatch (A V : Set X) [ContractibleSpace V] {b : I} (hb : 0 < b) :
    ContractibleSpace (Subtype.val ⁻¹' (Iio b ×ˢ V) : Set (wall A)) := by
  let W := (Subtype.val ⁻¹' (Iio b ×ˢ V) : Set (wall A))
  let down : C(W,V) := ⟨fun z => ⟨z.val.val.2,z.property.2⟩,
    continuous_subtype_val.subtype_val.snd.subtype_mk _⟩
  let up : C(V,W) := ⟨fun x => ⟨⟨(0,x.val),Or.inl rfl⟩,hb,x.property⟩,
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  have H : (ContinuousMap.id W).Homotopy (up.comp down) := by
    let v := fun z : I × W => (σ z.1 * z.2.val.val.1,z.2.val.val.2)
    have hv (z) : v z ∈ wall A := by
      rcases z.2.val.property with hz | hz
      · exact Or.inl (by change σ _ * _ = _; rw [hz,mul_zero])
      · exact Or.inr hz
    refine ⟨⟨fun z => ⟨⟨v z,hv z⟩,lt_of_le_of_lt unitInterval.mul_le_right
      (show z.2.val.val.1 < b from z.2.property.1),z.2.property.2⟩,?_⟩,?_,?_⟩
    · have hc : Continuous v := by unfold v; fun_prop
      exact (hc.subtype_mk _).subtype_mk _
    · intro z
      apply Subtype.ext
      apply Subtype.ext
      change (σ 0 * z.val.val.1,z.val.val.2) = z.val.val
      rw [unitInterval.symm_zero,one_mul]
    · intro z
      apply Subtype.ext
      apply Subtype.ext
      change (σ 1 * z.val.val.1,z.val.val.2) = (0,z.val.val.2)
      rw [unitInterval.symm_one,zero_mul]
  obtain ⟨x,⟨h⟩⟩ := id_nullhomotopic V
  apply (contractible_iff_id_nullhomotopic W).mpr
  exact ⟨up x,⟨H.trans ((ContinuousMap.Homotopy.refl up).comp
    (h.comp (ContinuousMap.Homotopy.refl down)))⟩⟩

lemma wallLocal [StronglyLocallyContractibleSpace X] (A : Set X)
    [StronglyLocallyContractibleSpace A] : StronglyLocallyContractibleSpace (wall A) := by
  have : StronglyLocallyContractibleSpace I :=
    convex_stronglyLocallyContractible (convex_Icc _ _)
  constructor
  rintro ⟨⟨t,x⟩,hx⟩
  rw [Filter.hasBasis_self]
  intro U hU
  by_cases ht : t = 0
  · subst t
    rw [IsEmbedding.subtypeVal.isInducing.nhds_eq_comap] at hU
    obtain ⟨W,hW,hWU⟩ := Filter.mem_comap.mp hU
    obtain ⟨J,hJ,V,hV,hsub⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨b,hb,hbJ⟩ := exists_Ico_subset_of_mem_nhds hJ ⟨1,zero_lt_one⟩
    obtain ⟨D,⟨hD,hc⟩,hd⟩ := (contractible_basis x).mem_iff.mp hV
    refine ⟨_,?_,basePatch A D hb,?_⟩
    · exact continuous_subtype_val.continuousAt.preimage_mem_nhds
        (prod_mem_nhds_iff.mpr ⟨Iio_mem_nhds hb,hD⟩)
    · exact fun z hz => hWU (hsub ⟨hbJ ⟨bot_le,hz.1⟩,hd hz.2⟩)
  · have hxA : x ∈ A := Or.resolve_left hx ht
    let j : I × A → wall A := fun p => ⟨(p.1,p.2.val),Or.inr p.2.property⟩
    have hj : IsEmbedding j :=
      (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).codRestrict (wall A)
        (fun p => Or.inr p.2.property)
    let y : I × A := (t,⟨x,hxA⟩)
    have hr : range j ∈ 𝓝 (j y) := by
      have ho : IsOpen {z : wall A | z.val.1 ≠ 0} :=
        isOpen_ne_fun continuous_subtype_val.fst continuous_const
      filter_upwards [ho.mem_nhds (show j y ∈ _ from ht)] with z hz
      exact ⟨(z.val.1,⟨z.val.2,Or.resolve_left z.property hz⟩),rfl⟩
    have hpre : j ⁻¹' U ∈ 𝓝 y := hj.continuous.continuousAt.preimage_mem_nhds hU
    obtain ⟨V,⟨hv,hc⟩,hs⟩ := (contractible_basis y).mem_iff.mp hpre
    refine ⟨j '' V,?_,(hj.homeomorphImage V).symm.contractibleSpace,image_subset_iff.mpr hs⟩
    change j '' V ∈ 𝓝 (j y)
    rw [← nhdsWithin_eq_nhds.mpr hr,← hj.map_nhds_eq]
    exact image_mem_map hv

variable [T2Space X] [CompactSpace X] [StronglyLocallyContractibleSpace X]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma wallRetract {e : X → E} (he : IsEmbedding e)
    (A B : Set X) [StronglyLocallyContractibleSpace A]
    (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B) :
    ∃ R : C(I × X,wall A),
      (∀ z : wall A, R z.val = z) ∧ ∀ t x, x ∈ B → (R (t,x)).val = (0,x) := by
  let u := Prod.map (Subtype.val : I → ℝ) e
  have hu : IsEmbedding u := IsEmbedding.subtypeVal.prodMap he
  have hw : IsClosed (wall A) :=
    (isClosed_eq continuous_fst continuous_const).union (ha.preimage continuous_snd)
  have : CompactSpace (wall A) := isCompact_iff_compactSpace.mp hw.isCompact
  let j : wall A → ℝ × E := u ∘ Subtype.val
  have hj : IsEmbedding j := hu.comp IsEmbedding.subtypeVal
  let b := hj.toHomeomorph
  have := wallLocal A
  have : StronglyLocallyContractibleSpace (range j) :=
    b.symm.isOpenEmbedding.stronglyLocallyContractibleSpace
  obtain ⟨N,ho,hin,r,hr⟩ := P202.Duality.compact_locallyContractible_hasOpenNeighborhoodRetraction
    (isCompact_range hj.continuous) StronglyLocallyContractibleSpace.locallyContractible
  have hwN : wall A ⊆ u ⁻¹' N := fun z hz => hin ⟨⟨z,hz⟩,rfl⟩
  obtain ⟨U,V,_,hv,hu',hAV,hs⟩ := generalized_tube_lemma (isCompact_univ (X:=I)) ha.isCompact
    (ho.preimage hu.continuous) (fun z hz => hwN (Or.inr hz.2))
  have sep : Disjoint (Vᶜ ∪ B) A := by
    exact disjoint_left.mpr fun x h hx => h.elim (fun hn => hn (hAV hx))
      (fun hB => disjoint_left.mp hd hx hB)
  obtain ⟨w,h0,h1,hw⟩ := exists_continuous_zero_one_of_isClosed (hv.isClosed_compl.union hb) ha sep
  let c : C(X,I) := ⟨fun x => ⟨w x,hw x⟩,w.continuous.subtype_mk _⟩
  have zero (x) (hx : x ∈ Vᶜ ∪ B) : c x = 0 := Subtype.ext (h0 hx)
  let p : C(I × X,I × X) := ⟨fun z => (z.1 * c z.2,z.2),
    (continuous_fst.mul (c.continuous.comp continuous_snd)).prodMk continuous_snd⟩
  have hp (z) : u (p z) ∈ N := by
    by_cases h : z.2 ∈ V
    · exact hs ⟨hu' (mem_univ _),h⟩
    · exact hwN (Or.inl (show z.1 * c z.2 = 0 by rw [zero _ (Or.inl h),mul_zero]))
  let R : C(I × X,wall A) := ⟨fun z => b.symm (r ⟨u (p z),hp z⟩),
    b.symm.continuous.comp (r.continuous.comp ((hu.continuous.comp p.continuous).subtype_mk _))⟩
  have fixed (z : I × X) (hz : p z ∈ wall A) : (R z).val = p z :=
    congrArg Subtype.val ((congrArg b.symm (hr (b ⟨p z,hz⟩))).trans (b.symm_apply_apply _))
  refine ⟨R,?_,?_⟩
  · intro z
    have eq : p z.val = z.val := by
      refine Prod.ext ?_ rfl
      change z.val.1 * c z.val.2 = z.val.1
      rcases z.property with h | h
      · rw [h,zero_mul]
      · rw [show c z.val.2 = 1 from Subtype.ext (h1 h),mul_one]
    exact Subtype.ext ((fixed _ (eq.symm ▸ z.property)).trans eq)
  · intro t x hx
    have eq : p (t,x) = (0,x) := Prod.ext (show t * c x = 0 by rw [zero _ (Or.inr hx),mul_zero]) rfl
    exact (fixed _ (by rw [eq]; exact Or.inl rfl)).trans eq

lemma extend {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [StronglyLocallyContractibleSpace Z] {e : X → E} (he : IsEmbedding e)
    (B : Set X) (hb : IsClosed B) (j : C(Z,X)) (hj : Function.Injective j)
    (hd : ∀ z, j z ∉ B) (f : C(X,Y)) (T : C(I × Z,Y)) (h0 : ∀ z, T (0,z) = f (j z)) :
    ∃ (g : C(X,Y)) (H : f.Homotopy g), (∀ t z, H (t,j z) = T (t,z)) ∧
      (∀ t x, x ∈ B → H (t,x) = f x) := by
  have h := j.continuous.isClosedEmbedding hj
  have : StronglyLocallyContractibleSpace (range j) :=
    h.isEmbedding.toHomeomorph.symm.isOpenEmbedding.stronglyLocallyContractibleSpace
  obtain ⟨R,rfix,rbd⟩ := wallRetract he (range j) B h.isClosed_range hb
    (disjoint_left.mpr (by rintro _ ⟨z,rfl⟩; exact hd z))
  let A := wall (range j)
  let a : C(X,A) := ⟨fun x => ⟨(0,x),Or.inl rfl⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩
  let b : C(I × Z,A) := ⟨fun z => ⟨(z.1,j z.2),Or.inr (mem_range_self _)⟩,
    (continuous_fst.prodMk (j.continuous.comp continuous_snd)).subtype_mk _⟩
  let p : C(X ⊕ (I × Z),A) := ⟨Sum.elim a b,a.continuous.sumElim b.continuous⟩
  let q : C(X ⊕ (I × Z),Y) := ⟨Sum.elim f T,f.continuous.sumElim T.continuous⟩
  have hp : IsQuotientMap p := by
    refine p.continuous.isClosedMap.isQuotientMap p.continuous ?_
    rintro ⟨⟨t,x⟩,hx⟩
    change t = 0 ∨ x ∈ range j at hx
    rcases hx with rfl | ⟨z,rfl⟩
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr (t,z),rfl⟩
  have hf : Function.FactorsThrough q p := by
    rintro (x|⟨t,z⟩) (y|⟨s,w⟩) eq
    · exact congrArg f (congrArg (fun v : A => v.val.2) eq)
    · have et : 0 = s := congrArg (fun v : A => v.val.1) eq
      subst s
      exact (congrArg f (show x = j w from congrArg (fun v : A => v.val.2) eq)).trans (h0 w).symm
    · have et : t = 0 := congrArg (fun v : A => v.val.1) eq
      subst t
      exact (h0 z).trans (congrArg f (show j z = y from congrArg (fun v : A => v.val.2) eq))
    · exact congrArg T (Prod.ext (congrArg (fun v : A => v.val.1) eq)
        (hj (congrArg (fun v : A => v.val.2) eq)))
  let L := hp.lift q hf
  have eq (x) : L (p x) = q x := DFunLike.congr_fun (hp.lift_comp q hf) x
  let g : C(X,Y) := ⟨fun x => L (R (1,x)), L.continuous.comp
    (R.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hl (z : A) : L (R z.val) = L z := congrArg L (rfix z)
  refine ⟨g,⟨L.comp R,fun x => (hl (a x)).trans (eq (.inl x)),fun _ => rfl⟩,
    fun t z => (hl (b (t,z))).trans (eq (.inr (t,z))),?_⟩
  intro t x hx
  exact (congrArg L (show R (t,x) = a x from Subtype.ext (rbd t x hx))).trans (eq (.inl x))

end IndexGeometry.TOP08.Tubes.Track

end
end

section
open Topology Set Filter
noncomputable section
namespace IndexGeometry.TOP08.Tubes.Dom
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
abbrev R (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def Window (n : ℕ) (x : X) : Prop :=
  ∃ (s : Set X), IsOpen s ∧ x ∈ s ∧ ∃ j : s → R n, IsOpenEmbedding j

lemma transport {n : ℕ} (hn : 1 ≤ n) {f : Z → X} {g : Z → Y} (hf : IsEmbedding f)
    (hg : IsEmbedding g) (z : Z) (hx : Window n (f z)) (hy : Window n (g z))
    (hr : range f ∈ 𝓝 (f z)) : range g ∈ 𝓝 (g z) := by
  obtain ⟨U,hU,hx,j,hj⟩ := hx
  obtain ⟨V,hV,hy,k,hk⟩ := hy
  obtain ⟨O,ho,hO,hz⟩ := mem_nhds_iff.mp hr
  let D := f ⁻¹' (O ∩ U) ∩ g ⁻¹' V
  have hd : IsOpen D := ((hO.inter hU).preimage hf.continuous).inter (hV.preimage hg.continuous)
  let w : D := ⟨z,⟨hz,hx⟩,hy⟩
  let a : D → U := fun x => ⟨f x.val,x.property.1.2⟩
  let b : D → V := fun x => ⟨g x.val,x.property.2⟩
  have ha : IsOpenEmbedding a := by
    refine ⟨(hf.comp IsEmbedding.subtypeVal).codRestrict U (fun x : D => x.property.1.2),?_⟩
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,rfl⟩
    have h : range f ∈ 𝓝 (f x.val) := mem_of_superset (hO.mem_nhds x.property.1.1) ho
    have h' : f '' D ∈ 𝓝 (f x.val) := by
      rw [← hf.map_nhds_of_mem _ h]
      exact image_mem_map (hd.mem_nhds x.property)
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds h'] with y hy'
    obtain ⟨v,hv,he⟩ := hy'
    exact ⟨⟨v,hv⟩,Subtype.ext he⟩
  have hb : IsEmbedding b := (hg.comp IsEmbedding.subtypeVal).codRestrict V (fun x : D => x.property.2)
  have h := hj.comp ha
  let e := h.isEmbedding.toHomeomorph
  let l := k ∘ b ∘ e.symm
  have hl : IsEmbedding l := hk.isEmbedding.comp (hb.comp e.symm.isEmbedding)
  have hop := (P202.InvarianceDomain.invarianceDomain n hn _ h.isOpen_range l hl.continuous hl.injective).2.1
  have mem : range l ∈ 𝓝 (k (b w)) := hop.mem_nhds ⟨e w,by simp [l]⟩
  have hv := hk.continuous.continuousAt.preimage_mem_nhds mem
  have hV' := (hV.isOpenEmbedding_subtypeVal.image_mem_nhds).mpr hv
  apply mem_of_superset hV'
  rintro _ ⟨v,⟨u,hu⟩,rfl⟩
  have he : b (e.symm u) = v := hk.injective hu
  exact ⟨_,congrArg Subtype.val he⟩

lemma windowOfMap {n : ℕ} {x : X} {S : Set X} (hs : IsOpen S) (hx : x ∈ S)
    (u : S → R n) (hu : IsEmbedding u) (hr : range u ∈ 𝓝 (u ⟨x,hx⟩)) : Window n x := by
  let V := interior (range u)
  let D := u ⁻¹' V
  have hd : IsOpen D := isOpen_interior.preimage hu.continuous
  let p := Subtype.val (p := fun y => y ∈ S)
  have hp : IsOpenEmbedding p := hs.isOpenEmbedding_subtypeVal
  let b := hp.isEmbedding.homeomorphImage D
  refine ⟨p '' D,hp.isOpenMap _ hd,⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr hr,rfl⟩,
    u ∘ Subtype.val ∘ b.symm,hu.comp (IsEmbedding.subtypeVal.comp b.symm.isEmbedding),?_⟩
  suffices h : range (u ∘ Subtype.val ∘ b.symm) = V by rw [h]; exact isOpen_interior
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact (b.symm z).property
  · intro hy
    obtain ⟨z,rfl⟩ := interior_subset (s := range u) hy
    exact ⟨b ⟨z,hy⟩,by simp⟩

lemma chartInterior {n : ℕ} {H : Type} [TopologicalSpace H]
    [ChartedSpace H X] (M : ModelWithCorners ℝ (Fin n → ℝ) H) (x : X)
    (hx : x ∈ M.interior X) : Window n x := by
  let c := chartAt H x
  let v : c.source → (Fin n → ℝ) := M ∘ Subtype.val ∘ c.toHomeomorphSourceTarget
  have hv : IsEmbedding v := M.isClosedEmbedding.isEmbedding.comp
    (IsEmbedding.subtypeVal.comp c.toHomeomorphSourceTarget.isEmbedding)
  let L : (Fin n → ℝ) ≃L[ℝ] R n := ContinuousLinearEquiv.ofFinrankEq (by simp [R])
  refine windowOfMap c.open_source (mem_chart_source H x) (L ∘ v)
    (L.toHomeomorph.isEmbedding.comp hv) ?_
  rw [range_comp]
  apply L.toHomeomorph.isOpenEmbedding.image_mem_nhds.mpr
  have hn : (extChartAt M x).target ∈ 𝓝 (extChartAt M x x) :=
    mem_interior_iff_mem_nhds.mp (M.isInteriorPoint_iff.mp hx)
  apply mem_of_superset hn
  intro y hy
  exact ⟨⟨(extChartAt M x).symm y,by simpa [c,extChartAt_source] using (extChartAt M x).map_target hy⟩,(extChartAt M x).right_inv hy⟩

abbrev S (k : ℕ) := ↥(Metric.sphere (0 : R (k+1)) 1)

lemma productWindow {k r : ℕ} (z : S k × R r) : Window (k+r) z := by
  let U := {x : S k | x ≠ -z.1}
  have hu : IsOpen U := isOpen_ne
  let c : U ≃ₜ R k := P202.AlexanderDuality.spherePuncturedHomeomorph k (-z.1)
  let L : (R k × R r) ≃L[ℝ] R (k+r) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [R,Module.finrank_prod])
  let b := (Homeomorph.Set.prod U (univ : Set (R r))).trans
    ((c.prodCongr (Homeomorph.Set.univ _)).trans L.toHomeomorph)
  exact ⟨_,hu.prod isOpen_univ,⟨ne_neg_of_mem_unit_sphere ℝ z.1,mem_univ _⟩,b,b.isOpenEmbedding⟩

abbrev D (r : ℕ) := ↥(Metric.closedBall (0 : R r) 1)

lemma diskRange {k r : ℕ} {a : S k × D r → X} (ha : IsEmbedding a)
    (hd : 1 ≤ k+r) (z : S k × D r) (hx : Window (k+r) (a z)) :
    range a ∈ 𝓝 (a z) ↔ dist z.2.val 0 < 1 := by
  let b := Prod.map (id : S k → S k) (Subtype.val : D r → R r)
  have hb : IsEmbedding b := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hr : range b = Prod.snd ⁻¹' Metric.closedBall (0 : R r) 1 :=
    Set.ext fun p => ⟨by rintro ⟨x,rfl⟩; exact x.2.property,fun h => ⟨(p.1,⟨p.2,h⟩),rfl⟩⟩
  have hw := productWindow (b z)
  constructor
  · intro h
    have h' := transport hd ha hb z hx hw h
    rw [hr] at h'
    have hh : Metric.closedBall (0 : R r) 1 ∈ 𝓝 z.2.val :=
      (continuous_const.prodMk continuous_id : Continuous (fun v : R r => (z.1,v))).continuousAt.preimage_mem_nhds h'
    rw [← mem_interior_iff_mem_nhds,interior_closedBall _ one_ne_zero] at hh
    exact hh
  · intro h
    apply transport hd hb ha z hw hx
    rw [hr]
    exact continuous_snd.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds_of_mem (show (b z).2 ∈ Metric.ball (0 : R r) 1 from h))

lemma individual {m : ℕ} {a : Fin m × Z → X} (ha : IsEmbedding a)
    (i : Fin m) (z : Z) :
    range a ∈ 𝓝 (a (i,z)) ↔ range (fun p => a (i,p)) ∈ 𝓝 (a (i,z)) := by
  constructor
  · intro h
    rw [← ha.map_nhds_of_mem _ h]
    apply Filter.mem_map.mpr
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((isOpen_discrete ({i} : Set (Fin m))).mem_nhds (Set.mem_singleton i))] with p hp
    exact ⟨p.2,congrArg a (Prod.ext (show i = p.1 from Eq.symm hp) rfl)⟩
  · exact fun h => mem_of_superset h (by rintro _ ⟨p,rfl⟩; exact ⟨(i,p),rfl⟩)
end IndexGeometry.TOP08.Tubes.Dom

end
end

noncomputable section
namespace IndexGeometry.TOP08.Tubes
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec SimpleMaps KernelSpec TubeSpec
set_option maxHeartbeats 1000000
open Set Topology in
theorem pieces : TubeSpec.pieces := by
  intro M m k r a dim hd hi
  let j : C(Fin m × Face (k+1) r,M) := ⟨fun z => attach (a z.1) z.2,
    continuous_prod_of_discrete_left.mpr fun i => (a i).embedded.continuous⟩
  have hj := j.continuous.isClosedEmbedding hi
  have hc : IsClosed (unionTubes a) := hj.isClosed_range
  have eq (i) (p : Face (k+1) r) :
      attach (a i) p ∈ exterior a ↔ dist p.2.val 0 = 1 := by
    have hw := Dom.chartInterior M.model (attach (a i) p) ((a i).inside p)
    rw [dim] at hw
    have h := (Dom.individual hj.isEmbedding i p).trans
      (Dom.diskRange (a := attach (a i)) (a i).embedded hd p hw)
    rw [exterior,closure_compl,Set.mem_compl_iff,mem_interior_iff_mem_nhds]
    have le : dist p.2.val 0 ≤ 1 := p.2.property
    exact (not_congr h).trans (not_lt.trans ⟨le.antisymm,fun e => e.ge⟩)
  have inter : unionTubes a ∩ exterior a = seam a := by
    ext x
    constructor
    · rintro ⟨⟨⟨i,p⟩,rfl⟩,hv⟩
      exact ⟨(i,p.1,⟨p.2.val,(eq i p).mp hv⟩),rfl⟩
    · rintro ⟨⟨i,u,v⟩,rfl⟩
      exact ⟨⟨(i,u,rim v),rfl⟩,(eq i (u,rim v)).mpr v.property⟩
  have sep : Disjoint (bd M) (unionTubes a) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨z,rfl⟩
    exact (M.model.isBoundaryPoint_iff_not_isInteriorPoint _).mp hx ((a z.1).inside z.2)
  refine ⟨hc,isClosed_closure,?_,inter,?_,?_,sep,eq⟩
  · exact Set.eq_univ_of_forall fun x => (em (x ∈ unionTubes a)).imp_right fun h => subset_closure h
  · rw [frontier,hc.closure_eq,← inter,exterior,closure_compl]
    rfl
  · exact fun _ h => subset_closure (Set.disjoint_left.mp sep h)

section Radial
open Set Topology
variable {r : ℕ}

private def scale (t : Time) (v : Disk r) := 1 - t.val + t.val * ‖v.val‖

private lemma scale_le (t : Time) (v : Disk r) : ‖v.val‖ ≤ scale t v := by
  have h : ‖v.val‖ ≤ 1 := by simpa using Metric.mem_closedBall.mp v.property
  unfold scale
  nlinarith [t.property.2]

private def push (t : Time) (v : Disk r) (h : v.val ≠ 0) : Disk r :=
  ⟨(scale t v)⁻¹ • v.val, by
    have hp := (norm_pos_iff.mpr h).trans_le (scale_le t v)
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact scale_le t v⟩

private lemma push_ne (t : Time) (v : Disk r) (h : v.val ≠ 0) : (push t v h).val ≠ 0 :=
  smul_ne_zero (inv_ne_zero ((norm_pos_iff.mpr h).trans_le (scale_le t v)).ne') h

private lemma push_end (v : Disk r) (h : v.val ≠ 0) : dist (push 1 v h).val 0 = 1 := by
  simp [push,scale,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private lemma push_fixed (t : Time) (v : Disk r) (h : v.val ≠ 0)
    (e : dist v.val 0 = 1) : push t v h = v := by
  rw [dist_zero_right] at e
  ext1
  simp [push,scale,e]

private lemma paste {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (ha : IsClosed A) (hb : IsClosed B) (hc : A ∪ B = univ)
    (f : C(A,Y)) (g : C(X,Y)) (he : ∀ x : A, x.val ∈ B → f x = g x.val) :
    ∃ H : C(X,Y), (∀ x : A, H x.val = f x) ∧ ∀ x ∈ B, H x = g x := by
  classical
  let h := fun x => if hx : x ∈ A then f ⟨x,hx⟩ else g x
  have hA (x : A) : h x.val = f x := dite_eq_left x.property
  have hB : EqOn h g B := by
    intro x hx
    unfold h
    split
    · exact he _ hx
    · rfl
  have ca : ContinuousOn h A := by
    rw [continuousOn_iff_continuous_domRestrict,show A.domRestrict h = f by funext x; exact hA x]
    exact f.continuous
  have cc := ca.union_of_isClosed (g.continuous.continuousOn.congr hB) ha hb
  rw [hc,continuousOn_univ] at cc
  exact ⟨⟨h,cc⟩,hA,fun _ hx => hB hx⟩

theorem radialRetraction : TubeSpec.radialRetraction := by
  intro M m k r a dim hd hi
  obtain ⟨hu,hv,cover,_,_,_,_,edge⟩ := pieces a dim hd hi
  have ext : exterior a ⊆ (centres a)ᶜ := by
    rintro _ h ⟨⟨i,u⟩,rfl⟩
    have e := (edge i (u,center r)).mp h
    exact zero_ne_one ((dist_self _).symm.trans e)
  let Z := Fin m × Face (k+1) r
  let j : C(Z,M) := ⟨fun z => attach (a z.1) z.2,
    continuous_prod_of_discrete_left.mpr fun i => (a i).embedded.continuous⟩
  have hj := (j.continuous.isClosedEmbedding hi).isEmbedding
  have nz (z : Z) : j z ∉ centres a ↔ z.2.2.val ≠ 0 := by
    constructor
    · intro h e
      refine h ⟨(z.1,z.2.1),?_⟩
      change j (z.1,z.2.1,CoreSpec.center r) = j z
      exact congrArg j (Prod.ext rfl (Prod.ext rfl (Subtype.ext e.symm)))
    · rintro h ⟨⟨i,u⟩,e⟩
      change j (i,u,CoreSpec.center r) = j z at e
      exact h (congrArg (fun p : Z => p.2.2.val) (hj.injective e.symm))
  let X := Time × ↥((centres a)ᶜ)
  let g : C(X,M) := ⟨fun x => x.2.val,continuous_subtype_val.comp continuous_snd⟩
  let A := g ⁻¹' unionTubes a
  let B := g ⁻¹' exterior a
  have hc : A ∪ B = univ := by rw [← preimage_union,cover,preimage_univ]
  let w : C(A,range j) := ⟨fun x => ⟨g x.val,x.property⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let z : C(A,Z) := ⟨_,hj.toHomeomorph.symm.continuous.comp w.continuous⟩
  have ez (x : A) : j (z x) = g x.val :=
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply (w x))
  have hn (x : A) : (z x).2.2.val ≠ 0 :=
    (nz _).mp (by rw [ez]; exact x.val.2.property)
  let v (x : A) := push x.val.1 (z x).2.2 (hn x)
  have cv : Continuous v := by
    apply Continuous.subtype_mk
    have ct : Continuous (fun x : A => x.val.1.val) :=
      continuous_subtype_val.comp continuous_subtype_val.fst
    have cd := continuous_subtype_val.comp z.continuous.snd.snd
    exact (((continuous_const.sub ct).add (ct.mul cd.norm)).inv₀
      (fun x => ((norm_pos_iff.mpr (hn x)).trans_le (scale_le x.val.1 _)).ne')).smul cd
  let f : C(A,M) := ⟨fun x => j ((z x).1,(z x).2.1,v x),
    j.continuous.comp (z.continuous.fst.prodMk (z.continuous.snd.fst.prodMk cv))⟩
  have fix (x : A) (hx : x.val ∈ B) : f x = g x.val := by
    have he := (edge (z x).1 (z x).2).mp (show j (z x) ∈ exterior a by rw [ez]; exact hx)
    have e : v x = (z x).2.2 := push_fixed _ _ _ he
    change j (_,_,v x) = _
    rw [e]
    exact ez x
  obtain ⟨H,hA,hB⟩ := paste (hu.preimage g.continuous) (hv.preimage g.continuous) hc f g fix
  have cases' (x : X) : x ∈ A ∨ x ∈ B := show x ∈ A ∪ B by rw [hc]; exact mem_univ _
  refine ⟨ext,H,?_,?_,?_,fun t x hx => hB (t,x) hx,?_⟩
  · intro x
    rcases cases' (0,x) with h|h
    · let p : A := ⟨(0,x),h⟩
      have e : v p = (z p).2.2 := by
        ext1
        simp [v,push,scale,p]
      refine (hA p).trans ?_
      change j ((z p).1,(z p).2.1,v p) = _
      rw [e]
      exact ez p
    · exact hB _ h
  · intro x
    rcases cases' (1,x) with h|h
    · let p : A := ⟨(1,x),h⟩
      rw [show H (1,x) = f p from hA p]
      exact (edge (z p).1 ((z p).2.1,v p)).mpr (push_end _ (hn p))
    · rw [hB _ h]
      exact h
  · intro t x
    rcases cases' (t,x) with h|h
    · let p : A := ⟨(t,x),h⟩
      rw [show H (t,x) = f p from hA p]
      exact (nz ((z p).1,(z p).2.1,v p)).mpr (push_ne _ _ (hn p))
    · rw [hB _ h]
      exact x.property

  · intro t x i p e
    let b : A := ⟨(t,x),⟨(i,p),e.symm⟩⟩
    have eq : z b = (i,p) := hj.injective ((ez b).trans e)
    refine ⟨((z b).2.1,v b),(hA b).trans ?_⟩
    change attach (a (z b).1) _ = _
    rw [eq]

end Radial

open Set in
theorem coverExcision : TubeSpec.coverExcision := by
  intro M m k r a dim hd hi Y ty g b hg B hB π P Z
  obtain ⟨_,_,hc,hs,_,hb,_,_⟩ := pieces a dim hd hi
  obtain ⟨he,H,h0,h1,hn,hfix,hstay⟩ := radialRetraction a dim hd hi
  have cp : Continuous π := continuous_subtype_val.fst
  let j : C(Fin m × Face (k+1) r,M) := ⟨fun z => attach (a z.1) z.2,
    continuous_prod_of_discrete_left.mpr fun i => (a i).embedded.continuous⟩
  have closed : IsClosed (centres a) :=
    (isCompact_range (j.continuous.comp (continuous_fst.prodMk
      (continuous_snd.prodMk (continuous_const (y := center r)))))).isClosed
  have sub : centres a ⊆ interior (unionTubes a) := by
    intro x hx
    by_contra h
    exact he (show x ∈ exterior a by rw [exterior,closure_compl]; exact h) hx
  have op : IsOpen (π ⁻¹' interior (unionTubes a)) := isOpen_interior.preimage cp
  have cl : closure Z ⊆ interior P.subspace := by
    rw [show closure Z = Z from (closed.preimage cp).closure_eq]
    exact (preimage_mono sub).trans (interior_maximal
      (fun _ hx => Or.inl (interior_subset hx)) op)
  refine ⟨subset_closure.trans (cl.trans interior_subset),cl,?_,he,?_,?_⟩
  · exact fun R _ n => P202.Excision.isomorphism R _ n
  · rw [inter_union_distrib_left,inter_comm _ (unionTubes a),hs,inter_eq_self_of_subset_right (hB.trans hb)]
  let X := ↥(Zᶜ)
  let w : C(X,↥((centres a)ᶜ)) := ⟨fun x => ⟨π x.val,x.property⟩,
    (cp.comp continuous_subtype_val).subtype_mk _⟩
  have fixedImage (t : Time) (x : X) : g (H (t,w x)) = g (π x.val) := by
    rcases (show π x.val ∈ unionTubes a ∪ exterior a by rw [hc]; exact mem_univ _) with
      ⟨⟨i,p⟩,e⟩|h
    · obtain ⟨q,hq⟩ := hstay t (w x) i p e.symm
      rw [hq,← e]
      exact hg _ _ _
    · rw [hfix t (w x) h]
      rfl
  let L : C(Time × X,DeckSpec.Space g b) :=
    ⟨fun u => ⟨(H (u.1,w u.2),u.2.val.val.2),(fixedImage _ _).trans u.2.val.property⟩,
      ((H.continuous.comp (continuous_fst.prodMk (w.continuous.comp continuous_snd))).prodMk
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).snd).subtype_mk _⟩
  refine ⟨L,fun x => Subtype.ext (Prod.ext (h0 (w x)) rfl),fun x => h1 (w x),
    fun t x => hn t (w x),fun t x h => Subtype.ext (Prod.ext (hfix t (w x) h) rfl),
    ?_,fun _ _ => rfl,?_⟩
  · rintro t x (⟨⟨i,p⟩,e⟩|h)
    · obtain ⟨q,hq⟩ := hstay t (w x) i p e.symm
      exact Or.inl ⟨(i,q),hq.symm⟩
    · exact Or.inr (show H (t,w x) ∈ B by rw [hfix t (w x) (hb (hB h))]; exact h)
  · intro t x y e
    exact congrArg (fun z => H (t,z)) (show w x = w y from Subtype.ext e)


theorem framed : TubeSpec.framed := by
  intro X A k hk R m c
  have h := RelativeCore.realization R (k+1) (by omega) (by omega) m c
  rw [show 2*k+1-(k+1-1) = k+1 by omega] at h
  choose l hl using h.1
  let D := fun i => (hl i).some
  obtain ⟨a,O,ho,hb,ha,hi,hx⟩ := h.2 l D
  exact ⟨a,O,ho,hb,ha,hi,fun i => ⟨l i,D i,hx i⟩⟩

variable {G : Type} [Group G] {A K R : Chains G}

lemma project (s : Seq A K R) (i : ℤ) (a : A.V i) (b : R.V i) :
    s.quot.app i (s.e i (a,b)) = b := by
  change ((s.e i).symm (s.e i (a,b))).2 = b
  rw [LinearEquiv.symm_apply_apply]

lemma liftKernel (s : Seq A K R) (i : ℤ) (x : K.V i) (h : s.quot.app i x = 0) :
    ∃ a, x = s.e i (a,0) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (s.e i).surjective x
  rw [project] at h
  exact ⟨a, by rw [h]⟩

lemma detectCycle (s : Seq A K R) (i : ℤ) (a : A.V (i+1))
    (h : K.d i (s.e (i+1) (a,0)) = 0) : A.d i a = 0 := by
  rw [s.inc, ← map_zero (s.e i)] at h
  exact congrArg Prod.fst ((s.e i).injective h)

lemma quotientFills (s : Seq A K R) (j : ℤ) (ha : Fills A j)
    (ho : Onto s (j+1)) : Fills R (j+1) := by
  intro z hz
  let x := s.e (j+1+1) (0,z)
  have hx : s.quot.app (j+1+1) x = z := project s _ _ _
  obtain ⟨a,ea⟩ := liftKernel s (j+1) (K.d (j+1) x) (by rw [← s.quot.comm,hx,hz])
  obtain ⟨b,hb⟩ := ha a (detectCycle s j a (by rw [← ea,K.dd]))
  obtain ⟨c,w,_,hw⟩ := ho (x - s.e (j+1+1) (b,0)) (by rw [map_sub,s.inc,hb,ea,sub_self])
  have e := congrArg (s.quot.app (j+1+1)) hw
  rw [map_sub,hx,project,sub_zero,map_add,project,zero_add,← s.quot.comm] at e
  exact ⟨_,e.symm⟩

lemma middleFills (s : Seq A K R) (i : ℤ) (ha : Fills A i)
    (hr : Fills R i) : Fills K i := by
  intro x hx
  obtain ⟨w,hw⟩ := hr (s.quot.app (i+1) x) (by rw [s.quot.comm,hx,map_zero])
  let y := s.e (i+1+1) (0,w)
  have hy : s.quot.app (i+1+1) y = w := project s _ _ _
  obtain ⟨a,ea⟩ := liftKernel s (i+1) (x - K.d (i+1) y)
    (by rw [map_sub,← s.quot.comm,hy,hw,sub_self])
  obtain ⟨b,hb⟩ := ha a (detectCycle s i a (by rw [← ea,map_sub,hx,K.dd,sub_zero]))
  exact ⟨s.e (i+1+1) (b,0) + y, by rw [map_add,s.inc,hb,← ea,sub_add_cancel]⟩

lemma transferFills (p : Map K R) (hp : torsion p 0) (i : ℤ) (h : Fills K i) :
    Fills R i := by
  obtain ⟨g,_,H,e⟩ := (torsionExistsIff p).mp ⟨0,hp⟩
  intro x hx
  obtain ⟨y,hy⟩ := h (g.app (i+1) x) (by rw [g.comm,hx,map_zero])
  refine ⟨p.app (i+1+1) y + H (i+1) x, ?_⟩
  rw [map_add,p.comm,hy]
  have eq := e i x
  rw [hx,map_zero,add_zero] at eq
  exact eq.symm

theorem ranges : TubeSpec.ranges := by
  intro G inst U K R S B L D C E k u s f l del hf hu hs hk ho
  have hd := Kernel.deletionProof f hf l del
  have hr : ∀ i, i+1 ≤ k → Fills R i := by
    intro i hi
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
    apply quotientFills u j (hu j (by omega))
    rcases hi.eq_or_lt with e | lt
    · exact ho _ e
    · intro x hx
      obtain ⟨w,hw⟩ := hk _ lt x hx
      exact ⟨0,w,map_zero _, by rw [hw,show ((0 : U.V (j+1+1)),(0 : R.V (j+1+1))) = 0 from rfl,
        map_zero,zero_add]⟩
  exact ⟨hd,fun i hi => transferFills _ hd i (hr i hi),
    fun i hi => middleFills s i (hs i hi) (hr i hi.le)⟩

open JointTopology.Homotopy HRel.Spec C1_2.Spec KernelGeneratorsSpec
open P202.Topology.MappingCylinder
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false

lemma diskOfCube {X : TopCat.{0}} {ξ : Oriented X} {k n : ℕ} {P : Representative n ξ}
    {x : P.M} (d : HMarkedDisk.Spec.Chart k) (hd : HMarkedDisk.Spec.good d)
    (a : relativeCube k _ (base P.f x)) : ∃ c : ClassData P (k+1), Represents d a c := by
  let F := HMarkedDisk.Spec.forget d a
  have h := (HMarkedDisk.comparison k d hd _ _ _).1 a
  let b := (bottom_closedEmbedding P.f).isEmbedding.toHomeomorph
  let u : C(Sphere (k+1),Set.range (bottom P.f)) :=
    ⟨fun z => ⟨F (rim z),h.2 (show rim z ∈ HMarkedDisk.Spec.rim k from z.property)⟩,
      (F.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  let v : C(Sphere (k+1),P.M) := ⟨fun z => b.symm (u z),b.symm.continuous.comp u.continuous⟩
  have hv (z) : bottom P.f (v z) = F (rim z) :=
    congrArg Subtype.val (b.apply_symm_apply (u z))
  refine ⟨⟨v,(retract P.f).comp F,?_⟩,fun _ => rfl,hv⟩
  intro z
  exact congrArg (retract P.f) (hv z).symm

theorem generatingDisks : TubeSpec.generatingDisks := by
  intro X ξ k P x G inst K e hf
  obtain ⟨m,s,hs⟩ := Module.Finite.exists_fin (R:=ℤ[G]) (M:=homology K k)
  let t : Fin (m+1) → homology K k := Fin.cons (α:=fun _ => homology K k) 0 s
  let a := fun i => (e.symm (t i)).out
  have ha (i) : e (cls (a i)) = t i := (congrArg e (Quotient.out_eq _)).trans (e.apply_symm_apply _)
  obtain ⟨d,hd⟩ := HMarkedDisk.charts k
  choose c hc using fun i => diskOfCube (P:=P) d hd (a i)
  refine ⟨m+1,d,a,c,by omega,hd,?_,hc⟩
  apply top_unique
  rw [← hs]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ, (ha i.succ).trans (by simp [t])⟩

theorem contract : TubeSpec.contract := by
  intro X Y ξ n q r l P c D a E j y p
  let m : C(Face q r,Y) := (j.comp P.f).comp (c.e.comp ContinuousMap.fst)
  let b := ContinuousMap.const (Face q r) (j (c.g (center q)))
  let h : b.Homotopy m := by
    refine ⟨⟨fun z => j (c.g (RelativeCore.shrink q (z.1,rim z.2.1))),
      j.continuous.comp (c.g.continuous.comp ((RelativeCore.shrink q).continuous.comp
        (continuous_fst.prodMk (continuous_snd.fst.subtype_val.subtype_mk _))))⟩,?_,?_⟩
    · intro z
      exact congrArg (j.comp c.g) (RelativeCore.shrink_zero _)
    · intro z
      exact congrArg j ((congrArg c.g (RelativeCore.shrink_one _)).trans (c.matchesRim z.1))
  let v : m.Homotopy (j.comp (P.f.comp (⟨attach a,a.embedded.continuous⟩ : C(Face q r,P.M)))) :=
    ⟨(j.comp P.f).comp E.H,fun z => congrArg (j.comp P.f) (E.start z),
      fun z => congrArg (j.comp P.f) (E.finish z)⟩
  let w : b.Homotopy (ContinuousMap.const _ y) :=
    ⟨⟨fun z => p z.1,p.continuous.comp continuous_fst⟩,fun _ => p.source,fun _ => p.target⟩
  exact ⟨v.symm.trans (h.symm.trans w),v,h,w,fun _ => rfl,
    fun z => ⟨RelativeCore.shrink q (z.1,rim z.2.1),rfl,rfl⟩,fun _ => rfl,fun _ => rfl⟩

lemma fills_iff (C : Chains G) (i : ℤ) :
    Fills C i ↔ Subsingleton (homology C (i+1)) :=
  (TubeLocalKernels.vanishes_iff C i).symm

section Expansion
open P202.Cellular P202.Topology Set Topology

@[instance_reducible] def points (m : ℕ) : CWStructure (Fin m) := by
  letI : CellStructure (Fin m) :=
    ⟨fun n => {i : Fin m // n = 0},fun _ i => ContinuousMap.const _ i.val⟩
  have pt : OpenDisk 0 := ⟨0,Metric.mem_ball_self zero_lt_one⟩
  refine cwStructureOfWeak ?_ ?_ ?_ ?_ ?_ ?_
  · intro n c
    obtain ⟨i,rfl⟩ := c
    exact IsEmbedding.of_subsingleton _
  · rintro ⟨n,⟨i,rfl⟩⟩ _ ⟨k,⟨j,rfl⟩⟩ _ ne
    apply disjoint_left.mpr
    rintro z ⟨a,ha⟩ ⟨b,hb⟩
    have e : i = j := ha.trans hb.symm
    subst j
    exact ne rfl
  · exact eq_univ_of_forall fun i => mem_iUnion₂.mpr ⟨0,⟨i,rfl⟩,pt,rfl⟩
  · rintro n ⟨i,rfl⟩ z _
    have h := z.property
    rw [Metric.mem_sphere,Subsingleton.elim z.val 0,dist_self] at h
    exact (zero_ne_one h).elim
  · rintro n ⟨i,rfl⟩
    classical
    refine ⟨{⟨0,⟨i,rfl⟩⟩},?_⟩
    rintro _ ⟨z,rfl⟩
    exact mem_iUnion₂.mpr ⟨⟨0,⟨i,rfl⟩⟩,Finset.mem_singleton_self _,pt,rfl⟩
  · intro B
    exact ⟨fun h n c => h.preimage (characteristic _ n c).continuous,
      fun _ => isClosed_discrete _⟩

variable {X : Type} [TopologicalSpace X] [CWStructure X]

lemma vertex [Nonempty X] : ∃ x : X, x ∈ skeleton X 0 := by
  let := points 1
  let j : C(Fin 1,X) := ContinuousMap.const _ (Classical.arbitrary X)
  obtain ⟨g,hg,_⟩ := cellularApproximation (emptySubcomplex (Fin 1)) j
    (by intro n x hx; simpa using hx.1)
  exact ⟨g 0,hg 0 (mem_iUnion₂.mpr ⟨0,le_rfl,mem_iUnion.mpr
    ⟨⟨0,rfl⟩,⟨0,Metric.mem_ball_self zero_lt_one⟩,rfl⟩⟩)⟩

lemma topBoundary {W : Type} [TopologicalSpace W] [CWStructure W]
    (f : C(W,X)) (hf : IsCellular f) (A : Subcomplex X) :
    letI := Cells.cwStructure f hf
    ∃ B : Subcomplex (Space f), B.carrier = top f '' A.carrier := by
  let := Cells.cwStructure f hf
  let L := fun n => {c : Cell (Space f) n | ∃ d : A.cells n, c = CellLabel.top d.val}
  have eq : (⋃ n, ⋃ c : L n, openCell (Space f) n c.val) = top f '' A.carrier := by
    ext z
    constructor
    · intro h
      obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp h
      obtain ⟨d,hd⟩ := c.property
      rw [hd] at hc
      erw [Cells.openCell_top] at hc
      obtain ⟨y,hy,rfl⟩ := hc
      exact ⟨y,mem_iUnion₂.mpr ⟨n,d,hy⟩,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨n,d,hd⟩ := mem_iUnion₂.mp hy
      refine mem_iUnion₂.mpr ⟨n,⟨CellLabel.top d.val,d,rfl⟩,?_⟩
      exact (Cells.openCell_top f n d.val).symm ▸ (show top f y ∈ top f '' openCell X n d.val from
        ⟨y,hd,rfl⟩)
  refine ⟨⟨L,?_⟩,eq⟩
  rintro n c ⟨d,rfl⟩
  rw [eq]
  erw [Cells.openCell_top]
  exact (top_closedEmbedding f).closure_image_eq _ ▸
    image_mono (A.contains_closures n d.val d.property)

lemma finiteCylinder {W : Type} [TopologicalSpace W] [CWStructure W]
    [Finite (Σ n, Cell W n)] [Finite (Σ n, Cell X n)]
    (f : C(W,X)) (hf : IsCellular f) :
    letI := Cells.cwStructure f hf
    Finite (Σ n, Cell (Space f) n) := by
  let := Cells.cwStructure f hf
  let a : (Σ n, Cell W n) → (Σ n, Cell (Space f) n) :=
    fun p => ⟨_,CellLabel.bottom p.2⟩
  let b : (Σ n, Cell W n) → (Σ n, Cell (Space f) n) :=
    fun p => ⟨_,CellLabel.prism p.2⟩
  let c : (Σ n, Cell X n) → (Σ n, Cell (Space f) n) :=
    fun p => ⟨_,CellLabel.top p.2⟩
  apply Finite.of_surjective (Sum.elim a (Sum.elim b c))
  rintro ⟨n,j⟩
  cases j with
  | bottom i => exact ⟨.inl ⟨_,i⟩,rfl⟩
  | prism i => exact ⟨.inr (.inl ⟨_,i⟩),rfl⟩
  | top i => exact ⟨.inr (.inr ⟨_,i⟩),rfl⟩

theorem expansion : TubeSpec.expansion := by
  intro X t cw conn fin A m
  obtain ⟨x,hx⟩ := vertex (X:=X)
  let := points m
  let f : C(Fin m,X) := ContinuousMap.const _ x
  have hf : IsCellular f := fun n _ _ =>
    CellularApproximation.skeleton_mono (by omega : (0 : ℤ) ≤ n) hx
  have : Finite (Σ n, Cell (Fin m) n) := by
    apply Finite.of_surjective (fun i : Fin m => (⟨0,⟨i,rfl⟩⟩ : Σ n, Cell (Fin m) n))
    rintro ⟨n,⟨i,rfl⟩⟩
    exact ⟨i,rfl⟩
  refine ⟨points m,x,hx,?_,?_,hf,finiteCylinder f hf,topBoundary f hf A,
    bottomSubcomplex_carrier f hf,bottom_injective f,?_,retract_top f,
    fun _ _ => rfl,(slide f).apply_one,?_⟩
  · intro n hn
    exact ⟨fun i => hn.ne' i.property⟩
  · refine ⟨⟨fun i => ⟨i,rfl⟩,fun c => c.val,fun _ => rfl,fun _ => rfl⟩,?_⟩
    intro i
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      rfl
    · rintro (rfl : y = i)
      exact ⟨⟨0,Metric.mem_ball_self zero_lt_one⟩,rfl⟩
  · apply disjoint_left.mpr
    rintro z ⟨i,rfl⟩ ⟨y,h⟩
    exact one_ne_zero (show (1 : Interval) = 0 from congrArg (height f) h)
  · intro u i
    let := (Covering.cw X).2.1
    let p : Path (bottom f i) (top f x) :=
      ⟨⟨fun t => cylinder f (i,t),(cylinder f).continuous.comp
        (continuous_const.prodMk continuous_id)⟩,rfl,cylinder_one f i⟩
    exact ⟨((PathConnectedSpace.somePath u x).map (top f).continuous).trans p.symm⟩

end Expansion

open scoped ContDiff
open P202.Cellular P202.Topology

open P202.JordanBrouwer in
lemma manifoldLocal (M : Manifold) : StronglyLocallyContractibleSpace M := by
  let H := SmoothManifolds.ModelData.ModelSpace M.dim M.kind
  have : StronglyLocallyContractibleSpace (Set.range M.model) :=
    convex_stronglyLocallyContractible M.model.convex_range
  have : StronglyLocallyContractibleSpace H :=
    M.model.isClosedEmbedding.isEmbedding.toHomeomorph.isOpenEmbedding.stronglyLocallyContractibleSpace
  apply local_stronglyLocallyContractible
  intro x
  let e := chartAt H x
  have := e.open_target.stronglyLocallyContractibleSpace
  exact ⟨e.source,e.open_source,mem_chart_source H x,
    e.toHomeomorphSourceTarget.isOpenEmbedding.stronglyLocallyContractibleSpace⟩

open P202.JordanBrouwer Topology in
lemma facesLocal (m q r : ℕ) : StronglyLocallyContractibleSpace (Fin m × Face q r) := by
  have : StronglyLocallyContractibleSpace (Fin m) := by
    constructor
    intro x
    rw [Filter.hasBasis_self]
    intro s hs
    exact ⟨{x},(isOpen_discrete _).mem_nhds (Set.mem_singleton x),inferInstance,
      Set.singleton_subset_iff.mpr (mem_of_mem_nhds hs)⟩
  have : StronglyLocallyContractibleSpace (CoreSpec.Sphere q) := by
    cases q with
    | zero =>
      constructor
      intro x
      have h := x.property
      rw [Metric.mem_sphere,Subsingleton.elim x.val 0,dist_self] at h
      exact (zero_ne_one h).elim
    | succ n => exact sphere_stronglyLocallyContractible n
  have : StronglyLocallyContractibleSpace (CoreSpec.Disk r) :=
    convex_stronglyLocallyContractible (convex_closedBall _ _)
  unfold Face
  infer_instance

theorem extendTracks : TubeSpec.extendTracks := by
  intro M cmp Y ty m q r a hi f y h
  have := manifoldLocal M
  have := facesLocal m q r
  obtain ⟨d,emb,he⟩ := (NormalBundles.ambient M).1
  let Z := Fin m × Face q r
  let j : C(Z,M) := ⟨fun z => attach (a z.1) z.2,
    continuous_prod_of_discrete_left.mpr fun i => (a i).embedded.continuous⟩
  have sep (z : Z) : j z ∉ bd M :=
    fun h => (M.model.isBoundaryPoint_iff_not_isInteriorPoint _).mp h ((a z.1).inside z.2)
  let u : Fin m × (Time × Face q r) → Y := fun z => h z.1 z.2
  have hu : Continuous u := continuous_prod_of_discrete_left.mpr fun i => (h i).continuous
  let T : C(Time × Z,Y) := ⟨fun z => u (z.2.1,z.1,z.2.2),
    hu.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))⟩
  obtain ⟨g,H,e,hB⟩ := Track.extend he.2.1 (bd M)
    (M.model.isClosed_boundary (M:=M) (n:=∞) (by simp)) j hi sep f T
    (fun z => (h z.1).apply_zero z.2)
  have eq (i) (p) : g (attach (a i) p) = y i :=
    (H.apply_one _).symm.trans ((e 1 (i,p)).trans ((h i).apply_one p))
  refine ⟨g,H,hB,fun t i p => e t (i,p),eq,?_⟩
  rintro ⟨p⟩
  ext v
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨z.1,(eq _ _).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨(i,p),rfl⟩,eq i p⟩
section Connectivity
open P202Specs.Topology C1_4.Spec DeckSpec
open private loops from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelWeak

lemma inclLoops {Y : Type} [TopologicalSpace Y] {A : Set Y} {k : ℕ}
    (hk : 2 ≤ k) (hc : relativeConnected k A) (a : A) :
    Function.Bijective (inducedAt (incl a).map a) := by
  have hi : Function.Bijective (higherInduced 0 (incl a)) := by
    constructor
    · apply (injective_iff_map_eq_one _).mpr
      intro b hb
      obtain ⟨r,rfl⟩ := (C1_4.atSubspace b).mpr hb
      rw [(hc.2 1 hk a).elim r (constantClass 1 A a)]
      rfl
    · intro b
      exact ((C1_4.exactGroups Y A a 0).2.1 _ C1_2.incFormula b).mpr
        ((hc.2 0 (by omega) a).elim _ _)
  apply ((higherPiOneEquiv a).bijective.of_comp_iff _).mp
  have sq : inducedAt (incl a).map a ∘ higherPiOneEquiv a =
      higherPiOneEquiv a.val ∘ higherInduced 0 (incl a) :=
    funext fun b => (P202.Topology.higherPiOneNaturality A Y a _ (incl a) b).symm
  rw [sq]
  exact (higherPiOneEquiv _).bijective.comp hi

lemma lowConnectivity {W X : Type} [TopologicalSpace W] [TopologicalSpace X]
    [PathConnectedSpace X] {k : ℕ} (hk : 2 ≤ k) (f : C(W,X))
    (hc : relativeConnected k (Set.range (bottom f))) :
    PathConnectedSpace W ∧ ∀ x, Function.Bijective (inducedAt f x) := by
  let A := Set.range (bottom f)
  let e := (bottom_closedEmbedding f).isEmbedding.toHomeomorph
  let r := retractEquivalence f
  have hw {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
      (g : ContinuousMap.HomotopyEquiv U V) : HPi.Spec.weakEquivalence g.toFun :=
    HWeakLaws.ofHomotopyInverse ⟨g.invFun,g.left_inv,g.right_inv⟩
  constructor
  · have : PathConnectedSpace (Space f) := by
      obtain ⟨H⟩ := r.left_inv
      exact ⟨⟨r.invFun (Classical.arbitrary X)⟩,fun a b =>
        ⟨((H.evalAt a).symm.trans ((PathConnectedSpace.somePath (r a) (r b)).map
          r.invFun.continuous)).trans (H.evalAt b)⟩⟩
    obtain ⟨a,_⟩ := hc.1 (Classical.arbitrary (Space f))
    have : PathConnectedSpace A := by
      refine ⟨⟨a⟩,fun u v => ?_⟩
      have h : componentMap (⟨Subtype.val,continuous_subtype_val⟩ : C(A,Space f))
          (ZerothHomotopy.mk u) = ZerothHomotopy.mk v.val := Subsingleton.elim _ _
      obtain ⟨b,hb⟩ := ((HPairLow.tail _ A v).2.1 _).mpr h
      rw [(hc.2 0 (by omega) v).elim b (constantClass 0 A v)] at hb
      exact Quotient.exact hb.symm
    exact e.symm.pathConnectedSpace
  · intro x
    let i := (incl (e x)).map
    have hi := inclLoops hk hc (e x)
    have he := loops _ (hw e.toHomotopyEquiv) x
    have hr := loops _ (hw r) (bottom f x)
    have comp {U V Z : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace Z]
        (a : C(U,V)) (b : C(V,Z)) (z : U) :
        inducedAt (b.comp a) z = (inducedAt b (a z)).comp (inducedAt a z) :=
      P202.Topology.induced_comp (⟨a,rfl⟩ : PointedMap U V z (a z))
        (⟨b,rfl⟩ : PointedMap V Z (a z) (b (a z)))
    change Function.Bijective (inducedAt ((retract f).comp (i.comp e.toHomotopyEquiv.toFun)) x)
    rw [comp,comp]
    exact hr.comp (hi.comp he)
end Connectivity

set_option maxHeartbeats 1800000
theorem realizeGenerators : TubeSpec.realizeGenerators := by
  intro X cw conn fin ξ n k hk P hc
  let := (Covering.cw X).2.1
  obtain ⟨hpath,hi⟩ := lowConnectivity hk P.f hc
  let x := Classical.arbitrary P.M
  have hX : finiteType X := ⟨X,_,cw,fin,⟨ContinuousMap.HomotopyEquiv.refl X⟩⟩
  obtain ⟨W,J,h,⟨fj,_⟩,_⟩ := Triangulations.compact P.M P.compact
  obtain ⟨cell,idx,hidx⟩ := Subdivision.realizeTri J fj h
  let tri : Subdivision.Tri P.M := ⟨W,J,fj,h,idx,hidx⟩
  have hM : finiteType P.M := ⟨P.M,_,cell,tri.finiteCells,⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩
  obtain ⟨U,V,tU,tV,cU,cV,fU,fV,u,v,g,hg,hhom,hv,C,D,K,b,hb,hK,hex,hfin,
    e,L,hL,hadd,hact⟩ := KernelGenerators.generators P.f x n hM hX (hi x) hc
  obtain ⟨m,d,a,c,hm,hd,ha,hc'⟩ := generatingDisks (n+1) P x K e hfin
  obtain ⟨t,O,_,_,_,ht,he⟩ := framed (n+1) hk P m c
  refine ⟨x,U,V,tU,tV,cU,cV,fU,fV,u,v,g,hg,hhom,hv,C,D,K,b,hb,hK,?_,e,L,hL,hadd,hact,
    m,d,a,c,t,hm,hd,ha,hc',ht,he⟩
  simpa [k] using hex

theorem moveTubes : TubeSpec.moveTubes := by
  intro X Y ξ n q r m P a hi j ρ hj y c l D E hp
  let := P.compact
  choose h hh using fun i => contract (E i) j (y i) (hp i)
  obtain ⟨g,H,hbd,htr,he,hU⟩ := extendTracks a hi (j.comp P.f) y h
  refine ⟨g,H,hbd,he,hU,?_,?_⟩
  · intro i
    obtain ⟨v,d,w,hv,hd,hw,heq⟩ := hh i
    exact ⟨v,d,w,hv,hd,hw,fun z => (htr z.1 i z.2).trans (heq z)⟩
  intro i
  let F : C(Time × Face q r,X) := ⟨fun z => ρ (H (z.1,attach (a i) z.2)),
    ρ.continuous.comp (H.continuous.comp (continuous_fst.prodMk
      ((a i).embedded.continuous.comp continuous_snd)))⟩
  exact RelativeCore.extendFrame (E i).last F fun p =>
    (hj _).symm.trans (congrArg ρ (H.apply_zero _).symm)

section Diagrams
open TubeSpec

def includedCycles (s : Seq A K R) (j : ℤ) :
    cycles A (j+1) →ₗ[ℤ[G]] cycles K (j+1) where
  toFun z := ⟨s.e (j+1) (z.val,0), by
    apply (out_zero K j _).mpr
    rw [s.inc,(out_zero A j _).mp z.property]
    exact map_zero _⟩
  map_add' a b := by
    apply Subtype.ext
    change s.e (j+1) (a.val+b.val,0) = s.e (j+1) (a.val,0) + s.e (j+1) (b.val,0)
    rw [← map_add,Prod.mk_add_mk,add_zero]
  map_smul' r a := by
    apply Subtype.ext
    change s.e (j+1) (r • a.val,0) = r • s.e (j+1) (a.val,0)
    rw [← map_smul,Prod.smul_mk,smul_zero]

lemma ontoCenters {U K R : TubeSpec.Arrow G} {u : Diagram U K R}
    {p : Seq U.ker K.ker R.ker} (h : Induced u p)
    {j : ℤ} (hc : CenterImages u j) : Onto p j := by
  obtain ⟨m,c,z,hz,hspan⟩ := hc
  let f := (LinearMap.range (intoCycles K.ker (j+1))).mkQ.comp (includedCycles p j)
  have sur : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨hd,ha,he⟩ := hz i
    let x : cycles U.ker (j+1) := ⟨U.model.e (j+1) (0,c i),by
      apply (out_zero U.ker j _).mpr
      rw [U.model.bd,map_zero,ha,hd,add_zero,neg_zero]
      exact map_zero _⟩
    have hx : includedCycles p j x = z i := by
      apply Subtype.ext
      change p.e (j+1) (U.model.e (j+1) (0,c i),0) = (z i).val
      have e := h (j+1) 0 (c i) 0 0
      rw [show R.model.e (j+1) (0,0) = 0 from map_zero _,
          show u.dst.e (j+1+1) (0,0) = 0 from map_zero _] at e
      exact e.trans he.symm
    exact ⟨x,congrArg (LinearMap.range (intoCycles K.ker (j+1))).mkQ hx⟩
  intro v hv
  let w : cycles K.ker (j+1) := ⟨v,(out_zero _ _ _).mpr hv⟩
  obtain ⟨a,ha⟩ := sur (Submodule.Quotient.mk w)
  obtain ⟨y,hy⟩ := (Submodule.Quotient.eq (LinearMap.range (intoCycles K.ker (j+1)))).mp
    (show (Submodule.Quotient.mk w : homology K.ker (j+1)) =
      Submodule.Quotient.mk (includedCycles p j a) from ha.symm)
  refine ⟨a.val,y,(out_zero _ _ _).mp a.property,?_⟩
  have eq : K.ker.d (j+1) y = v - p.e (j+1) (a.val,0) := congrArg Subtype.val hy
  rw [eq,add_sub_cancel]

lemma inducedSeq {L M N : TubeSpec.Arrow G} (d : Diagram L M N) :
    ∃ p, Induced d p :=
  Kernel.sequencesProof d.src d.dst L.chain M.chain N.chain d.left d.right
    L.model M.model N.model

section Comparison
open private joinRows joinBasis succAll shiftExists from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps

private lemma shiftedFiber (f : Map A K) :
    ∃ C, Nonempty (Fiber f (Kernel.desuspend C)) := by
  let r := fun i : ℤ => K.r i + A.r (i-1)
  have hr : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → r i = 0 := by
    obtain ⟨a,b,c⟩ := A.bounded
    obtain ⟨l,h,d⟩ := K.bounded
    exact ⟨min a l,max (b+1) h,fun i hi => by
      unfold r
      rw [c _ (by omega),d _ (by omega)]⟩
  let e := fun i : ℤ => joinRows (G := G) (finSumFinEquiv.trans
    (finCongr (show K.r (i+1) + A.r i = r (i+1) by simp [r])))
  obtain ⟨d,hd⟩ := shiftExists
    (fun i => (Fin (r (i+1)) → ℤ[G]) →ₗ[ℤ[G]] (Fin (r i) → ℤ[G]))
    (fun i => (e i).toLinearMap ∘ₗ DeckSpec.coneD (A.d i) (K.d (i+1)) (f.app (i+1))
      ∘ₗ (e (i+1)).symm.toLinearMap)
  have bd (i : ℤ) y x : d (i+1) (e (i+1) (y,x)) =
      e i (K.d (i+1) y + f.app (i+1) x,-A.d i x) := by
    rw [hd]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    rfl
  have dd : ∀ i x, d i (d (i+1) x) = 0 := by
    apply succAll
    intro i x
    obtain ⟨⟨y,z⟩,rfl⟩ := (e (i+1+1)).surjective x
    rw [bd,bd,map_add,K.dd,f.comm,map_neg,map_neg,A.dd]
    simp
  refine ⟨⟨r,hr,d,dd⟩,⟨⟨e,fun i => ⟨_,joinBasis _⟩,?_⟩⟩⟩
  intro i y x
  change -(d (i+1) (e (i+1) (y,x))) = _
  rw [bd,← map_neg,Prod.neg_mk,neg_neg]

private lemma unshift {C : Chains G} {f : Map A K} (l : Fiber f (Kernel.desuspend C))
    (i : ℤ) y x : C.d (i+1) (l.e (i+1) (y,x)) =
      l.e i (K.d (i+1) y + f.app (i+1) x,-A.d i x) := by
  have h := l.bd i y x
  rw [LinearMap.neg_apply,neg_eq_iff_eq_neg,← map_neg,Prod.neg_mk,neg_neg] at h
  exact h

private lemma buildCone (s : Seq A K R) :
    ∃ C, Nonempty (InclusionCone s C) := by
  let f : Map A K := ⟨fun i => (s.e i).toLinearMap ∘ₗ LinearMap.inl _ _ _,s.inc⟩
  obtain ⟨C,⟨l⟩⟩ := shiftedFiber f
  exact ⟨C,⟨⟨l.e,l.basis,unshift l⟩⟩⟩

private lemma unshiftSeq {C D E : Chains G}
    (p : Seq (Kernel.desuspend C) (Kernel.desuspend D) (Kernel.desuspend E)) :
    Nonempty (Seq C D E) := by
  obtain ⟨e,he⟩ := shiftExists (fun i => (C.V i × E.V i) ≃ₗ[ℤ[G]] D.V i) p.e
  refine ⟨⟨e,?_,?_,?_⟩⟩
  · apply succAll
    intro i
    rw [he]
    exact p.basis i
  · apply succAll
    intro i x
    rw [he,he]
    have h := p.inc i x
    change -(D.d (i+1) _) = p.e i (-C.d (i+1) x,0) at h
    rw [neg_eq_iff_eq_neg,← map_neg,Prod.neg_mk,neg_neg,neg_zero] at h
    exact h
  · apply succAll
    intro i x y
    rw [he,he]
    have h := p.proj i x y
    change ((p.e i).symm (-(D.d (i+1) _))).2 = -E.d (i+1) y at h
    rw [map_neg,Prod.snd_neg,neg_inj] at h
    exact h

private lemma suspend (A : Chains G) :
    ∃ (E : Chains G) (t : ∀ i, A.V i ≃ₗ[ℤ[G]] E.V (i+1)),
      (∀ i, ∃ σ : Fin (A.r i) ≃ Fin (E.r (i+1)),
        ∀ j, t i (Pi.single j 1) = Pi.single (σ j) 1) ∧
      ∀ i x, E.d (i+1) (t (i+1) x) = t i (-A.d i x) := by
  let r := fun i : ℤ => A.r (i-1)
  have hr : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → r i = 0 := by
    obtain ⟨l,h,hh⟩ := A.bounded
    exact ⟨l+1,h+1,fun i hi => hh _ (by omega)⟩
  let σ := fun i => finCongr (show A.r i = r (i+1) by simp [r])
  let t := fun i => LinearEquiv.funCongrLeft ℤ[G] ℤ[G] (σ i).symm
  obtain ⟨d,hd⟩ := shiftExists
    (fun i => (Fin (r (i+1)) → ℤ[G]) →ₗ[ℤ[G]] (Fin (r i) → ℤ[G]))
    (fun i => (t i).toLinearMap ∘ₗ (-A.d i) ∘ₗ (t (i+1)).symm.toLinearMap)
  have bd (i : ℤ) x : d (i+1) (t (i+1) x) = t i (-A.d i x) := by
    rw [hd]
    simp
  have dd : ∀ i x, d i (d (i+1) x) = 0 := by
    apply succAll
    intro i x
    obtain ⟨y,rfl⟩ := (t (i+1+1)).surjective x
    rw [bd,bd,map_neg (A.d i),A.dd]
    simp
  refine ⟨⟨r,hr,d,dd⟩,t,fun i => ⟨σ i,?_⟩,bd⟩
  intro j
  funext k
  obtain ⟨a,rfl⟩ := (σ i).surjective k
  simp [t,Pi.single_apply]

private def shuffleIndex (X Y Z : Type) : ((X ⊕ Y) ⊕ Z) ≃ ((X ⊕ Z) ⊕ Y) :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
    (Equiv.sumAssoc _ _ _).symm)

private def shuffleRows (X Y Z : Type) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℤ[G] X] [Module ℤ[G] Y] [Module ℤ[G] Z] :
    ((X × Y) × Z) ≃ₗ[ℤ[G]] ((X × Z) × Y) where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma splitCone {C L : Chains G} (s : Seq A K R) (c : InclusionCone s C)
    (a : ∀ i, (A.V (i+1) × A.V i) ≃ₗ[ℤ[G]] L.V (i+1))
    (ha : ∀ i, Standard (a i))
    (da : ∀ i y x, L.d (i+1) (a (i+1) (y,x)) = a i (A.d (i+1) y + x,-A.d i x)) :
    ∃ w : Seq L C R, ∀ i y x, w.quot.app (i+1) (c.e i (y,x)) = s.quot.app (i+1) y := by
  obtain ⟨e,he⟩ := shiftExists (fun i => (L.V i × R.V i) ≃ₗ[ℤ[G]] C.V i)
    (fun i => ((a i).symm.prodCongr (LinearEquiv.refl _ _)).trans
      ((shuffleRows (G := G) _ _ _).trans
        (((s.e (i+1)).prodCongr (LinearEquiv.refl _ _)).trans (c.e i))))
  have formula (i : ℤ) y x z : e (i+1) (a i (y,x),z) = c.e i (s.e (i+1) (y,z),x) := by
    rw [he]
    simp [shuffleRows]
  have pr (i : ℤ) y x : ((e (i+1)).symm (c.e i (y,x))).2 = ((s.e (i+1)).symm y).2 := by
    obtain ⟨⟨u,v⟩,rfl⟩ := (s.e (i+1)).surjective y
    rw [← formula,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  have std : ∀ i, Standard (e i) := by
    apply succAll
    intro i
    obtain ⟨u,ul,ur⟩ := ha i
    obtain ⟨v,vl,vr⟩ := s.basis (i+1)
    obtain ⟨b,bl,br⟩ := c.basis i
    let σ := (Equiv.sumCongr u.symm (Equiv.refl _)).trans ((shuffleIndex _ _ _).trans
      ((Equiv.sumCongr v (Equiv.refl _)).trans b))
    refine ⟨σ,?_,?_⟩
    · intro j
      obtain ⟨j,rfl⟩ := u.surjective j
      cases j with
      | inl j => rw [← ul,formula,vl,bl]; simp [σ,shuffleIndex]
      | inr j =>
        rw [← ur,formula,show s.e (i+1) (0,0) = 0 from map_zero _,br]
        simp [σ,shuffleIndex]
    · intro j
      rw [← show a i (0,0) = 0 from map_zero _,formula,vr,bl]
      simp [σ,shuffleIndex]
  have inc : ∀ i x, C.d i (e (i+1) (x,0)) = e i (L.d i x,0) := by
    apply succAll
    intro i x
    obtain ⟨⟨u,v⟩,rfl⟩ := (a (i+1)).surjective x
    rw [formula,c.boundary,s.inc,da,formula,← map_add,Prod.mk_add_mk,zero_add]
  have proj : ∀ i x y, ((e i).symm (C.d i (e (i+1) (x,y)))).2 = R.d i y := by
    apply succAll
    intro i x y
    obtain ⟨⟨u,v⟩,rfl⟩ := (a (i+1)).surjective x
    rw [formula,c.boundary,pr,map_add,Prod.snd_add,s.proj,LinearEquiv.symm_apply_apply,add_zero]
  exact ⟨⟨e,std,inc,proj⟩,pr⟩

private def negativeId (E : Chains G) : Map E E :=
  ⟨fun _ => -LinearMap.id,by intros; simp⟩

private lemma kernelCone {C E L : Chains G} (s : Seq A K R) (c : InclusionCone s C)
    (t : ∀ i, A.V i ≃ₗ[ℤ[G]] E.V (i+1))
    (ht : ∀ i, ∃ σ : Fin (A.r i) ≃ Fin (E.r (i+1)),
        ∀ j, t i (Pi.single j 1) = Pi.single (σ j) 1)
    (dt : ∀ i x, E.d (i+1) (t (i+1) x) = t i (-A.d i x))
    (l : Fiber (negativeId E) L) :
    ∃ w : Seq L C R, ∀ i y x, w.quot.app (i+1) (c.e i (y,x)) = s.quot.app (i+1) y := by
  let a := fun i => ((t (i+1)).prodCongr (t i)).trans (l.e (i+1))
  apply splitCone s c a
  · intro i
    obtain ⟨u,hu⟩ := ht (i+1)
    obtain ⟨v,hv⟩ := ht i
    obtain ⟨b,bl,br⟩ := l.basis (i+1)
    exact ⟨(Equiv.sumCongr u v).trans b,fun j => by simp [a,hu,bl],fun j => by simp [a,hv,br]⟩
  · intro i y x
    change L.d (i+1) (l.e (i+1+1) (t (i+1+1) y,t (i+1) x)) =
      l.e (i+1) (t (i+1) (A.d (i+1) y + x),t i (-A.d i x))
    rw [l.bd,dt,dt]
    simp [negativeId,add_comm]

theorem coneComparison : TubeSpec.coneComparison := by
  intro G inst A K R D s p hp
  obtain ⟨C,⟨c⟩⟩ := buildCone s
  obtain ⟨E,t,ht,dt⟩ := suspend A
  obtain ⟨L,⟨l⟩⟩ := Kernel.existsFiberProof (negativeId E)
  obtain ⟨w,hw⟩ := kernelCone s c t ht dt l
  have h : torsion (negativeId E) 0 := by
    apply SimpleMaps.Transport.monoTorsion _ (fun _ => Equiv.refl _) (fun _ _ => (-1,1))
    intro i j
    simp [negativeId,SimpleMaps.Transport.unit,MonoidAlgebra.single_neg,← MonoidAlgebra.one_def]
  have hq := Kernel.deletionProof _ h l w
  exact ⟨C,c,w.quot,hw,hq,by simpa using SimpleMaps.chainCompositionProof _ _ _ _ hq hp⟩

open private middleExact from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Kernel
open SimpleMaps.Double
open private addition stdStack inclusion sectionMap from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps

private def underlyingChains (C : BasedComplex G) : Chains G where
  r := C.r
  bounded := C.bounded
  d := C.d
  dd := by
    intro i x
    rw [← LinearMap.mem_ker,C.exactAt]
    exact ⟨x,rfl⟩

private def fiberOfCone {B : BasedComplex G} {f : Map A K} (c : SimpleMaps.Cone f B) :
    Fiber f (Kernel.desuspend (underlyingChains B)) where
  e := c.e
  basis := c.basis
  bd := by
    intro i y x
    change -(B.d (i+1) (c.e (i+1) (y,x))) = _
    rw [c.boundary,← map_neg,Prod.neg_mk,neg_neg]
    rfl

open BasedComplex in
private lemma addCones {P Q : BasedComplex G} {C : Chains G} {f : Map A K}
    (s : Seq (underlyingChains P) C (underlyingChains Q))
    (l : Fiber f (Kernel.desuspend C)) (L : P.Split) (N : Q.Split)
    (a : Presentation L) (b : Presentation N) :
    torsion f (value L a + value N b) := by
  let T := BasedComplex.ofBounded C.r C.bounded C.d
    (middleExact (A := P) (B := Q) C.d s.e C.dd s.inc s.proj)
  obtain ⟨M⟩ := hasSplit T
  obtain ⟨c⟩ := hasPresentation M
  refine ⟨T,⟨l.e,l.basis,unshift l⟩,M,c,?_⟩
  exact addition (A := P) (B := Q) (T := T) s.e s.inc s.proj
    (stdStack _ _ s.basis) L M N a c b

theorem extensionTorsion : TubeSpec.extensionTorsion := by
  intro G inst A C B U D V s t a f b hi hp v w hv hw
  obtain ⟨P,p,L,x,rfl⟩ := hv
  obtain ⟨Q,q,N,y,rfl⟩ := hw
  obtain ⟨T,⟨l⟩⟩ := shiftedFiber f
  obtain ⟨h,_⟩ := Kernel.sequencesProof s t a f b hi hp (fiberOfCone p) l (fiberOfCone q)
  obtain ⟨r⟩ := unshiftSeq h
  exact addCones r l L N x y


end Comparison

theorem basedSequences : TubeSpec.basedSequences := by
  intro G inst U K R S B L D j u s b ht hc hu hs hk
  obtain ⟨p,hp⟩ := inducedSeq u
  obtain ⟨q,hq⟩ := inducedSeq s
  obtain ⟨r,hr⟩ := inducedSeq b
  have ho := ontoCenters hp hc
  obtain ⟨hd,hD,hB⟩ := ranges (j+1) p q L.chain L.model r ht
    (fun i hi => (fills_iff _ i).mpr (hu _ hi)) (fun i hi => (fills_iff _ i).mpr (hs _ hi))
    (fun i hi => (fills_iff _ i).mpr (hk _ hi))
    (fun i hi => by
      obtain rfl : i = j := by omega
      exact ho)
  refine ⟨p,q,r,hp,hq,hr,ho,hd,coneComparison p _ hd,coneComparison q _ hd,?_,?_⟩
  · intro i hi
    obtain ⟨n,rfl⟩ : ∃ n : ℤ, i = n+1 := ⟨i-1,by omega⟩
    exact (fills_iff _ _).mp (hD _ hi)
  · intro i hi
    obtain ⟨n,rfl⟩ : ∃ n : ℤ, i = n+1 := ⟨i-1,by omega⟩
    exact (fills_iff _ _).mp (hB _ hi)
end Diagrams

theorem expandedMove : TubeSpec.expandedMove := by
  intro X cw conn fin ξ n k r m P A hf a hi c l D E
  obtain ⟨F,x,hx,hpos,hzero,hcell,hfin,⟨B,hB⟩,hQ,hinj,hdis,hret,_,_,hp⟩ :=
    expansion A m
  let f : C(Fin m,X) := ContinuousMap.const _ x
  let p := fun i => (hp ((c i).g (center (k+1))) i).some
  obtain ⟨g,H,hbd,he,hU,ht,hT⟩ := moveTubes (Y:=TopCat.of (Space f))
    P a hi (top f) (retract f) hret (bottom f) c l D E p
  obtain ⟨z⟩ : Nonempty (CoreSpec.Sphere (k+1)) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  refine ⟨F,x,hx,hpos,hzero,hcell,hfin,B,p,g,H,hB,hQ,hinj,?_,hbd,he,
    (hU ⟨(z,center r)⟩).trans hQ.symm,ht,hT,?_⟩
  · rw [hQ]
    exact hdis
  · rintro u (⟨⟨i,w,v⟩,rfl⟩ | hu)
    · exact Or.inl (hQ.symm ▸ (show g (attach (a i) (w,rim v)) ∈ Set.range (bottom f)
        from ⟨i,(he i _).symm⟩))
    · apply Or.inr
      rw [hB]
      exact ⟨P.f u,hf hu,(hbd 1 u hu).symm.trans (H.apply_one u)⟩

end IndexGeometry.TOP08.Tubes
end

noncomputable section
namespace IndexGeometry.TOP08.Tubes
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open NormalSpec NormalMapSpec CoreSpec SimpleMaps KernelSpec KernelGeneratorsSpec
open P202.Cellular P202Specs.Topology DeckSpec P202.Topology.MappingCylinder
open JointTopology.Homotopy HRel.Spec C1_2.Spec
open KTheoryFoundations.RelativeObstructionStages TubeSpec TubeSpec.Conclusion
open scoped MonoidAlgebra
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

section Transport
open JointTopology.Bundles JointTopology.Grid
open Bundle IndexGeometry.TOP05.Transport
variable {M : Manifold} {X : Type} [TopologicalSpace X] [ConnectedSpace X]
  [T2Space X] [CompactSpace X]

/-- Use transport in a rank stratum of the target bundle itself.
Stationarity on constant paths then applies to every old boundary point. -/
lemma carry (W : PlaneBundle ℝ X) (f : C(M,X)) (h : C(Time × M,X))
    (h0 : ∀ x, h (0,x) = f x) (hb : ∀ t x, x ∈ bd M → h (t,x) = f x) :
    Carries (M := M) W f h := by
  let g : C(M,X) := ⟨fun x => h (0,x),h.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have eg : g = f := ContinuousMap.ext h0
  subst f
  let n := W.rank (Classical.arbitrary X)
  have hr (x : X) : W.rank x = n :=
    PreconnectedSpace.constant inferInstance W.rank.continuous
  let j : X → Level W.rank n := fun x => ⟨x,hr x⟩
  have cj : Continuous j := continuous_id.subtype_mk _
  let V := W.part n
  let c := trivializationAt V.F V.E
  let : CompactSpace (Level W.rank n) :=
    isCompact_iff_compactSpace.mp (isClosed_eq W.rank.continuous continuous_const).isCompact
  have num : NumerableBy (fun U => ∃ e : Trivialization V.F V.proj,
      e.IsLinear ℝ ∧ U ⊆ e.baseSet) :=
    ⟨_,fun x => (c x).baseSet,paracompactNumerable _
      (fun x => (c x).open_baseSet) (fun x => ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩),
      fun x => ⟨c x,inferInstance,Set.Subset.rfl⟩⟩
  let H : C(M × Time, Level W.rank n) := ⟨fun p => j (h p.swap),
    cj.comp (h.continuous.comp continuous_swap)⟩
  obtain ⟨T⟩ := ((JointTopology.Covering.vector.{0,0} V num).1.1 H).1
  let t (x : M) (s u : Time) : V.E (H (x,s)) ≃ₗ[ℝ] V.E (H (x,u)) :=
    { toEquiv := (T.move x s u).toEquiv
      map_add' := fun v w => T.respects x s u none v w
      map_smul' := fun r v => T.respects x s u (some ⟨r⟩) v v }
  let a (x : X) := atLevel W n (j x)
  let τ (x : M) (s u : Time) : W.Fiber (h (s,x)) ≃ₗ[ℝ] W.Fiber (h (u,x)) :=
    ((a _).trans (t x s u)).trans (a _).symm
  have joint {Z : Type} [TopologicalSpace Z] (x : Z → M) (s u : Z → Time)
      (v : ∀ z, W.Fiber (h (s z,x z))) (cx : Continuous x) (cs : Continuous s)
      (cu : Continuous u) (cv : Continuous (fun z => W.point _ (v z))) :
      Continuous (fun z => W.point _ (τ (x z) (s z) (u z) (v z))) := by
    have hs := (level_cont W n (fun z => j (h (s z,x z))) v).mp cv
    have ht := T.joint x s u (fun z => a _ (v z)) cx cs cu hs
    apply (level_cont W n (fun z => j (h (u z,x z))) _).mpr
    apply ht.congr
    intro z
    exact congrArg (fun w => (⟨H (x z,u z),w⟩ : V.Total))
      ((a _).apply_symm_apply _).symm
  let D := W.pullback (g.comp (ContinuousMap.snd : C(Time × M,M)))
  let E := W.pullback h
  let e (z : Time × M) : D.Fiber z ≃ₗ[ℝ] E.Fiber z := τ z.2 0 z.1
  have forward : Continuous (fun p : D.Total =>
      E.point (D.proj p) (e (D.proj p) (D.vector p))) := by
    apply (pull_cont W h D.proj (proj_cont D) _).mpr
    exact joint (fun p => (D.proj p).2) (fun _ => 0) (fun p => (D.proj p).1)
      D.vector (proj_cont D).snd continuous_const (proj_cont D).fst
      ((pull_cont W (g.comp ContinuousMap.snd) D.proj (proj_cont D) D.vector).mp (taut D))
  have backward : Continuous (fun p : E.Total =>
      D.point (E.proj p) ((e (E.proj p)).symm (E.vector p))) := by
    apply (pull_cont W (g.comp ContinuousMap.snd) E.proj (proj_cont E) _).mpr
    have hv := (pull_cont W h E.proj (proj_cont E) E.vector).mp (taut E)
    apply (joint (fun p => (E.proj p).2) (fun p => (E.proj p).1) (fun _ => 0)
      E.vector (proj_cont E).snd (proj_cont E).fst continuous_const hv).congr
    intro p
    let z := E.proj p
    exact congrArg (fun v => W.point (g z.2) ((a _).symm v))
      (congrArg (fun u => u (a _ (E.vector p))) (T.reverse z.2 0 z.1).symm)
  refine ⟨⟨⟨fun z => (e z).toLinearMap,forward⟩,⟨fun z => (e z).symm.toLinearMap,backward⟩,
    fun z => (e z).symm_apply_apply,fun z => (e z).apply_symm_apply⟩,?_⟩
  rintro ⟨s,x⟩ (hs|hx) v
  · change s = 0 at hs
    subst s
    change W.point (h (0,x)) ((a _).symm (T.move x 0 0 (a _ v))) = W.point (h (0,x)) v
    rw [T.same]
    exact congrArg (W.point (h (0,x))) ((a (h (0,x))).symm_apply_apply v)
  · have constH : ∀ s t, H (x,s) = H (x,t) :=
      fun s t => congrArg j ((hb s x hx).trans (hb t x hx).symm)
    have eq := T.stationary x constH 0 s (a _ v)
    change W.point (j (h (s,x))).val ((a _).symm (T.move x 0 s (a _ v))) =
      W.point (j (h (0,x))).val v
    rw [level_point W n,level_point W n]
    have aux := (a (h (s,x))).apply_symm_apply (T.move x 0 s (a _ v))
    exact congrArg (@Sigma.mk ℕ (fun i => (W.part i).Total) n)
      ((congrArg (fun w => (⟨H (x,s),w⟩ : V.Total)) aux).trans eq)
end Transport

section ExpansionPair
open KTheoryFoundations.RelativeObstructionStages
variable {X : TopCat.{0}} [CWStructure X] {k m : ℕ} {ξ : Oriented X}
  {Y : Type} [TopologicalSpace Y] [CWStructure Y]

lemma freeVertices [CWStructure (Fin m)] (f : C(Fin m,X)) (hf : IsCellular f)
    (hv : ∃ b : Fin m ≃ Cell (Fin m) 0, ∀ i, openCell (Fin m) 0 (b i) = {i}) :
    letI := Cells.cwStructure f hf
    (bottomSubcomplex f hf).carrier ⊆ skeleton (Space f) 0 := by
  let := Cells.cwStructure f hf
  have eq : skeletonLT (Space f) 1 = skeleton (Space f) 0 := by
    rw [P202.Topology.CellularApproximation.Cylinder.skeletonLT_as_skeleton]
    norm_num
  rw [bottomSubcomplex_carrier,← eq]
  obtain ⟨e,he⟩ := hv
  rintro _ ⟨i,rfl⟩
  apply Cells.bottom_skeletonLT
  exact Set.mem_iUnion.mpr ⟨0,Set.mem_iUnion.mpr ⟨by decide,
    Set.mem_iUnion.mpr ⟨e i,by rw [he]; exact rfl⟩⟩⟩

/-- Unpack the common transported class only after fixing the motion.
The hypothesis on the boundary uses an arbitrary smooth triangulation,
whereas the singular degree uses the actual boundary subset. -/
lemma movedDegree (P : Representative (2*k+1) ξ) (A : Subcomplex X) (B : Subcomplex Y)
    (i : C(X,Y)) (r : C(Y,X)) (z : FundamentalClass A.carrier (2*k+1))
    (tr : TubeTargetSpec.Transport A B i r m k z)
    (deg : PDSpec.pairDegreeOne (X := space P.M) (Y := X) (TopCat.ofHom P.f) P.z z)
    (simple : SimpleBoundary (M := P.M) A P.f)
    (g : C(P.M,Y)) (H : (i.comp P.f).Homotopy g)
    (fixed : ∀ t x, x ∈ bd P.M → H (t,x) = i (P.f x)) :
    ∃ w, ExpandedPair A B i r m k z w ∧
      PDSpec.pairDegreeOne (X := space P.M) (Y := TopCat.of Y) (TopCat.ofHom g) P.z w := by
  obtain ⟨hi,hr,cancel,bi,left,slide,e,w,he,hw,hw',⟨u,v,hu,hv,hdeg,ou,ov⟩,pair,moved⟩ := tr
  refine ⟨w,⟨hi,hr,bi,left,slide,cancel,pair,hw,hw',e,u,v,he,hu,hv,hdeg,ou,ov⟩,?_⟩
  obtain ⟨R,hs⟩ := simple
  let := R.cw
  let := subcomplexCWStructure A
  obtain ⟨cw,d,hd,sd⟩ : ∃ (_ : CWStructure ↥(bd P.M)) (d : C(↥(bd P.M),A)),
      (∀ x, (d x).val = P.f x.val) ∧ SimpleSpec.simple d := by
    rw [← R.carrier]
    exact ⟨subcomplexCWStructure R.sub,hs⟩
  exact (moved (bd P.M) P.z P.f g d deg hd sd H fixed).1

lemma movedSimple [CWStructure (Fin m)] (f : C(Fin m,X)) (hf : IsCellular f)
    (P : Representative (2*k+1) ξ) (A : Subcomplex X)
    (simple : SimpleBoundary (M := P.M) A P.f) :
    letI := Cells.cwStructure f hf
    ∀ (B : Subcomplex (Space f)), B.carrier = top f '' A.carrier →
    ∀ (g : C(P.M,Space f)) (H : ((top f).comp P.f).Homotopy g),
      (∀ t x, x ∈ bd P.M → H (t,x) = top f (P.f x)) →
      SimpleBoundary (M := P.M) B g := by
  let := Cells.cwStructure f hf
  intro B hB g H fixed
  obtain ⟨R,hs⟩ := simple
  let := R.cw
  let := subcomplexCWStructure R.sub
  let := subcomplexCWStructure A
  let := subcomplexCWStructure B
  obtain ⟨d,hd,sd⟩ := hs
  have hg (x : R.sub) : g x.val = top f (d x).val := by
    rw [hd,← H.apply_one]
    exact fixed 1 _ (R.carrier.subset x.property)
  obtain ⟨d',sd',hd'⟩ :=
    TubeTarget.moved_boundary_simple f hf A B hB R.sub.carrier d g sd hg
  exact ⟨R,d',hd',sd'⟩

lemma compactTarget [Finite (Σ n, Cell X n)] : CompactSpace X := by
  apply isCompact_univ_iff.mp
  rw [← TubeTarget.whole_carrier (X := X)]
  exact P202.Topology.CellularApproximation.finiteSubcomplex_isCompact _
    (Set.toFinite _)
end ExpansionPair

section Comparison
open TubeAdaptedSpec TubeModelsSpec TubeLocalKernelsSpec
variable {M : Manifold} {k m : ℕ} {a : Fin m → Tube M (k+1) (k+1)}
  {Y : Type} [TopologicalSpace Y] [CWStructure Y] {b : Y}

/-- Forget the auxiliary record types without changing the characteristic
maps, lifts, enumerations, approximating homotopy or chain maps. -/
lemma readCut {A : Adapted a} {Q B : Subcomplex Y} {g : C(M,Y)}
    (T : Models A Q B b g) :
    letI := A.pair.cw
    ∀ C : Centers A T.data.ω T.h T.data.u,
      CentreBasis T.data.first.toDiagram C.cycle →
      (∀ i : ℤ, i < k → Subsingleton (homology T.data.k.ker i)) →
      Triangles k T.data.first.toDiagram T.data.second.toDiagram T.data.third.toDiagram →
      CellularCut a A.U A.S A.V A.pair.sub Q B b g := by
  let := A.pair.cw
  intro C hc hk ht
  let R := T.data
  let labels (U : Marked M b) : Bases M b U.toArrow := (U.source,U.target)
  exact ⟨T.h,T.H,T.fixed,T.pair,R.ω,R.u.toArrow,R.k.toArrow,R.s.toArrow,R.v.toArrow,
    R.l.toArrow,R.r.toArrow,R.d.toArrow,labels R.u,labels R.k,labels R.s,labels R.v,
    labels R.l,labels R.r,labels R.d,R.first.toDiagram,R.second.toDiagram,R.third.toDiagram,
    R.tubes,R.total,R.seam,R.outside,R.boundary,R.relative,R.excised,R.deleted,
    ⟨R.first.sources,R.first.targets⟩,⟨R.second.sources,R.second.targets⟩,
    ⟨R.third.sources,R.third.targets⟩,⟨C.cycle,C.geometric,hc⟩,hk,ht⟩
end Comparison

section Centres
variable {G : Type} [Group G] {U K R : Arrow G} {k m : ℕ}

/-- Surjectivity on cycles modulo boundaries tests submodules on just the
image of the inclusion. This formulation does not depend on a generating list. -/
lemma testImage {i : ℤ} {p : Seq U.ker K.ker R.ker} (h : Onto p (i-1))
    (S : Submodule ℤ[G] (homology K.ker i))
    (all : ∀ (z : cycles K.ker i) (x : cycles U.ker i), z.val = p.e i (x.val,0) →
      (Submodule.Quotient.mk z : homology K.ker i) ∈ S) : S = ⊤ := by
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i = j+1 := ⟨i-1,by omega⟩
  rw [add_sub_cancel_right] at h
  apply top_unique
  intro v _
  obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (intoCycles K.ker (j+1))) v
  obtain ⟨a,w,ha,hw⟩ := h z.val ((out_zero _ _ _).mp z.property)
  let x : cycles U.ker (j+1) := ⟨a,(out_zero _ _ _).mpr ha⟩
  let y : cycles K.ker (j+1) := ⟨p.e (j+1) (a,0),by
    apply (out_zero _ _ _).mpr
    rw [p.inc,ha]
    exact map_zero _⟩
  have eq : (Submodule.Quotient.mk z : homology K.ker (j+1)) = Submodule.Quotient.mk y := by
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨w,Subtype.ext ?_⟩
    change K.ker.d (j+1) w = z.val - p.e (j+1) (a,0)
    rw [hw,add_sub_cancel_left]
  change (Submodule.Quotient.mk z : homology K.ker (j+1)) ∈ S
  rw [eq]
  exact all y x rfl

/-- Apply the two quotient comparisons with j = k-1. -/
lemma withBoundary {S B L D : Arrow G} (u : Diagram U K R) (s : Diagram S B R) (l : Diagram L R D)
    (simple : torsion L.chain 0) (hc : CenterImages u ((k : ℤ)-1))
    (hu : ∀ i : ℤ, i < k → Subsingleton (homology U.ker i))
    (hs : ∀ i : ℤ, i < k → Subsingleton (homology S.ker i))
    (hk : ∀ i : ℤ, i < k → Subsingleton (homology K.ker i)) :
    Triangles k u s l := by
  obtain ⟨p,q,r,hp,hq,hr,ho,hd,first,second,hD,hB⟩ :=
    basedSequences ((k : ℤ)-1) u s l simple hc (by simpa using hu) (by simpa using hs)
      (by simpa using hk)
  exact ⟨simple,p,q,r,hp,hq,hr,ho,hd,first,second,by simpa using hD,by simpa using hB⟩
end Centres

section OrderedCentres
open TubeCenterImages
variable {G : Type} [Group G] {U K R : Arrow G} {k m : ℕ}

/-- The supplied local reduction is simple on the actual zero sections.
Surjectivity of the inclusion therefore gives the span in this precise basis,
regardless of which lifts were used in the Hurewicz comparison. -/
lemma orderedCentres (u : Diagram U K R) {p : Seq U.ker K.ker R.ker}
    (ind : Induced u p) (onto : Onto p ((k : ℤ)-1))
    (c : Fin m → U.src.V k) (closed : ∀ i, out U.src k (c i) = 0)
    (killed : ∀ i, U.chain.app k (c i) = 0)
    (red : TubeLocalKernelsSpec.Reduction U k c) :
    CentreBasis u c := by
  refine ⟨fun i => ⟨closed i,killed i⟩,red,fun i => included u (c i) (closed i) (killed i),
    fun _ => rfl,?_⟩
  exact testImage (U := U) (K := K) (R := R) onto (centreSpan u c closed killed)
    (localImage u ind closed killed red)
end OrderedCentres

section GeneratorLists
variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] {f : C(M,X)} {x : M}
  {n m : ℕ} {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℤ[G] W]

/-- Intrinsic generation suffices for any of the auxiliary equivariant
Hurewicz identifications. Cube concatenation determines the group law. -/
lemma spanOfGenerates (a : Fin m → relativeCube (n+1) _ (base f x)) (ha : Generates a)
    [L : Group (relativePi (n+1) _ (base f x))] (hl : laws L)
    (e : relativePi (n+1) _ (base f x) ≃ W) (add : ∀ a b, e (a*b) = e a + e b)
    (act : ∀ (p : Path x x) (u v : relativeCube (n+1) _ (base f x)), along p u v →
      ∃ g : G, e (cls u) = MonoidAlgebra.single g (1 : ℤ) • e (cls v)) :
    Submodule.span ℤ[G] (Set.range fun i => e (cls (a i))) = ⊤ := by
  obtain ⟨J,hj,gen⟩ := ha
  have eql : L = J := by
    apply Group.ext
    funext u v
    induction u using Quotient.inductionOn with | _ u =>
    induction v using Quotient.inductionOn with | _ v =>
    obtain ⟨w,hw,hw'⟩ := hl 0 u v
    exact hw'.symm.trans (C1_2.mulOfProduct hj hw)
  subst J
  let S := Submodule.span ℤ[G] (Set.range fun i => e (cls (a i)))
  have one : e 1 = 0 := by simpa using (add 1 1)
  let A : Subgroup (relativePi (n+1) _ (base f x)) :=
    { carrier := e ⁻¹' S
      one_mem' := show e 1 ∈ S by rw [one]; exact S.zero_mem
      mul_mem' := fun {u v} hu hv => show e (u*v) ∈ S by rw [add]; exact S.add_mem hu hv
      inv_mem' := fun {u} hu => by
        change e u⁻¹ ∈ S
        rw [show e u⁻¹ = -e u from eq_neg_of_add_eq_zero_left (by rw [← add,inv_mul_cancel,one])]
        exact S.neg_mem hu }
  have all := gen A (fun i => Submodule.subset_span (Set.mem_range_self i)) (by
    intro p u v move mem
    obtain ⟨g,hg⟩ := act p u v move
    change e (cls u) ∈ S
    rw [hg]
    exact S.smul_mem _ mem)
  apply top_unique
  intro y _
  obtain ⟨u,rfl⟩ := e.surjective y
  exact all u

/-- Keep every entry and add exactly one constant cube in the empty case. -/
lemma nonemptyList (a : Fin m → relativeCube (n+1) _ (base f x)) (ha : Generates a) :
    ∃ b : Fin (max m 1) → relativeCube (n+1) _ (base f x),
      (∀ i, b (Fin.castLE (le_max_left m 1) i) = a i) ∧
      (m = 0 → ∀ i, cls (b i) = constantClass _ _ _) ∧ Generates b := by
  let zero : relativeCube (n+1) _ (base f x) :=
    ⟨ContinuousMap.const _ (bottom f x),fun _ _ => rfl,fun _ _ => (base f x).property⟩
  let b : Fin (max m 1) → relativeCube (n+1) _ (base f x) :=
    fun i => if h : i.val < m then a ⟨i.val,h⟩ else zero
  have old (i : Fin m) : b (Fin.castLE (le_max_left m 1) i) = a i := by
    simp [b,i.isLt]
  obtain ⟨L,hL,gen⟩ := ha
  refine ⟨b,old,?_,L,hL,?_⟩
  · intro hm i
    have h : ¬i.val < m := by omega
    dsimp only [b]
    rw [dite_eq_right h]
    rfl
  · intro S incl
    exact gen S fun i => by rw [← old i]; exact incl _
end GeneratorLists

section Assembly
open TubeAdaptedSpec TubeModelsSpec TubeLocalKernelsSpec
variable {X : TopCat.{0}} [CWStructure X] [ConnectedSpace X] [Finite (Σ i, Cell X i)]
  {ξ : Oriented X} {n m : ℕ}

/-- From a generating list in the auxiliary cellular model construct a single
expanded map. Compute the two triangles on the same adapted triangulation
at every basepoint of the expanded target. -/
lemma fromSpan (hk : 2 ≤ n+1)
    (P : Representative (2*(n+1)+1) ξ) [PathConnectedSpace P.M] (x : P.M)
    (hc : relativeConnected (n+1) (Set.range (bottom P.f))) (bi : Function.Bijective (inducedAt P.f x))
    {V : Type} [TopologicalSpace V] (v : ContinuousMap.HomotopyEquiv X V)
    (bv : Function.Bijective (inducedAt v.toFun (P.f x)))
    (K : Chains (Pi1 V (v.toFun (P.f x))))
    (e : relativePi (n+1) _ (base P.f x) ≃ homology K ↑(n+1))
    [L : Group (relativePi (n+1) _ (base P.f x))] (law : laws L)
    (add : ∀ a b, e (a*b) = e a + e b)
    (act : ∀ (p : Path x x) (a b : relativeCube (n+1) _ (base P.f x)), along p a b →
      e (cls a) = MonoidAlgebra.single
        (inducedAt v.toFun (P.f x) (inducedAt P.f x (loopClass p))) (1 : ℤ) • e (cls b))
    (d : HMarkedDisk.Spec.Chart (n+1)) (a : Fin m → relativeCube (n+1) _ (base P.f x))
    (c : Fin m → ClassData P (n+1+1)) (t : Fin m → Tube P.M (n+1+1) (n+1+1))
    (hd : HMarkedDisk.Spec.good d)
    (span : Submodule.span ℤ[Pi1 V (v.toFun (P.f x))] (Set.range fun i => e (cls (a i))) = ⊤)
    (rep : ∀ i, Represents d (a i) (c i))
    (inj : Function.Injective (fun z : Fin m × Face (n+1+1) (n+1+1) => attach (t z.1) z.2))
    (l : Fin m → ℕ) (D : ∀ i, Triv (target P) (c i).g (l i))
    (E : ∀ i, Extension (c i) (D i) (t i))
    (A : Subcomplex X) (z : FundamentalClass A.carrier (2*(n+1)+1))
    (hz : SmoothPDSpec.simplePair A _ z)
    (degree : PDSpec.pairDegreeOne (X := space P.M) (Y := X) (TopCat.ofHom P.f) P.z z)
    (simple : SimpleBoundary (M := P.M) A P.f) : MovedCut A z P t c l D E := by
  let : CompactSpace X := compactTarget
  obtain ⟨F,y,hy,hn,hv,hf,hfin,B,p,g,H,hB,hQ,iq,free,fixed,atQ,image,follows,frames,maps⟩ :=
    expandedMove P A degree.1 t inj c l D E
  let j : C(Fin m,X) := ContinuousMap.const _ y
  let := Cells.cwStructure j hf
  let Q := bottomSubcomplex j hf
  have connected := TubeTarget.cylinderConnected j
  have vertices := freeVertices j hf hv
  have tr := TubeTarget.transport extensionTorsion A (n+1) hk z hz m y hy hn hv hf hfin B hB
  obtain ⟨w,changePair,hg⟩ := movedDegree P A B (top j) (retract j) z tr degree simple g H fixed
  have sg := movedSimple j hf P A simple B hB g H fixed
  have subsetTop : B.carrier ⊆ Set.range (top j) := by rw [hB]; exact Set.image_subset_range _ _
  refine ⟨F,y,hy,hn,hv,hf,connected,hfin,B,w,p,g,H,hB,hQ,vertices,iq,free,changePair,
    hg,sg,fixed,atQ,image,maps,follows,frames,?_,?_⟩
  · apply carry (M := P.M)
    · exact fun x => (congrArg (retract j) (H.apply_zero x)).trans (retract_top j _)
    · exact fun s x hx => (congrArg (retract j) (fixed s x hx)).trans (retract_top j _)
  let := P.compact
  obtain ⟨R⟩ := TubeAdapted.adapted pieces hk P.dim t inj
  let := R.pair.cw
  refine ⟨R.pair,R.finite,R.U,R.S,R.V,R.tube_eq,R.seam_eq,R.exterior_eq,R.cover,R.overlap,
    R.boundary,R.separate,?_⟩
  intro b
  have tubes : Set.MapsTo g (unionTubes t) Q.carrier :=
    Set.mapsTo_iff_image_subset.mpr image.subset
  obtain ⟨T⟩ := TubeModels.models R Q B b g vertices (free.mono_right subsetTop) tubes hg.1
  obtain ⟨sourcePair,sourceSimple⟩ := sg
  have boundary := TubeBoundary.boundary R Q B b g T sourcePair sourceSimple
  obtain ⟨hu,hs,⟨C⟩⟩ := TubeLocalKernels.localKernels R T hk inj (bottom j) iq hQ vertices atQ
  obtain ⟨low,images⟩ := TubeCenterImages.centerImages n hk P x hc bi v bv K e L law add act
    d a c t hd span rep l D E R A B Q (top j) (retract j) z tr (bottom j) p g H
    hQ vertices atQ follows b T C
  have triangles := withBoundary T.data.first.toDiagram T.data.second.toDiagram
    T.data.third.toDiagram boundary images hu hs low
  obtain ⟨s,_,_,ind,_,_,onto,_⟩ := triangles.2
  exact readCut T C (orderedCentres T.data.first.toDiagram ind onto C.cycle C.closed C.killed
    C.simple) low triangles

end Assembly

/-- A prescribed list can be used without changing its order. When the list
is empty, the only entry is a marked constant disk. This also permits
arbitrarily many specified zero entries for subsequent stabilizations. -/
theorem forList : TubeSpec.Conclusion.prescribed := by
  intro X cw conn ξ n m k hk A z hz P degree simple hc x a gen r
  have fin : Finite (Σ i, Cell X i) := hz.1.1
  let := (Covering.cw X).2.1
  obtain ⟨path,bij⟩ := lowConnectivity hk P.f hc
  obtain ⟨b,old,zero,gb⟩ := nonemptyList a gen
  obtain ⟨d,hd⟩ := HMarkedDisk.charts k
  choose c rep using fun i => diskOfCube (P := P) d hd (b i)
  obtain ⟨t,_,_,_,_,inj,extensions⟩ := framed k hk P r c
  choose l D ext using extensions
  let E := fun i => (ext i).some
  refine ⟨b,d,c,t,l,D,E,old,zero,gb,hd,rep,inj,?_⟩
  have hM : finiteType P.M := by
    obtain ⟨R,_⟩ := simple
    let := R.cw
    let T : Subdivision.Tri P.M := ⟨R.V,R.K,R.finite,R.h,R.cells,R.interiors⟩
    exact ⟨P.M,_,R.cw,T.finiteCells,⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩
  have hX : finiteType X := ⟨X,_,inferInstance,fin,⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩
  obtain ⟨U,V,topU,topV,cwU,cwV,finU,finV,u,v,f,_,_,bv,C,W,K,_,_,_,_,_,
    e,L,law,add,act⟩ := KernelGenerators.generators P.f x n hM hX (bij x) hc
  let := L
  have span := spanOfGenerates b gb law e add (fun p s t h => ⟨_,act p s t h⟩)
  exact fromSpan hk P x hc (bij x) v bv K e law add act d b c t hd span rep inj l D E
    A z hz degree simple

/-- Assemble the ordered disks, contraction and the two based triangles.
Only cylinder connectivity of the original map enters the calculation of
the middle generators. -/
theorem assembly : TubeSpec.Conclusion.statement := by
  intro X cw conn ξ n k hk A z hz P degree simple hc
  have fin : Finite (Σ i, Cell X i) := hz.1.1
  let := (Covering.cw X).2.1
  obtain ⟨path,bij⟩ := lowConnectivity hk P.f hc
  obtain ⟨x,U,V,topU,topV,cwU,cwV,finU,finV,u,v,f,_,_,bv,C,W,K,b,_,_,_,
    e,L,law,add,act,m,d,a,c,t,hm,hd,span,rep,inj,extensions⟩ := realizeGenerators n hk P hc
  let := L
  have gen : Generates a := by
    refine ⟨L,law,?_⟩
    exact TubeCenterImages.diskInduction e add
      (fun p => inducedAt v.toFun (P.f x) (inducedAt P.f x p))
      (bv.2.comp (bij x).2) act a span
  choose l D ext using extensions
  let E := fun i => (ext i).some
  refine ⟨x,m,d,a,c,t,l,D,E,hm,gen,hd,rep,inj,?_⟩
  exact fromSpan hk P x hc (bij x) v bv K e law add act d a c t hd span rep inj l D E
    A z hz degree simple

end IndexGeometry.TOP08.Tubes
