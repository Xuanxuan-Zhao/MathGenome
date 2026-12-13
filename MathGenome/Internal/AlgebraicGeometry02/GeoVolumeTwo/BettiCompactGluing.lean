import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiCompactGluing
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiBoundaryVanishing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory Set Topology
open P202Specs P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open P202Specs.RelativeFundamentalClass P202Specs.PrismHomotopy
open P202.CompactOrientation
open GeoVolumeTwo.BettiBoundaryVanishing
namespace GeoVolumeTwo.Betti.CompactGluing
open Thickening
variable {T : Type} [TopologicalSpace T] {B : Set T}
/-- A single global homotopy collapses an open neighbourhood into the
boundary, keeping the boundary invariant. No manifold collar is needed. -/
lemma compression (hp : Polyhedral (boundaryPair T B)) :
    ∃ (U : Set T) (s : unitInterval × T → T), IsOpen U ∧ B ⊆ U ∧ Continuous s ∧
      (∀ x, s (0,x) = x) ∧ (∀ t x, x ∈ B → s (t,x) ∈ B) ∧
      ∀ x, x ∈ U → s (1,x) ∈ B := by
  obtain ⟨m,K,A,e,he⟩ := hp
  change B = e ⁻¹' A.carrier K at he
  refine ⟨e ⁻¹' neighborhood A, fun z => onSpace (X := TopCat.of T) e z.1 z.2,
    (neighborhood_open A).preimage e.continuous, ?_,
    continuous_onSpace (X := TopCat.of T) e, ?_, ?_, ?_⟩
  · rw [he]
    exact preimage_mono (neighborhood_contains A)
  · intro x
    simp [onSpace,shrink_zero]
  · intro t x hx
    rw [he] at hx ⊢
    simp only [mem_preimage,onSpace]
    erw [e.apply_symm_apply]
    exact shrink_mem A _ hx t
  · intro x hx
    rw [he]
    simp only [mem_preimage,onSpace]
    erw [e.apply_symm_apply]
    exact shrink_end A _ hx

variable [CompactSpace T] [T2Space T]

lemma compose {P Q S : Pair.{0}} (i : P ⟶ Q) (j : Q ⟶ S)
    (n : ℕ) (a : H P n) :
    push j n (push i n a) = push (i ≫ j) n a := by
  unfold push
  rw [CategoryTheory.Functor.map_comp]
  rfl

variable {A R : Set T} {n : ℕ} (o : ∀ x : T, x ∈ R → H (localPair T x) n)

def Nearby (A K : Set T) : Prop :=
  ∃ L : Set T, K ⊆ interior L ∧ Disjoint L A ∧ Realizes o L

lemma combine (hp : Polyhedral (boundaryPair T A)) (hd : Detects A R n)
    {K L : Set T} (hk : IsCompact K) (hl : IsCompact L)
    (hu : Nearby o A K) (hv : Nearby o A L) : Nearby o A (K ∪ L) := by
  obtain ⟨U,hku,hua,u,hu⟩ := hu
  obtain ⟨W,hlw,hwa,v,hv⟩ := hv
  obtain ⟨C,hc,hkc,hcu⟩ := exists_compact_between hk isOpen_interior hku
  obtain ⟨D,hd',hld,hdw⟩ := exists_compact_between hl isOpen_interior hlw
  have ci : C ⊆ U := hcu.trans interior_subset
  have di : D ⊆ W := hdw.trans interior_subset
  obtain ⟨V,hsv,hvt,hp'⟩ := polyhedralSandwich hp
    (isOpen_interior.inter isOpen_interior).isClosed_compl
    (hc.isClosed.inter hd'.isClosed).isOpen_compl (compl_subset_compl.mpr (inter_subset_inter hcu hdw))
  have av : A ⊆ V := fun _ ha => hsv fun h => disjoint_left.mp hua (interior_subset h.1) ha
  have uv : Uᶜ ⊆ V := fun _ hx => hsv fun h => hx (interior_subset h.1)
  have wv : Wᶜ ⊆ V := fun _ hx => hsv fun h => hx (interior_subset h.2)
  have eq : push (Triple.tripleProjection uv) n u = push (Triple.tripleProjection wv) n v := by
    apply hd V av hp'
    intro x hr hx
    rw [compose, compose]
    exact (hu x (not_not.mp (mt (@uv x) hx)) hr).trans
      (hv x (not_not.mp (mt (@wv x) hx)) hr).symm
  let a := push (supportMap ci) n u
  let b := push (supportMap di) n v
  have hab : push (supportMap (inter_subset_left (t := D))) n a =
      push (supportMap (inter_subset_right (s := C))) n b := by
    unfold a b
    have e := congrArg (push (Triple.tripleProjection hvt) n) eq
    rw [compose, compose] at e ⊢
    exact e
  obtain ⟨z,hz,hz'⟩ := (supportGluing ℚ C D hc hd').2 n a b hab
  refine ⟨C ∪ D, union_subset (hkc.trans (interior_mono subset_union_left))
    (hld.trans (interior_mono subset_union_right)),
    disjoint_union_left.mpr ⟨hua.mono_left ci,hwa.mono_left di⟩,z,?_⟩
  rintro x (hx|hx) hr
  · change restrictPoint ℚ _ n z = _
    rw [← P202.LocalOrientation.restrictPoint_supportLinear ℚ subset_union_left hx _ z,hz]
    change push (pointMap hx) n (push (supportMap ci) n u) = _
    rw [compose]
    exact hu x (ci hx) hr
  · change restrictPoint ℚ _ n z = _
    rw [← P202.LocalOrientation.restrictPoint_supportLinear ℚ subset_union_right hx _ z,hz']
    change push (pointMap hx) n (push (supportMap di) n v) = _
    rw [compose]
    exact hv x (di hx) hr

lemma onCompact (hp : Polyhedral (boundaryPair T A)) (hd : Detects A R n)
    (patch : ∀ x ∉ A, ∃ W : Set T, IsOpen W ∧ x ∈ W ∧ Disjoint W A ∧
      ∀ K : Set T, IsCompact K → K ⊆ W → Realizes o K)
    (K : Set T) (hk : IsCompact K) (ha : Disjoint K A) : Realizes o K := by
  have pieces (i : K) : ∃ C : Set T, IsCompact C ∧ i.val ∈ interior C ∧
      ∀ J : Set T, IsCompact J → J ⊆ C → Nearby o A J := by
    obtain ⟨W,hw,hi,hw',p⟩ := patch i.val (disjoint_left.mp ha i.property)
    obtain ⟨C,hc,hic,hcw⟩ := exists_compact_between isCompact_singleton hw (singleton_subset_iff.mpr hi)
    refine ⟨C,hc,hic (mem_singleton _),?_⟩
    intro J hj hjc
    obtain ⟨D,hD,hjD,hDw⟩ := exists_compact_between hj hw (hjc.trans hcw)
    exact ⟨D,hjD,hw'.mono_left hDw,p D hD hDw⟩
  choose C hc hi hj using pieces
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun i => interior (C i))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hi ⟨x,hx⟩⟩)
  have h0 : Nearby o A ∅ := ⟨∅,empty_subset _,by simp,0,fun _ hx => hx.elim⟩
  obtain ⟨L,hL,_,u,hu⟩ := finite_compact_union (Nearby o A) h0
    (fun _ _ h k a b _ => combine o hp hd h k a b) s C (fun i _ => hc i) (fun i _ => hj i)
  have kl : K ⊆ L := by
    intro x hx
    obtain ⟨i,his,hix⟩ := mem_iUnion₂.mp (hs hx)
    exact interior_subset (hL (mem_iUnion₂.mpr ⟨i,his,interior_subset hix⟩))
  refine ⟨push (supportMap kl) n u,fun x hx hr => ?_⟩
  rw [compose]
  exact hu x (kl hx) hr

/-- Compression gives a left inverse to enlarging the boundary to a
polyhedral neighbourhood. Thus a single compact set suffices for detection. -/
lemma compactTest (hp : Polyhedral (boundaryPair T A)) (hd : Detects A R n) :
    ∃ K : Set T, IsCompact K ∧ Disjoint K A ∧
      ∀ u v : H (boundaryPair T A) n, (∀ x ∈ K, x ∈ R → ∀ hx : x ∉ A,
        push (atPoint hx) n u = push (atPoint hx) n v) → u = v := by
  obtain ⟨U,s,hu,hau,hc,hz,hs,he⟩ := compression hp
  have ca : IsClosed A := closed hp
  obtain ⟨C,hc',hac,hcu⟩ := exists_compact_between ca.isCompact hu hau
  obtain ⟨V,hcv,hvu,hv⟩ := polyhedralSandwich hp hc'.isClosed hu hcu
  have av := (hac.trans interior_subset).trans hcv
  refine ⟨(interior C)ᶜ,isOpen_interior.isClosed_compl.isCompact,
    disjoint_left.mpr (fun _ hx ha => hx (hac ha)),?_⟩
  intro u v huv
  let i := Triple.tripleProjection av
  let r : boundaryPair T V ⟶ boundaryPair T A :=
    ⟨TopCat.ofHom ⟨fun x => s (1,x),hc.comp (continuous_const.prodMk continuous_id)⟩,
      fun x hx => he x (hvu hx)⟩
  have Ht : PairHomotopy (𝟙 (boundaryPair T A)) (i ≫ r) :=
    ⟨⟨⟨s,hc⟩,hz,fun _ => rfl⟩,fun t x => hs t x.val x.property⟩
  have eq : push i n u = push i n v := by
    apply hd V av hv
    intro x hr hx
    rw [compose,compose]
    exact huv x (fun h => hx (hcv (interior_subset h))) hr (fun h => hx (av h))
  let F := relativeHomologyFunctor ℚ ℚ n
  have hi : F.map i ≫ F.map r = 𝟙 _ := by
    rw [← F.map_comp]
    exact (P202.PrismHomotopy.relativeHomology ℚ ℚ Ht n).1.symm.trans (F.map_id _)
  change (𝟙 (F.obj (boundaryPair T A))) u = (𝟙 (F.obj (boundaryPair T A))) v
  rw [← hi, ModuleCat.comp_apply, ModuleCat.comp_apply]
  exact congrArg (F.map r) eq

lemma realizeTest (hp : Polyhedral (boundaryPair T A))
    (realize : ∀ L, IsCompact L → Disjoint L A → Realizes o L)
    (K : Set T) (hk : IsCompact K) (ha : Disjoint K A) :
    ∃ u : H (boundaryPair T A) n, ∀ x ∈ K, ∀ hr : x ∈ R, ∀ hx : x ∉ A,
      push (atPoint hx) n u = o x hr := by
  obtain ⟨U,s,hu,hau,hc,hz,hs,he⟩ := compression hp
  have ca : IsClosed A := closed hp
  have hsub : (univ : Set unitInterval) ×ˢ A ⊆ s ⁻¹' Kᶜ := by
    rintro ⟨t,b⟩ ⟨_,hb⟩ h
    exact disjoint_left.mp ha h (hs t b hb)
  obtain ⟨W,V,_,hv,hw,hav,hv'⟩ := generalized_tube_lemma
    isCompact_univ ca.isCompact (hk.isClosed.isOpen_compl.preimage hc) hsub
  let L := (U ∩ V)ᶜ
  obtain ⟨a,ha'⟩ := realize L (hu.inter hv).isClosed_compl.isCompact
    (disjoint_left.mpr fun _ h h' => h ⟨hau h',hav h'⟩)
  let r : supportedPair T L ⟶ boundaryPair T A :=
    ⟨TopCat.ofHom ⟨fun x => s (1,x),hc.comp (continuous_const.prodMk continuous_id)⟩,
      fun x hx => he x (not_not.mp hx).1⟩
  refine ⟨push r n a,?_⟩
  intro x hx hr hxa
  have avoid (t : unitInterval) (y : T) (hy : y ∈ V) : s (t,y) ≠ x :=
    fun h => hv' (show (t,y) ∈ W ×ˢ V from ⟨hw trivial,hy⟩) (h.symm ▸ hx)
  have hxl : x ∈ L := fun h => avoid 0 x h.2 (hz _)
  have Ht : PairHomotopy (pointMap hxl) (r ≫ atPoint hxa) := by
    refine ⟨⟨⟨s,hc⟩,hz,fun _ => rfl⟩,?_⟩
    intro t y
    exact avoid t y.val (not_not.mp y.property).2
  rw [compose]
  have e := (P202.PrismHomotopy.relativeHomology ℚ ℚ Ht n).1
  unfold push
  rw [← e]
  exact ha' x hxl hr

theorem gluingThm : gluing := by
  intro T _ _ _ A R hp _ hr n o hd patch
  obtain ⟨K,hk,ha,test⟩ := compactTest hp hd
  have lift := realizeTest o hp (onCompact o hp hd patch)
  obtain ⟨u,hu⟩ := lift K hk ha
  refine ⟨u,?_⟩
  intro x hx hxa
  obtain ⟨v,hv⟩ := lift (insert x K) (hk.insert x)
    (disjoint_insert_left.mpr ⟨disjoint_left.mp hr hx,ha⟩)
  have eq : u = v := test u v fun y hy h h' =>
    (hu y hy h h').trans (hv y (mem_insert_of_mem _ hy) h h').symm
  rw [eq]
  exact hv x (mem_insert _ _) hx hxa

end GeoVolumeTwo.Betti.CompactGluing
