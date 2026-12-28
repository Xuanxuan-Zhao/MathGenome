import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BNumerable
namespace JointTopology.Bundles
open Set Function Filter Topology

theorem pullPartition : Expected.pullPartition := by
  intro X Y _ _ ι U ρ h f hf
  let τ : PartitionOfUnity ι Y univ :=
    { toFun := fun i => (ρ i).comp ⟨f,hf⟩
      locallyFinite' := ρ.locallyFinite.preimage_continuous hf
      nonneg' := fun i y => ρ.nonneg i (f y)
      sum_eq_one' := fun y _ => ρ.sum_eq_one (mem_univ (f y))
      sum_le_one' := fun y => ρ.sum_le_one (f y) }
  refine ⟨τ, fun i => ?_, fun _ _ => rfl⟩
  exact (closure_minimal (preimage_mono (subset_closure (s := support (ρ i))))
    (isClosed_closure.preimage hf)).trans (preimage_mono (h i))

theorem pullNumerable : Expected.pullNumerable := by
  rintro X Y _ _ ι U ⟨ho,hc,ρ,h⟩ f hf
  obtain ⟨τ,ht,_⟩ := pullPartition ρ h f hf
  exact ⟨fun i => (ho i).preimage hf, fun y => hc (f y), τ, ht⟩

theorem paracompactNumerable : Expected.paracompactNumerable := by
  intro X _ _ _ ι U ho hc
  exact ⟨ho,hc,PartitionOfUnity.exists_isSubordinate isClosed_univ U ho
    (fun x _ => mem_iUnion.mpr (hc x))⟩

theorem interPartition : Expected.interPartition := by
  intro X _ ι κ U V ρ σ h k
  classical
  let w : ι × κ → C(X, ℝ) := fun p => ρ p.1 * σ p.2
  have lf : LocallyFinite fun p => support (w p) := by
    intro x
    obtain ⟨a,ha,fa⟩ := ρ.locallyFinite x
    obtain ⟨b,hb,fb⟩ := σ.locallyFinite x
    refine ⟨a ∩ b, inter_mem ha hb, (fa.prod fb).subset ?_⟩
    rintro ⟨i,j⟩ ⟨y,hy,hy₁,hy₂⟩
    change ρ i y * σ j y ≠ 0 at hy
    exact ⟨⟨y,left_ne_zero_of_mul hy,hy₁⟩,⟨y,right_ne_zero_of_mul hy,hy₂⟩⟩
  have total (x : X) : ∑ᶠ p, w p x = 1 := by
    rw [finsum_eq_sum_of_support_subset _ (s := ρ.finsupport x ×ˢ σ.finsupport x),
      Finset.sum_product]
    · change ∑ i ∈ ρ.finsupport x, ∑ j ∈ σ.finsupport x, ρ i x * σ j x = 1
      simp only [← Finset.mul_sum, σ.sum_finsupport (mem_univ x), mul_one]
      exact ρ.sum_finsupport (mem_univ x)
    · rintro ⟨i,j⟩ (hij : ρ i x * σ j x ≠ 0)
      exact Finset.mem_product.mpr ⟨(ρ.mem_finsupport x).mpr (left_ne_zero_of_mul hij),
        (σ.mem_finsupport x).mpr (right_ne_zero_of_mul hij)⟩
  let τ : PartitionOfUnity (ι × κ) X univ :=
    ⟨w,lf,fun p x => mul_nonneg (ρ.nonneg p.1 x) (σ.nonneg p.2 x),
      fun x _ => total x,fun x => (total x).le⟩
  refine ⟨τ, fun p x hx => ?_,fun _ _ _ => rfl⟩
  change x ∈ tsupport (fun y => ρ p.1 y * σ p.2 y) at hx
  exact ⟨h _ (tsupport_mul_subset_left hx), k _ (tsupport_mul_subset_right hx)⟩

theorem prodPartition : Expected.prodPartition := by
  intro X Y _ _ ι κ U V ρ σ h k
  obtain ⟨a,ha,ea⟩ := pullPartition ρ h (Prod.fst : X × Y → X) continuous_fst
  obtain ⟨b,hb,eb⟩ := pullPartition σ k (Prod.snd : X × Y → Y) continuous_snd
  obtain ⟨τ,ht,e⟩ := interPartition a b ha hb
  exact ⟨τ,ht,fun i j x y => by rw [e,ea,eb]⟩

theorem chartPartition : Expected.chartPartition := by
  intro X _ ι κ U ρ ho h V σ hs
  classical
  let g (i : ι) (j : κ i) (x : X) : ℝ :=
    if hx : x ∈ U i then σ i j ⟨x,hx⟩ else 0
  have ge (i : ι) (j : κ i) (x : U i) : g i j x = σ i j x :=
    dite_eq_left x.property
  have gc (i : ι) (j : κ i) : ContinuousOn (g i j) (U i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (σ i j).continuous.congr fun x => (ge i j x).symm
  let w : (Σ i, κ i) → C(X, ℝ) := fun p =>
    ⟨fun x => ρ p.1 x * g p.1 p.2 x,
      ρ.continuous_smul (g := g p.1 p.2) (i := p.1) fun x hx =>
        (gc _ _).continuousAt ((ho _).mem_nhds (h _ hx))⟩
  have nn (p : Σ i, κ i) (x : X) : 0 ≤ w p x := by
    apply mul_nonneg (ρ.nonneg p.1 x)
    unfold g
    split
    · exact (σ _).nonneg _ _
    · exact le_rfl
  -- Near x only charts whose closed base support contains x are needed.
  let B (x : X) (i : ι) : Finset (κ i) :=
    if hx : x ∈ U i then (σ i).fintsupport ⟨x,hx⟩ else ∅
  let S (x : X) := (ρ.fintsupport x).sigma (B x)
  have inside (x : X) (i : ι) (hi : i ∈ ρ.fintsupport x) : x ∈ U i :=
    h i ((ρ.mem_fintsupport_iff x i).mp hi)
  have bound (x : X) : ∀ᶠ y in 𝓝 x, support (fun p => w p y) ⊆ ↑(S x) := by
    have localBound : ∀ᶠ y in 𝓝 x, ∀ i ∈ (↑(ρ.fintsupport x) : Set ι),
        ∀ j, g i j y ≠ 0 → j ∈ B x i := by
      apply (eventually_all_finite (ρ.fintsupport x).finite_toSet).mpr
      intro i hi
      have hx := inside x i hi
      have hn := (ho i).isOpenMap_subtype_val.image_mem_nhds
        ((σ i).eventually_finsupport_subset ⟨x,hx⟩)
      filter_upwards [hn] with y hy
      obtain ⟨z,hz,rfl⟩ := hy
      intro j hj
      rw [ge] at hj
      simp only [B, dite_eq_left hx]
      exact hz (((σ i).mem_finsupport z).mpr hj)
    filter_upwards [ρ.eventually_finsupport_subset x,localBound] with y hy hb
    rintro ⟨i,j⟩ (hw : ρ i y * g i j y ≠ 0)
    have hi := hy ((ρ.mem_finsupport y (i := i)).mpr (left_ne_zero_of_mul hw))
    exact Finset.mem_sigma.mpr ⟨hi,hb i hi j (right_ne_zero_of_mul hw)⟩
  have lf : LocallyFinite fun p => support (w p) := by
    intro x
    refine ⟨{y | support (fun p => w p y) ⊆ ↑(S x)},bound x,
      (S x).finite_toSet.subset ?_⟩
    rintro p ⟨y,hy,hb⟩
    exact hb hy
  have total (x : X) : ∑ᶠ p, w p x = 1 := by
    rw [finsum_eq_sum_of_support_subset _ (bound x).self_of_nhds]
    unfold S
    rw [Finset.sum_sigma]
    refine Eq.trans ?_ (ρ.sum_finsupport' (mem_univ x) (ρ.finsupport_subset_fintsupport x))
    apply Finset.sum_congr rfl
    intro i hi
    have hx := inside x i hi
    change ∑ j ∈ B x i, ρ i x * g i j x = ρ i x
    simp only [B,g,dite_eq_left hx,← Finset.mul_sum,
      (σ i).sum_finsupport' (mem_univ _) ((σ i).finsupport_subset_fintsupport ⟨x,hx⟩), mul_one]
  let τ : PartitionOfUnity (Σ i, κ i) X univ :=
    ⟨w,lf,nn,fun x _ => total x,fun x => (total x).le⟩
  refine ⟨τ,?_,fun i j x => congrArg (ρ i x * ·) (ge i j x),?_⟩
  · rintro ⟨i,j⟩ x hx
    change x ∈ tsupport (fun y => ρ i y * g i j y) at hx
    have hu := h i (tsupport_mul_subset_left hx)
    refine ⟨⟨x,hu⟩,hs i j ?_,rfl⟩
    have hg : (⟨x,hu⟩ : U i) ∈ Subtype.val ⁻¹' closure (support (g i j)) :=
      tsupport_mul_subset_right hx
    rw [(ho i).isOpenMap_subtype_val.preimage_closure_eq_closure_preimage
      continuous_subtype_val] at hg
    apply closure_mono _ hg
    intro z hz
    change g i j z ≠ 0 at hz
    rw [ge] at hz
    exact hz
  · intro i j x hx
    change ρ i x * g i j x = 0
    simp [g,hx]

end JointTopology.Bundles
