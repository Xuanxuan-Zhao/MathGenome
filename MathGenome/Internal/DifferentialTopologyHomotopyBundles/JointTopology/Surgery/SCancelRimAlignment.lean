import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelRimAlignment
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport

noncomputable section
namespace JointTopology.Cancellation.StepCompare.RimAlignment
open HandleData SurgeryData Set Filter Topology SmoothManifolds Surgery.Remark
universe u v
set_option maxHeartbeats 600000

section Patch
variable {X : Type v} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space Y] [CompactSpace Y] {P : Plots X} {Q : Plots Y} {j : X → Y}

/-- Extend a change of product coordinates by identity, preserving inverse plot tests. -/
theorem extendPatch (hj : openProduct P Q j)
    (hc : ∀ {n} {s : Set (ModelData.Euclidean n)} {f : s → Y} {x : s},
      Q s f x → ContinuousAt f x)
    (hg : ∀ {n} {s : Set (ModelData.Euclidean n)} {f g : s → Y} {x : s},
      Q s f x → f =ᶠ[𝓝 x] g → Q s g x)
    (e : X ≃ₜ X) (he : Preserves P P e)
    {K : Set X} (hk : IsCompact K) (hs : EqOn e id Kᶜ) :
    ∃ E : Y ≃ₜ Y, Preserves Q Q E ∧ (∀ p, E (j p) = j (e p)) ∧
      ∀ y, y ∉ j '' K → ⇑E =ᶠ[𝓝 y] id := by
  classical
  let i := Equiv.ofInjective j hj.1.injective
  let F : Equiv.Perm Y := Equiv.Perm.extendDomain e.toEquiv i
  have onj (p : X) : F (j p) = j (e p) :=
    Equiv.Perm.extendDomain_apply_image e.toEquiv i p
  have off (y : Y) (hy : y ∉ j '' K) : ⇑F =ᶠ[𝓝 y] id := by
    filter_upwards [(hk.image hj.1.continuous).isClosed.isOpen_compl.mem_nhds hy] with z hz
    by_cases h : z ∈ range j
    · obtain ⟨p,rfl⟩ := h
      rw [onj,hs (show p ∈ Kᶜ from fun hp => hz ⟨p,hp,rfl⟩)]
      rfl
    exact Equiv.Perm.extendDomain_apply_not_subtype e.toEquiv i h
  have cf : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases h : y ∈ j '' K
    · obtain ⟨p,_,rfl⟩ := h
      apply hj.1.continuousAt_iff.mp
      rw [show F ∘ j = j ∘ e from funext onj]
      exact (hj.1.continuous.comp e.continuous).continuousAt
    exact continuousAt_id.congr (off y h).symm
  let E : Y ≃ₜ Y := cf.homeoOfEquivCompactToT2
  refine ⟨E,?_,onj,off⟩
  intro _ n s f x hx
  have aux (c : ContinuousAt f x) : Q s f x ↔ Q s (E ∘ f) x := by
    by_cases h : f x ∈ range j
    · obtain ⟨p,hp⟩ := h
      let : Nonempty X := ⟨p⟩
      let a := Function.invFun j ∘ f
      have ea : j ∘ a =ᶠ[𝓝 x] f := by
        filter_upwards [c.preimage_mem_nhds (hj.1.isOpen_range.mem_nhds
          (show f x ∈ range j from ⟨p,hp⟩))] with y hy using Function.invFun_eq hy
      have eb : j ∘ (e ∘ a) =ᶠ[𝓝 x] E ∘ f := by
        filter_upwards [ea] with y hy using (onj (a y)).symm.trans (congrArg E hy)
      have hq := (hj.2 _ n s a x rfl).symm.trans
        ((he _ n s a x rfl).trans (hj.2 _ n s (e ∘ a) x rfl))
      exact ⟨fun h => hg (hq.mp (hg h ea.symm)) eb,fun h => hg (hq.mpr (hg h eb.symm)) ea⟩
    have eq : E ∘ f =ᶠ[𝓝 x] f := c.eventually (off _ (fun hm => h (image_subset_range _ _ hm)))
    exact ⟨fun ht => hg ht eq.symm,fun ht => hg ht eq⟩
  exact ⟨fun h => (aux (hc h)).mp h,
    fun h => (aux (E.isEmbedding.continuousAt_iff.mpr (hc h))).mpr h⟩
end Patch

variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}

theorem handleContinuous {m} {s : Set (ModelData.Euclidean m)}
    {f : s → Handle k q} {x : s} (h : handlePlots k q s f x) : ContinuousAt f x := by
  obtain ⟨U,ho,hx,g,hg,he⟩ := h
  have hc : ContinuousAt (fun y => ((f y).1.val,(f y).2.val)) x :=
    ((hg.continuousOn.continuousAt (ho.mem_nhds hx)).comp
      continuous_subtype_val.continuousAt).congr he
  exact (IsEmbedding.subtypeVal.continuousAt_iff.mpr hc.fst).prodMk
    (IsEmbedding.subtypeVal.continuousAt_iff.mpr hc.snd)

theorem handleCongr {m} {s : Set (ModelData.Euclidean m)}
    {f g : s → Handle k q} {x : s} (h : handlePlots k q s f x)
    (e : f =ᶠ[𝓝 x] g) : handlePlots k q s g x := by
  obtain ⟨U,ho,hx,l,hl,he⟩ := h
  exact ⟨U,ho,hx,l,hl,he.trans (e.fun_comp _)⟩

abbrev Left (L : Attachment W Y a) := Rim k q × leftHalf L.rounding.radius
abbrev Right (L : Attachment W Y a) := Rim k q × quadrant L.rounding.radius

def Same (L : Attachment W Y a) (p : Left L) (b : Right L) : Prop :=
  p.1 = b.1 ∧ p.2.val = b.2.val

theorem same_iff (L : Attachment W Y a) (p : Left L) (b : Right L) :
    Same L p b ↔ L.old (L.rounding.left p) = L.block (L.rounding.right b) := by
  rw [L.rounding.oldChart, L.rounding.blockChart, L.rounding.product.1.injective.eq_iff,
    Prod.mk.injEq, L.rounding.change.injective.eq_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_,fun h => ?_⟩
  · apply Subtype.ext
    exact h
  · exact congrArg (fun x : angle L.rounding.radius => x.val) h

theorem opposite (L : Attachment W Y a) (b : Right L)
    (hb : L.rounding.right b ∈ range wall) :
    ∃ p : Left L, Same L p b := by
  have hz := (L.rounding.rightWall b).mp hb
  exact ⟨(b.1,⟨b.2.val,b.2.property.1,hz.ge⟩),rfl,rfl⟩

theorem wallInjective : Function.Injective (wall (k := k) (q := q)) := by
  intro z w h
  exact Prod.ext (Subtype.ext (congrArg (fun p : Handle k q => p.1.val) h)) (congrArg (fun p : Handle k q => p.2) h)

/-- Recover the same marking on the entire foot from equality of local coordinates
on the overlap. The support on the old side avoids the uncovered part of the foot. -/
theorem recoverWall (L : Attachment W Y a)
    (l : Left L ≃ₜ Left L) (b : Right L ≃ₜ Right L)
    (compat : ∀ p t, Same L p t ↔ Same L (l p) (b t))
    (F : W.X ≃ₜ W.X) (G : Handle k q ≃ₜ Handle k q)
    (fl : ∀ p, F (L.rounding.left p) = L.rounding.left (l p))
    (gb : ∀ p, G (L.rounding.right p) = L.rounding.right (b p))
    (fo : ∀ z, wall z ∉ range L.rounding.right → F (a z) = a z)
    (go : ∀ p, p ∉ range L.rounding.right → G p = p) :
    ∃ ρ : Wall k q ≃ Wall k q, (∀ z, F (a z) = a (ρ z)) ∧
      ∀ z, G (wall z) = wall (ρ z) := by
  have eq (p t) : L.old (L.rounding.left p) = L.block (L.rounding.right t) ↔
      L.old (F (L.rounding.left p)) = L.block (G (L.rounding.right t)) := by
    rw [fl,gb,← same_iff,← same_iff,compat]
  have ex (z : Wall k q) : ∃ w, F (a z) = a w ∧ G (wall z) = wall w := by
    by_cases hz : wall z ∈ range L.rounding.right
    · obtain ⟨t,ht⟩ := hz
      obtain ⟨p,hp⟩ := opposite L t ⟨z,ht.symm⟩
      have h := (same_iff L p t).mp hp
      have ha : L.rounding.left p = a z := L.oldEmb.injective
        (h.trans ((congrArg L.block ht).trans ((L.meet _ _).mpr ⟨z,rfl,rfl⟩).symm))
      have h' := (eq p t).mp h
      rw [ha,ht] at h'
      obtain ⟨w,hw,hw'⟩ := (L.meet _ _).mp h'
      exact ⟨w,hw.symm,hw'.symm⟩
    exact ⟨z,fo z hz,go _ hz⟩
  choose ρ hf hg using ex
  have hi : Function.Injective ρ := fun _ _ h => wallInjective (G.injective
    ((hg _).trans ((congrArg wall h).trans (hg _).symm)))
  have hs : Function.Surjective ρ := by
    intro z
    by_cases hz : wall z ∈ range L.rounding.right
    · obtain ⟨t,ht⟩ := hz
      obtain ⟨p,hp⟩ := opposite L t ⟨z,ht.symm⟩
      have h := (eq (l.symm p) (b.symm t)).mpr (by
        rw [fl,gb,l.apply_symm_apply,b.apply_symm_apply]
        exact (same_iff L p t).mp hp)
      obtain ⟨w,_,hw⟩ := (L.meet _ _).mp h
      refine ⟨w,wallInjective ?_⟩
      rw [← hg,hw,gb,b.apply_symm_apply,ht]
    exact ⟨z,wallInjective ((hg _).symm.trans (go _ hz))⟩
  exact ⟨Equiv.ofBijective ρ ⟨hi,hs⟩,hf,hg⟩

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

variable {d : ℕ} {A M P₁ P₂ : Closed.{u} d}
  {D : Cobordism A M} {E₁ : Cobordism A P₁} {E₂ : Cobordism A P₂}
  {N : Framing M k q}

theorem safeOpen (c : Collared D) (L : Attachment D.W E₁.W (D.outgoing.map ∘ N.a)) :
    ∃ U : Set (Left L), IsOpen U ∧ (∀ p, p.2.val = (0,0) → p ∈ U) ∧
      (∀ x, D.incoming.map x ∉ L.rounding.left '' U) ∧
      ∀ z, wall z ∉ range L.rounding.right →
        (D.outgoing.map ∘ N.a) z ∉ L.rounding.left '' U := by
  let : T2Space D.W.X := D.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace A.X := A.closed.1
  have ci : Continuous D.incoming.map := by
    rw [show D.incoming.map = fun x => c.left.j (x,⟨0,le_rfl,c.left.pos⟩)
      from funext fun x => (c.left.base x).symm]
    exact c.left.product.1.continuous.comp (continuous_id.prodMk continuous_const)
  let B : Set (Wall k q) := wall ⁻¹' (range L.rounding.right)ᶜ
  have cw : Continuous (wall (k := k) (q := q)) := by unfold wall; fun_prop
  have cb : IsCompact B :=
    (L.rounding.rightProduct.1.isOpen_range.isClosed_compl.preimage cw).isCompact
  let a := D.outgoing.map ∘ N.a
  have hclosed := ((isCompact_range ci).union (cb.image L.foot.2.2.1.continuous)).isClosed
  refine ⟨L.rounding.left ⁻¹' (range D.incoming.map ∪ a '' B)ᶜ,
    hclosed.isOpen_compl.preimage L.rounding.leftProduct.1.continuous,?_,?_,?_⟩
  · intro p hp
    let t : Right L := (p.1,⟨p.2.val,p.2.property.1,by rw [hp]; exact ⟨le_rfl,le_rfl⟩⟩)
    have he := (same_iff L p t).mp ⟨rfl,rfl⟩
    have ht := L.rounding.center t hp
    have ha : L.rounding.left p = a (rim p.1) := L.oldEmb.injective
      (he.trans ((congrArg L.block ht).trans ((L.meet _ _).mpr ⟨rim p.1,rfl,rfl⟩).symm))
    change L.rounding.left p ∉ range D.incoming.map ∪ a '' B
    rw [ha]
    rintro (⟨x,hx⟩ | ⟨z,hz,heq⟩)
    · exact disjoint_left.mp D.separate
        (show D.outgoing.incl (N.a (rim p.1)) ∈ range D.incoming.incl from
          ⟨x,Subtype.ext hx⟩) ⟨_,rfl⟩
    · have ez : z = rim p.1 := L.foot.2.2.1.injective heq
      subst z
      exact hz ⟨t,ht⟩
  · rintro x ⟨p,hp,he⟩
    exact hp (Or.inl ⟨x,he.symm⟩)
  · rintro z hz ⟨p,hp,he⟩
    exact hp (Or.inr ⟨z,hz,he.symm⟩)

/-- Compactness makes the radius uniform even if the identifications have
only been proved as germs at individual rim points. -/
theorem uniformSquare {S : Set Plane} (h0 : (0,0) ∈ S)
    {P : Rim k q × S → Prop}
    (h : ∀ p : Rim k q × S, p.2.val = (0,0) → ∀ᶠ y in 𝓝 p, P y) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : Rim k q × S, p.2.val ∈ square r → P p := by
  let o : S := ⟨(0,0),h0⟩
  have hs : (univ : Set (Rim k q)) ×ˢ {o} ⊆ interior {x | P x} := by
    rintro ⟨z,t⟩ ⟨_,ht⟩
    change t = o at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h _ rfl)
  obtain ⟨U,V,_,hv,hu,ho,hsub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior hs
  obtain ⟨r,hr,hrv⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (ho (mem_singleton o)))
  refine ⟨r,hr,fun p hp => interior_subset (hsub ⟨hu (mem_univ _),hrv ?_⟩)⟩
  change dist p.2.val ((0,0) : Plane) < r
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
  exact hp

def SupportedPair (L : Attachment W Y a) (R : Attachment W Z a) : Prop :=
  ∀ U : Set (Left L), IsOpen U → (∀ p, p.2.val = (0,0) → p ∈ U) →
  ∃ (l : Left L ≃ₜ Left L) (b : Right L ≃ₜ Right L)
    (K : Set (Left L)) (J : Set (Right L)),
    IsCompact K ∧ K ⊆ U ∧ EqOn l id Kᶜ ∧ IsCompact J ∧ EqOn b id Jᶜ ∧
    Preserves (seamPlots k q _) (seamPlots k q _) l ∧
    Preserves (seamPlots k q _) (seamPlots k q _) b ∧
    (∀ p t, Same L p t ↔ Same L (l p) (b t)) ∧
    (∀ p : Left L, p.2.val = (0,0) → ∀ᶠ y in 𝓝 p, ∀ t : leftHalf R.rounding.radius,
      y.2.val = t.val → L.rounding.left (l y) = R.rounding.left (y.1,t)) ∧
    (∀ p : Right L, p.2.val = (0,0) → ∀ᶠ y in 𝓝 p, ∀ t : quadrant R.rounding.radius,
      y.2.val = t.val → L.rounding.right (b y) = R.rounding.right (y.1,t))

theorem assemble (patch : ∀ {d k q : ℕ} [NeZero k] [NeZero q]
    {A M P₁ P₂ : Closed.{u} d} {D : Cobordism A M}
    {E₁ : Cobordism A P₁} {E₂ : Cobordism A P₂}
    (N : Framing M (k+1) q) (T₁ : Step D.outgoing E₁.outgoing N)
    (T₂ : Step D.outgoing E₂.outgoing N), SupportedPair T₁.glue T₂.glue) :
    alignRimType.{u} := by
  intro d k q _ _ A M P₁ P₂ D E₁ E₂ c N T₁ T₂ _ _
  let L := T₁.glue
  let R := T₂.glue
  let : T2Space D.W.X := D.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace D.W.X := D.compact
  obtain ⟨U,hu,h0,hi,ho⟩ := safeOpen (N := N) c L
  obtain ⟨l,b,K,J,hk,hku,hl,hj,hb,pl,pb,compat,gl,gb⟩ := patch N T₁ T₂ U hu h0
  obtain ⟨F,hf,fl,fo⟩ := extendPatch L.rounding.leftProduct (fun h => h.1)
    CollarComparison.charts_congr l pl hk hl
  obtain ⟨G,hg,gt,go⟩ := extendPatch L.rounding.rightProduct handleContinuous
    handleCongr b pb hj hb
  obtain ⟨ρ,hρ,gρ⟩ := recoverWall L l b compat F G fl gt
    (fun z hz => (fo _ (fun h => ho z hz (image_mono hku h))).eq_of_nhds)
    (fun p hp => (go _ (fun h => hp (image_subset_range _ _ h))).eq_of_nhds)
  have hL := L.rounding.pos.trans L.rounding.small
  have hR := R.rounding.pos.trans R.rounding.small
  have hsq : ((0,0) : Plane) ∈ square L.rounding.radius := by
    simpa [square] using hL
  obtain ⟨r,hr,ar⟩ := uniformSquare (k := k+1) (q := q)
    (S := leftHalf L.rounding.radius) ⟨hsq,le_rfl⟩ gl
  obtain ⟨s,hs,as'⟩ := uniformSquare (k := k+1) (q := q)
    (S := quadrant L.rounding.radius) ⟨hsq,le_rfl,le_rfl⟩ gb
  let t := min (min L.rounding.radius R.rounding.radius) (min r s)
  have ht : 0 < t := lt_min (lt_min hL hR) (lt_min hr hs)
  have sub {v : ℝ} (hv : t ≤ v) : square t ⊆ square v :=
    fun _ h => ⟨h.1.trans_le hv,h.2.trans_le hv⟩
  refine ⟨F,G,ρ,t,ht,(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),
    fun x => fo _ (fun h => hi x (image_mono hku h)),hf,hg,hρ,gρ,?_,?_⟩
  · intro z p w hp he
    rw [fl]
    exact ar (z,p) (sub ((min_le_right _ _).trans (min_le_left _ _)) hp) w he
  · intro z p w hp he
    rw [gt]
    exact as' (z,p) (sub ((min_le_right _ _).trans (min_le_right _ _)) hp) w he

section Transition
variable {X B : Type} {V : Type u} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace V] [Nonempty X] [Nonempty B]
  {j : X → V} {i : B → V}

/-- Read the second chart in the coordinates of the first. -/
def transition (hj : IsOpenEmbedding j) (hi : IsOpenEmbedding i) :
    OpenPartialHomeomorph B X :=
  (hi.toOpenPartialHomeomorph i).trans (hj.toOpenPartialHomeomorph j).symm

theorem transition_mem (hj : IsOpenEmbedding j) (hi : IsOpenEmbedding i) (x : B) :
    x ∈ (transition hj hi).source ↔ i x ∈ range j := by
  simp [transition,
    IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_target]

theorem transition_eq (hj : IsOpenEmbedding j) (hi : IsOpenEmbedding i)
    {x : B} (hx : x ∈ (transition hj hi).source) :
    j (transition hj hi x) = i x :=
  hj.toOpenPartialHomeomorph_right_inv j ((transition_mem hj hi x).mp hx)

def PlotMap {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (P : Plots X) (Q : Plots B) (e : OpenPartialHomeomorph X B) : Prop :=
  ∀ {m} {s : Set (ModelData.Euclidean m)} {f : s → X} {x : s},
    f x ∈ e.source → ContinuousAt f x → P s f x → Q s (e ∘ f) x

theorem transition_plots {P : Plots X} {Q : Plots B} {T : Plots V}
    (hj : openProduct P T j) (hi : openProduct Q T i)
    (hg : ∀ {m} {s : Set (ModelData.Euclidean m)} {f g : s → V} {x : s},
      T s f x → f =ᶠ[𝓝 x] g → T s g x) :
    PlotMap Q P (transition hj.1 hi.1) := by
  intro m s f x hx hc hp
  apply (hj.2 _ m s _ x rfl).mpr
  apply hg ((hi.2 _ m s f x rfl).mp hp)
  filter_upwards [hc.preimage_mem_nhds ((transition hj.1 hi.1).open_source.mem_nhds hx)]
    with y hy using (transition_eq hj.1 hi.1 hy).symm

end Transition

variable (L : Attachment W Y a) (R : Attachment W Z a)

theorem leftCenter {p : Left L} (hp : p.2.val = (0,0)) :
    L.rounding.left p = a (rim p.1) := by
  let t : Right L := (p.1,⟨p.2.val,p.2.property.1,by rw [hp]; exact ⟨le_rfl,le_rfl⟩⟩)
  have he := (same_iff L p t).mp ⟨rfl,rfl⟩
  exact L.oldEmb.injective (he.trans ((congrArg L.block (L.rounding.center t hp)).trans
    ((L.meet _ _).mpr ⟨rim p.1,rfl,rfl⟩).symm))

variable [Nonempty (Left L)] [Nonempty (Left R)] [Nonempty (Right L)] [Nonempty (Right R)]

abbrev leftChange := transition L.rounding.leftProduct.1 R.rounding.leftProduct.1
abbrev rightChange := transition L.rounding.rightProduct.1 R.rounding.rightProduct.1

theorem overlap {p : Left R} {t : Right R} (hp : p ∈ (leftChange L R).source)
    (ht : t ∈ (rightChange L R).source) :
    Same R p t ↔ Same L (leftChange L R p) (rightChange L R t) := by
  rw [same_iff,same_iff,L.meet,R.meet]
  have h := transition_eq L.rounding.leftProduct.1 R.rounding.leftProduct.1 hp
  have h' := transition_eq L.rounding.rightProduct.1 R.rounding.rightProduct.1 ht
  unfold leftChange rightChange
  rw [h,h']

omit [Nonempty (Right L)] [Nonempty (Right R)] in
theorem leftNormal {p : Left R} (hp : p ∈ (leftChange L R).source) :
    (leftChange L R p).2.val.1 = 0 ↔ p.2.val.1 = 0 := by
  rw [← L.rounding.leftFace,← R.rounding.leftFace]
  exact iff_of_eq (congrArg (· ∈ boundary W.smooth)
    (transition_eq L.rounding.leftProduct.1 R.rounding.leftProduct.1 hp))

omit [Nonempty (Left L)] [Nonempty (Left R)] in
theorem rightNormals {t : Right R} (ht : t ∈ (rightChange L R).source) :
    ((rightChange L R t).2.val.1 = 0 ↔ t.2.val.1 = 0) ∧
    ((rightChange L R t).2.val.2 = 0 ↔ t.2.val.2 = 0) := by
  rw [← L.rounding.rightWall,← R.rounding.rightWall,
    ← L.rounding.rightFree,← R.rounding.rightFree]
  unfold rightChange
  rw [transition_eq L.rounding.rightProduct.1 R.rounding.rightProduct.1 ht]
  exact ⟨Iff.rfl,Iff.rfl⟩


abbrev Half (k q : ℕ) (r : ℝ) := Rim k q × leftHalf r
abbrev Quarter (k q : ℕ) (r : ℝ) := Rim k q × quadrant r

def linked {r : ℝ} (p : Half k q r) (t : Quarter k q r) :=
  p.1 = t.1 ∧ p.2.val = t.2.val

def FixesCenter {U V : Set Plane}
    (e : OpenPartialHomeomorph (Rim k q × U) (Rim k q × V)) :=
  ∀ p, p.2.val = (0,0) → p ∈ e.source ∧ (e p).1 = p.1 ∧ (e p).2.val = (0,0)

def Realizes {U V : Set Plane}
    (e : OpenPartialHomeomorph (Rim k q × U) (Rim k q × V))
    (l : Rim k q × V ≃ₜ Rim k q × V) :=
  ∀ p : Rim k q × V, p.2.val = (0,0) → ∀ᶠ y in 𝓝 p, ∀ t : U,
    y.2.val = t.val → (y.1,t) ∈ e.source ∧ l y = e (y.1,t)

/-- The extension problem in fixed model spaces. -/
def ModelExtension : Prop :=
  ∀ (k q : ℕ) [NeZero k] [NeZero q] (r s : ℝ), 0 < r → 0 < s →
  ∀ (f : OpenPartialHomeomorph (Half k q s) (Half k q r))
    (g : OpenPartialHomeomorph (Quarter k q s) (Quarter k q r)),
    FixesCenter f → FixesCenter g →
    PlotMap (seamPlots k q _) (seamPlots k q _) f →
    PlotMap (seamPlots k q _) (seamPlots k q _) f.symm →
    PlotMap (seamPlots k q _) (seamPlots k q _) g →
    PlotMap (seamPlots k q _) (seamPlots k q _) g.symm →
    (∀ p ∈ f.source, (f p).2.val.1 = 0 ↔ p.2.val.1 = 0) →
    (∀ t ∈ g.source, ((g t).2.val.1 = 0 ↔ t.2.val.1 = 0) ∧
      ((g t).2.val.2 = 0 ↔ t.2.val.2 = 0)) →
    (∀ p ∈ f.source, ∀ t ∈ g.source, linked p t ↔ linked (f p) (g t)) →
    ∀ U : Set (Half k q r), IsOpen U → (∀ p, p.2.val = (0,0) → p ∈ U) →
    ∃ (l : Half k q r ≃ₜ Half k q r) (b : Quarter k q r ≃ₜ Quarter k q r)
      (K : Set (Half k q r)) (J : Set (Quarter k q r)),
      IsCompact K ∧ K ⊆ U ∧ EqOn l id Kᶜ ∧ IsCompact J ∧ EqOn b id Jᶜ ∧
      Preserves (seamPlots k q _) (seamPlots k q _) l ∧
      Preserves (seamPlots k q _) (seamPlots k q _) b ∧
      (∀ p t, linked p t ↔ linked (l p) (b t)) ∧ Realizes f l ∧ Realizes g b

omit [Nonempty (Right L)] [Nonempty (Right R)] in
theorem leftFixes : FixesCenter (leftChange L R) := by
  intro p hp
  have h := L.rounding.pos.trans L.rounding.small
  let y : Left L := (p.1,⟨(0,0),by simpa [square] using h,le_rfl⟩)
  have he : L.rounding.left y = R.rounding.left p :=
    (leftCenter L (p := y) rfl).trans (leftCenter R hp).symm
  have hm := (transition_mem L.rounding.leftProduct.1 R.rounding.leftProduct.1 p).mpr ⟨y,he⟩
  have hy : leftChange L R p = y := L.rounding.leftProduct.1.injective
    ((transition_eq L.rounding.leftProduct.1 R.rounding.leftProduct.1 hm).trans he.symm)
  rw [hy]
  exact ⟨hm,rfl,rfl⟩

omit [Nonempty (Left L)] [Nonempty (Left R)] in
theorem rightFixes : FixesCenter (rightChange L R) := by
  intro p hp
  have h := L.rounding.pos.trans L.rounding.small
  let y : Right L := (p.1,⟨(0,0),by simpa [square] using h,le_rfl,le_rfl⟩)
  have he : L.rounding.right y = R.rounding.right p :=
    (L.rounding.center y rfl).trans (R.rounding.center p hp).symm
  have hm := (transition_mem L.rounding.rightProduct.1 R.rounding.rightProduct.1 p).mpr ⟨y,he⟩
  have hy : rightChange L R p = y := L.rounding.rightProduct.1.injective
    ((transition_eq L.rounding.rightProduct.1 R.rounding.rightProduct.1 hm).trans he.symm)
  rw [hy]
  exact ⟨hm,rfl,rfl⟩

theorem pairOfModel [NeZero k] [NeZero q] (h : ModelExtension) : SupportedPair L R := by
  intro U hu hc
  obtain ⟨l,b,K,J,hk,hku,hl,hj,hb,pl,pb,hc',gl,gb⟩ := h k q _ _
    (L.rounding.pos.trans L.rounding.small) (R.rounding.pos.trans R.rounding.small)
    (leftChange L R) (rightChange L R) (leftFixes L R) (rightFixes L R)
    (transition_plots L.rounding.leftProduct R.rounding.leftProduct CollarComparison.charts_congr)
    (transition_plots R.rounding.leftProduct L.rounding.leftProduct CollarComparison.charts_congr)
    (transition_plots L.rounding.rightProduct R.rounding.rightProduct handleCongr)
    (transition_plots R.rounding.rightProduct L.rounding.rightProduct handleCongr)
    (fun _ hp => leftNormal L R hp) (fun _ ht => rightNormals L R ht)
    (fun _ hp _ ht => overlap L R hp ht) U hu hc
  refine ⟨l,b,K,J,hk,hku,hl,hj,hb,pl,pb,hc',?_,?_⟩
  · intro p hp
    filter_upwards [gl p hp] with y hy
    intro t ht
    obtain ⟨hm,he⟩ := hy t ht
    exact (congrArg L.rounding.left he).trans
      (transition_eq L.rounding.leftProduct.1 R.rounding.leftProduct.1 hm)
  · intro p hp
    filter_upwards [gb p hp] with y hy
    intro t ht
    obtain ⟨hm,he⟩ := hy t ht
    exact (congrArg L.rounding.right he).trans
      (transition_eq L.rounding.rightProduct.1 R.rounding.rightProduct.1 hm)

theorem rimPoint [NeZero k] : Nonempty (HandleData.Sphere k) :=
  ⟨⟨EuclideanSpace.single (0 : Fin k) (1 : ℝ),by simp⟩⟩

theorem modelNonempty [NeZero k] [NeZero q] {r : ℝ} (hr : 0 < r) :
    Nonempty (Half k q r) ∧ Nonempty (Quarter k q r) := by
  obtain ⟨x⟩ := rimPoint (k := k)
  obtain ⟨y⟩ := rimPoint (k := q)
  have hz : ((0,0) : Plane) ∈ square r := by simpa [square] using hr
  exact ⟨⟨((x,y),⟨(0,0),hz,le_rfl⟩)⟩,⟨((x,y),⟨(0,0),hz,le_rfl,le_rfl⟩)⟩⟩

theorem alignOfModel (h : ModelExtension) : alignRimType.{u} := by
  apply assemble
  intro d k q _ _ A M P₁ P₂ D E₁ E₂ N T₁ T₂
  obtain ⟨hl₁,hr₁⟩ := modelNonempty (k := k+1) (q := q)
    (T₁.glue.rounding.pos.trans T₁.glue.rounding.small)
  obtain ⟨hl₂,hr₂⟩ := modelNonempty (k := k+1) (q := q)
    (T₂.glue.rounding.pos.trans T₂.glue.rounding.small)
  exact pairOfModel T₁.glue T₂.glue h


section Propagation

variable {r s : ℝ} {U : Set (Half k q r)}
abbrev PathPair (k q : ℕ) (s r : ℝ) :=
  (Half k q s → Half k q r) × (Quarter k q s → Quarter k q r)

/-- Germ comparison for a pair of deformations of the center. -/
def Move (U : Set (Half k q r)) (F G : PathPair k q s r) : Prop :=
  ∃ (l : Half k q r ≃ₜ Half k q r) (b : Quarter k q r ≃ₜ Quarter k q r)
    (K : Set (Half k q r)) (J : Set (Quarter k q r)),
    IsCompact K ∧ K ⊆ U ∧ EqOn l id Kᶜ ∧ IsCompact J ∧ EqOn b id Jᶜ ∧
    Preserves (seamPlots k q _) (seamPlots k q _) l ∧
    Preserves (seamPlots k q _) (seamPlots k q _) b ∧
    (∀ p t, linked p t ↔ linked (l p) (b t)) ∧
    (∀ p, p.2.val = (0,0) → l ∘ F.1 =ᶠ[𝓝 p] G.1) ∧
    (∀ p, p.2.val = (0,0) → b ∘ F.2 =ᶠ[𝓝 p] G.2)

variable {F G H : PathPair k q s r}

theorem Move.refl : Move U F F :=
  ⟨.refl _,.refl _,∅,∅,isCompact_empty,empty_subset _,fun _ _ => rfl,
   isCompact_empty,fun _ _ => rfl,fun _ _ _ _ _ _ => Iff.rfl,fun _ _ _ _ _ _ => Iff.rfl,
   fun _ _ => Iff.rfl,fun _ _ => EventuallyEq.rfl,fun _ _ => EventuallyEq.rfl⟩

theorem Move.symm (h : Move U F G) : Move U G F := by
  obtain ⟨l,b,K,J,hk,hu,hl,hj,hb,pl,pb,hc,ef,eg⟩ := h
  refine ⟨l.symm,b.symm,K,J,hk,hu,?_,hj,?_,pl.inv,pb.inv,?_,?_,?_⟩
  · exact fun x hx => l.symm_apply_eq.mpr (hl hx).symm
  · exact fun x hx => b.symm_apply_eq.mpr (hb hx).symm
  · intro p t
    simpa only [Homeomorph.apply_symm_apply] using (hc (l.symm p) (b.symm t)).symm
  · intro p hp
    filter_upwards [ef p hp] with x hx using l.symm_apply_eq.mpr hx.symm
  · intro p hp
    filter_upwards [eg p hp] with x hx using b.symm_apply_eq.mpr hx.symm

theorem Move.trans (h : Move U F G) (h' : Move U G H) : Move U F H := by
  obtain ⟨l,b,K,J,hk,hu,hl,hj,hb,pl,pb,hc,ef,eg⟩ := h
  obtain ⟨m,c,K',J',hk',hu',hm,hj',hd,pm,pc,hc',ef',eg'⟩ := h'
  refine ⟨l.trans m,b.trans c,K ∪ K',J ∪ J',hk.union hk',union_subset hu hu',?_,
    hj.union hj',?_,pm.comp pl,pc.comp pb,fun p t => (hc p t).trans (hc' _ _),?_,?_⟩
  · intro x hx
    exact (congrArg m (hl (show x ∈ Kᶜ from fun e => hx (.inl e)))).trans
      (hm (show x ∈ K'ᶜ from fun e => hx (.inr e)))
  · intro x hx
    exact (congrArg c (hb (show x ∈ Jᶜ from fun e => hx (.inl e)))).trans
      (hd (show x ∈ J'ᶜ from fun e => hx (.inr e)))
  · exact fun p hp => ((ef p hp).fun_comp m).trans (ef' p hp)
  · exact fun p hp => ((eg p hp).fun_comp c).trans (eg' p hp)

theorem propagate (V : unitInterval → PathPair k q s r)
    (step : ∀ a, ∀ᶠ t in 𝓝 a, Move U (V a) (V t)) : Move U (V 0) (V 1) := by
  let D : Set unitInterval := {t | Move U (V 0) (V t)}
  have hc : IsClopen D := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun a ha =>
        (step a).mono fun t ht h => ha (Move.trans h ht.symm)
    · exact isOpen_iff_mem_nhds.mpr fun a ha =>
        (step a).mono fun t ht => Move.trans ha ht
  have h0 : (0 : unitInterval) ∈ D := Move.refl
  exact (show (1 : unitInterval) ∈ D by rw [hc.eq_univ ⟨_,h0⟩]; trivial)

end Propagation

section Endpoints
variable {S T : Set Plane}

/-- The initial parametrization is identity in ambient coordinates on the
intersection of two unequal patches, with arbitrary values elsewhere. -/
def start (ht : ((0,0) : Plane) ∈ T) (x : Rim k q × S) : Rim k q × T := by
  classical
  exact (x.1,if h : x.2.val ∈ T then ⟨x.2.val,h⟩ else ⟨(0,0),ht⟩)

theorem realizesOfGerm (hs : ((0,0) : Plane) ∈ S) (ht : ((0,0) : Plane) ∈ T)
    {e : OpenPartialHomeomorph (Rim k q × S) (Rim k q × T)}
    (he : FixesCenter e) {l : Rim k q × T ≃ₜ Rim k q × T}
    (hg : ∀ p : Rim k q × S, p.2.val = (0,0) → l ∘ start ht =ᶠ[𝓝 p] e) :
    Realizes e l := by
  have h : ∀ p : Rim k q × S, p.2.val = (0,0) →
      ∀ᶠ x in 𝓝 p, x ∈ e.source ∧ l (start ht x) = e x :=
    fun p hp => (e.open_source.eventually_mem (he p hp).1).and (hg p hp)
  obtain ⟨r,hr,hu⟩ := uniformSquare hs h
  intro p hp
  have ho : IsOpen (square r) := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  have hm : p.2.val ∈ square r := by rw [hp]; simpa [square] using hr
  have hc : Continuous (fun x : Rim k q × T => x.2.val) := by fun_prop
  filter_upwards [(ho.preimage hc).mem_nhds hm] with y hy
  intro t ht'
  have hy' : t.val ∈ square r := ht' ▸ (show y.2.val ∈ square r from hy)
  have eq : start ht (y.1,t) = y := by
    have ht'' : t.val ∈ T := ht' ▸ y.2.property
    simp only [start, dite_eq_left ht'']
    exact Prod.ext rfl (Subtype.ext ht'.symm)
  exact ⟨(hu (y.1,t) hy').1,(congrArg l eq.symm).trans (hu (y.1,t) hy').2⟩

end Endpoints

section Interpolation
variable {S : Set Plane} {s r : ℝ}

/-- Normalized straight line on each sphere, used only near the diagonal. -/
def spherePath (t : unitInterval) (x y : HandleData.Sphere k) : HandleData.Sphere k := by
  classical
  let w := (1 - t.val) • x.val + t.val • y.val
  exact if h : w = 0 then x else ⟨‖w‖⁻¹ • w,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem spherePath_of_eq (t : unitInterval) (x y : HandleData.Sphere k)
    {z : HandleData.Sphere k} (he : (1-t.val) • x.val + t.val • y.val = z.val) :
    spherePath t x y = z := by
  have hn : z.val ≠ 0 := norm_ne_zero_iff.mp (by rw [z.property]; exact one_ne_zero)
  apply Subtype.ext
  simp [spherePath,he,hn,z.property]

def blend (t : unitInterval) (x y : Rim k q × S) : Rim k q × S := by
  classical
  let w := (1 - t.val) • x.2.val + t.val • y.2.val
  exact ((spherePath t x.1.1 y.1.1,spherePath t x.1.2 y.1.2),
    if h : w ∈ S then ⟨w,h⟩ else x.2)

theorem blend_zero (x y : Rim k q × S) : blend 0 x y = x := by
  have hz {m} (a b : HandleData.Sphere m) : spherePath 0 a b = a :=
    spherePath_of_eq _ _ _ (by simp)
  simp [blend,hz,x.2.property]

theorem blend_one (x y : Rim k q × S) : blend 1 x y = y := by
  have ho {m} (a b : HandleData.Sphere m) : spherePath 1 a b = b :=
    spherePath_of_eq _ _ _ (by simp)
  simp [blend,ho,y.2.property]

def deformation (hr : 0 < r) (f : Half k q s → Half k q r)
    (g : Quarter k q s → Quarter k q r) (t : unitInterval) : PathPair k q s r :=
  (fun x => blend t (start ⟨by simpa [square] using hr,le_rfl⟩ x) (f x),
   fun x => blend t (start ⟨by simpa [square] using hr,le_rfl,le_rfl⟩ x) (g x))

def LocalSteps : Prop :=
  ∀ (k q : ℕ) [NeZero k] [NeZero q] (r s : ℝ) (hr : 0 < r), 0 < s →
  ∀ (f : OpenPartialHomeomorph (Half k q s) (Half k q r))
    (g : OpenPartialHomeomorph (Quarter k q s) (Quarter k q r)),
    FixesCenter f → FixesCenter g →
    PlotMap (seamPlots k q _) (seamPlots k q _) f →
    PlotMap (seamPlots k q _) (seamPlots k q _) f.symm →
    PlotMap (seamPlots k q _) (seamPlots k q _) g →
    PlotMap (seamPlots k q _) (seamPlots k q _) g.symm →
    (∀ p ∈ f.source, (f p).2.val.1 = 0 ↔ p.2.val.1 = 0) →
    (∀ t ∈ g.source, ((g t).2.val.1 = 0 ↔ t.2.val.1 = 0) ∧
      ((g t).2.val.2 = 0 ↔ t.2.val.2 = 0)) →
    (∀ p ∈ f.source, ∀ t ∈ g.source, linked p t ↔ linked (f p) (g t)) →
    ∀ U : Set (Half k q r), IsOpen U → (∀ p, p.2.val = (0,0) → p ∈ U) →
    ∀ a, ∀ᶠ t in 𝓝 a, Move U (deformation hr f g a) (deformation hr f g t)

theorem modelOfSteps (step : LocalSteps) : ModelExtension := by
  intro k q _ _ r s hr hs f g hf hg pf pf' pg pg' fn gn link U hu hc
  have h := propagate _ (step k q r s hr hs f g hf hg pf pf' pg pg' fn gn link U hu hc)
  obtain ⟨l,b,K,J,hk,hku,hl,hj,hb,pl,pb,hc',gl,gb⟩ := h
  have hz : ((0,0) : Plane) ∈ square s := by simpa [square] using hs
  have hy : ((0,0) : Plane) ∈ square r := by simpa [square] using hr
  refine ⟨l,b,K,J,hk,hku,hl,hj,hb,pl,pb,hc',
    realizesOfGerm (S := leftHalf s) (T := leftHalf r) ⟨hz,le_rfl⟩ ⟨hy,le_rfl⟩ hf ?_,
    realizesOfGerm (S := quadrant s) (T := quadrant r) ⟨hz,le_rfl,le_rfl⟩ ⟨hy,le_rfl,le_rfl⟩ hg ?_⟩
  · intro p hp
    simpa only [deformation,blend_zero,blend_one] using gl p hp
  · intro p hp
    simpa only [deformation,blend_zero,blend_one] using gb p hp

end Interpolation

section Change
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {P : Plots X} {Q : Plots Y} {f g : X → Y}

/-- Local invertibility and the equivalence of the two plot tests for
continuous germs. This formulation also works for a map defined arbitrarily
outside a patch. -/
structure Regular (P : Plots X) (Q : Plots Y) (f : X → Y) (x : X) : Prop where
  nhds : map f (𝓝 x) = 𝓝 (f x)
  inj : ∃ V ∈ 𝓝 x, InjOn f V
  plots : ∀ {n} {s : Set (ModelData.Euclidean n)} {p : s → X} {z : s},
    p z = x → ContinuousAt p z → (P s p z ↔ Q s (f ∘ p) z)

structure LocalPlots (Q : Plots Y) : Prop where
  cont : ∀ {n} {s : Set (ModelData.Euclidean n)} {p : s → Y} {z : s},
    Q s p z → ContinuousAt p z
  congr : ∀ {n} {s : Set (ModelData.Euclidean n)} {p q : s → Y} {z : s},
    p =ᶠ[𝓝 z] q → (Q s p z ↔ Q s q z)

theorem Regular.cont {x : X} (h : Regular P Q f x) : ContinuousAt f x := h.nhds.le

theorem Regular.transport (hq : LocalPlots Q) {x : X} (hf : Regular P Q f x)
    (hg : Regular P Q g x) (E : Y ≃ₜ Y) (he : E ∘ f =ᶠ[𝓝 x] g) :
    map E (𝓝 (f x)) = 𝓝 (E (f x)) ∧ matchesAt Q Q E (f x) := by
  classical
  have hm : map E (𝓝 (f x)) = 𝓝 (E (f x)) := by
    rw [← hf.nhds,map_map,Filter.map_congr he,hg.nhds,← he.eq_of_nhds]; rfl
  refine ⟨hm,?_⟩
  intro n s p z hz
  let : Nonempty X := ⟨x⟩
  obtain ⟨V,hv,hi⟩ := hf.inj
  let j := Function.invFunOn f V
  have hj : j ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [hv] with y hy using hi.leftInvOn_invFunOn hy
  have tj : Tendsto j (𝓝 (f x)) (𝓝 x) := by
    rw [← hf.nhds,tendsto_map'_iff]
    exact tendsto_id.congr' hj.symm
  have ej : f ∘ j =ᶠ[𝓝 (f x)] id := by
    rw [← hf.nhds]
    exact eventually_map.mpr (hj.mono fun y hy => congrArg f hy)
  have aux (cp : ContinuousAt p z) : Q s p z ↔ Q s (E ∘ p) z := by
    have tp : Tendsto p (𝓝 z) (𝓝 (f x)) := hz ▸ cp
    have ht : Tendsto (j ∘ p) (𝓝 z) (𝓝 x) := tj.comp tp
    have eq : (j ∘ p) z = x := by
      change j (p z) = x
      rw [hz]; exact hj.eq_of_nhds
    have cj : ContinuousAt (j ∘ p) z := by rwa [ContinuousAt,eq]
    have ep : f ∘ (j ∘ p) =ᶠ[𝓝 z] p := tp.eventually ej
    have eg : g ∘ (j ∘ p) =ᶠ[𝓝 z] E ∘ p :=
      (show g ∘ (j ∘ p) =ᶠ[𝓝 z] E ∘ (f ∘ (j ∘ p)) from ht.eventually he.symm).trans
        (ep.fun_comp E)
    exact (hq.congr ep).symm.trans ((hf.plots eq cj).symm.trans
      ((hg.plots eq cj).trans (hq.congr eg)))
  exact ⟨fun h => (aux (hq.cont h)).mp h,
    fun h => (aux (E.isEmbedding.continuousAt_iff.mpr (hq.cont h))).mpr h⟩
end Change

section Swap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {P : Plots X} {Q : Plots Y} {f g : X → Y} {B K : Set X}

omit [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] in
theorem replaceImage (hf : InjOn f B) (hg : InjOn g B) (eq : f '' B = g '' B) :
    ∃ e : Equiv.Perm Y, (∀ x ∈ B, e (f x) = g x) ∧ EqOn e id (f '' B)ᶜ := by
  classical
  let e (y : Y) := if h : y ∈ f '' B then g h.choose else y
  have form (x) (hx : x ∈ B) : e (f x) = g x := by
    have h : f x ∈ f '' B := ⟨x,hx,rfl⟩
    simp only [e,dite_eq_left h,hf h.choose_spec.1 hx h.choose_spec.2]
  have off : EqOn e id (f '' B)ᶜ := fun y hy => dite_eq_right hy
  have mem (y) : e y ∈ f '' B ↔ y ∈ f '' B := by
    by_cases h : y ∈ f '' B
    · obtain ⟨x,hx,rfl⟩ := h
      exact iff_of_true (by rw [form x hx,eq]; exact ⟨x,hx,rfl⟩) ⟨x,hx,rfl⟩
    rw [off h]; rfl
  have bi : Function.Bijective e := by
    constructor
    · intro y z he
      by_cases hy : y ∈ f '' B
      · have hz := (mem z).mp (he ▸ (mem y).mpr hy)
        obtain ⟨x,hx,rfl⟩ := hy
        obtain ⟨w,hw,rfl⟩ := hz
        rw [form x hx,form w hw] at he
        exact congrArg f (hg hx hw he)
      have hz : z ∉ f '' B := fun h => hy ((mem y).mp (he.symm ▸ (mem z).mpr h))
      exact (off hy).symm.trans (he.trans (off hz))
    · intro y
      by_cases hy : y ∈ f '' B
      · rw [eq] at hy
        obtain ⟨x,hx,rfl⟩ := hy
        exact ⟨f x,form x hx⟩
      exact ⟨y,off hy⟩
  exact ⟨Equiv.ofBijective e bi,form,off⟩

theorem swapPatch (hq : LocalPlots Q) (hb : IsOpen B) (hk : IsCompact K)
    (sub : K ⊆ B) (hf : InjOn f B) (hg : InjOn g B) (eq : f '' B = g '' B)
    (outside : ∀ x ∈ B, x ∉ K → g x = f x)
    (rf : ∀ x ∈ B, Regular P Q f x) (rg : ∀ x ∈ B, Regular P Q g x) :
    ∃ e : Y ≃ₜ Y, Preserves Q Q e ∧ (∀ x ∈ B, e (f x) = g x) ∧ EqOn e id (f '' K)ᶜ := by
  obtain ⟨e,form,off⟩ := replaceImage hf hg eq
  have off' : EqOn e id (f '' K)ᶜ := by
    intro y hy
    by_cases h : y ∈ f '' B
    · obtain ⟨x,hx,rfl⟩ := h
      exact (form x hx).trans (outside x hx (fun h => hy ⟨_,h,rfl⟩))
    exact off h
  have cl := (hk.image_of_continuousOn fun x hx =>
    (rf x (sub hx)).cont.continuousWithinAt).isClosed
  have near (y) (hy : y ∉ f '' K) : ⇑e =ᶠ[𝓝 y] id :=
    (cl.isOpen_compl.eventually_mem hy).mono fun _ h => off' h
  have germ (x) (hx : x ∈ B) : e ∘ f =ᶠ[𝓝 x] g :=
    (hb.eventually_mem hx).mono form
  have hm (y) : map e (𝓝 y) = 𝓝 (e y) := by
    by_cases h : y ∈ f '' K
    · obtain ⟨x,hx,rfl⟩ := h
      rw [← (rf x (sub hx)).nhds,map_map,Filter.map_congr (germ x (sub hx)),
        (rg x (sub hx)).nhds,form x (sub hx)]
    rw [Filter.map_congr (near _ h),map_id,off' h]; rfl
  have cs : Continuous e.symm := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [ContinuousAt,e.symm_apply_apply,← hm,Tendsto,map_map]
    simp
  let E : Y ≃ₜ Y := ⟨e,continuous_iff_continuousAt.mpr fun y => (hm y).le,cs⟩
  refine ⟨E,?_,form,off'⟩
  intro y
  by_cases h : y ∈ f '' K
  · obtain ⟨x,hx,rfl⟩ := h
    exact ((rf x (sub hx)).transport hq (rg x (sub hx)) E (germ x (sub hx))).2
  intro n s p z hz
  have aux (cp : ContinuousAt p z) : Q s p z ↔ Q s (E ∘ p) z :=
    (hq.congr (show E ∘ p =ᶠ[𝓝 z] p from cp.eventually (near _ (hz.symm ▸ h)))).symm
  exact ⟨fun q => (aux (hq.cont q)).mp q,
    fun q => (aux (E.isEmbedding.continuousAt_iff.mpr (hq.cont q))).mpr q⟩

end Swap

section Track
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {P : Plots X} {Q : Plots Y}
  {A : unitInterval → X → Y} {a : unitInterval} {K : Set X}

def track (A : unitInterval → X → Y) (z : unitInterval × X) : unitInterval × Y :=
  (z.1,A z.1 z.2)

structure TrackAt (P : Plots X) (Q : Plots Y) (A : unitInterval → X → Y)
    (a : unitInterval) (x : X) : Prop where
  nhds : map (track A) (𝓝 (a,x)) = 𝓝 (a,A a x)
  inj : ∃ V ∈ 𝓝 (a,x), InjOn (track A) V
  reg : ∀ᶠ z : unitInterval × X in 𝓝 (a,x), Regular P Q (A z.1) z.2

theorem jointPatch [T2Space Y] (hk : IsCompact K)
    (hi : InjOn (A a) K) (ht : ∀ x ∈ K, TrackAt P Q A a x) :
    ∃ B : Set X, IsOpen B ∧ K ⊆ B ∧
    ∀ᶠ t in 𝓝 a, InjOn (A t) B ∧ (∀ x ∈ B, Regular P Q (A t) x) ∧
      A t '' K ⊆ A a '' B ∧ A a '' K ⊆ A t '' B := by
  have inj : InjOn (track A) ({a} ×ˢ K) := by
    rintro ⟨b,x⟩ ⟨hb,hx⟩ ⟨c,y⟩ ⟨hc,hy⟩ he
    change b = a at hb
    change c = a at hc
    subst b c
    exact Prod.ext rfl (hi hx hy (congrArg Prod.snd he))
  have hc := (isCompact_singleton (x := a)).prod hk
  obtain ⟨V,vo,sub,iv⟩ := inj.exists_isOpen_superset hc
    (by
      rintro ⟨t,x⟩ ⟨h,hx⟩
      change t = a at h
      subst t
      exact (ht x hx).nhds.le)
    (by
      rintro ⟨t,x⟩ ⟨h,hx⟩
      change t = a at h
      subst t
      exact (ht x hx).inj)
  let R : Set (unitInterval × X) := {z | Regular P Q (A z.1) z.2}
  have sr : {a} ×ˢ K ⊆ interior R := by
    rintro ⟨t,x⟩ ⟨h,hx⟩
    change t = a at h
    subst t
    exact mem_interior_iff_mem_nhds.mpr (ht x hx).reg
  obtain ⟨U,B,uo,bo,hu,hb,hsub⟩ := generalized_tube_lemma isCompact_singleton hk
    (vo.inter isOpen_interior) (subset_inter sub sr)
  have hstep : ∀ᶠ t in 𝓝 a, ∀ x ∈ K, A t x ∈ A a '' B ∧ A a x ∈ A t '' B := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    have h := ht x hx
    have hm : A a '' B ∈ 𝓝 (A a x) := by
      have hr : Regular P Q (A a) x := h.reg.self_of_nhds
      rw [← hr.nhds]
      exact image_mem_map (bo.mem_nhds (hb hx))
    have hn : track A '' (univ ×ˢ B) ∈ 𝓝 (a,A a x) := by
      rw [← h.nhds]
      exact image_mem_map ((isOpen_univ.prod bo).mem_nhds ⟨trivial,hb hx⟩)
    have ct : ContinuousAt (track A) (a,x) := h.nhds.le
    have cx : ContinuousAt (A a) x :=
      (show Regular P Q (A a) x from h.reg.self_of_nhds).cont
    have cy : ContinuousAt (fun z : unitInterval × X => (z.1,A a z.2)) (a,x) :=
      continuousAt_fst.prodMk (cx.comp continuousAt_snd)
    filter_upwards [ct.snd.preimage_mem_nhds hm,cy.preimage_mem_nhds hn] with z hz hy
    obtain ⟨⟨t,y⟩,⟨_,hy⟩,he⟩ := hy
    change (t,A t y) = (z.1,A a z.2) at he
    obtain ⟨rfl,he⟩ := Prod.mk.inj he
    exact ⟨hz,y,hy,he⟩
  refine ⟨B,bo,hb,?_⟩
  filter_upwards [uo.mem_nhds (hu (mem_singleton a)),hstep] with t ht' he
  have hB (x) (hx : x ∈ B) := hsub (show (t,x) ∈ U ×ˢ B from ⟨ht',hx⟩)
  refine ⟨fun x hx y hy e => congrArg Prod.snd
    (iv (hB x hx).1 (hB y hy).1 (Prod.ext rfl e)),
    fun x hx => show (t,x) ∈ R from interior_subset (hB x hx).2,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩; exact (he x hx).1
  · rintro _ ⟨x,hx,rfl⟩; exact (he x hx).2

theorem swapNearby [T2Space Y] (hq : LocalPlots Q) (hk : IsCompact K)
    (hi : InjOn (A a) K) (ht : ∀ x ∈ K, TrackAt P Q A a x)
    (outside : ∀ t x, x ∉ K → A t x = A a x) :
    ∀ᶠ t in 𝓝 a, ∃ e : Y ≃ₜ Y, Preserves Q Q e ∧
      (∀ x ∈ K, e (A a x) = A t x) ∧ EqOn e id (A a '' K)ᶜ := by
  obtain ⟨B,bo,hb,h⟩ := jointPatch hk hi ht
  obtain ⟨i,r,_⟩ := h.self_of_nhds
  filter_upwards [h] with t ht'
  obtain ⟨j,s,sub,sub'⟩ := ht'
  have eq : A a '' B = A t '' B := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      by_cases hy : x ∈ K
      · exact sub' ⟨x,hy,rfl⟩
      exact ⟨x,hx,outside t x hy⟩
    · rintro _ ⟨x,hx,rfl⟩
      by_cases hy : x ∈ K
      · exact sub ⟨x,hy,rfl⟩
      exact ⟨x,hx,(outside t x hy).symm⟩
  obtain ⟨e,pe,fe,oe⟩ := swapPatch hq bo hk hb i j eq (fun x _ => outside t x) r s
  exact ⟨e,pe,fun x hx => fe x (hb hx),oe⟩
end Track

open scoped ContDiff

section Box
variable {S : Set Plane} {s r : ℝ}

def box (k q : ℕ) (S : Set Plane) (d : ℝ) : Set (Rim k q × S) :=
  {x | |x.2.val.1| ≤ d ∧ |x.2.val.2| ≤ d}

theorem boxCompact {C : Set Plane} (hc : IsClosed C) {d : ℝ} (hd : d < s) :
    IsCompact (box k q (square s ∩ C) d) := by
  let B := {x : ↥(square s ∩ C) | |x.val.1| ≤ d ∧ |x.val.2| ≤ d}
  have hb : IsCompact B := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he : Subtype.val '' B = (Icc (-d) d ×ˢ Icc (-d) d) ∩ C := by
      ext p
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨⟨abs_le.mp ht.1,abs_le.mp ht.2⟩,t.property.2⟩
      · rintro ⟨⟨hu,hv⟩,hh⟩
        have h₁ := abs_le.mpr hu
        have h₂ := abs_le.mpr hv
        exact ⟨⟨p,⟨h₁.trans_lt hd,h₂.trans_lt hd⟩,hh⟩,⟨h₁,h₂⟩,rfl⟩
    rw [he]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right hc
  convert (isCompact_univ (X := Rim k q)).prod hb using 1
  ext x
  exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩

theorem centerCompact (h : ((0,0) : Plane) ∈ S) :
    IsCompact {x : Rim k q × S | x.2.val = (0,0)} := by
  have he : {x : Rim k q × S | x.2.val = (0,0)} = univ ×ˢ {⟨(0,0),h⟩} := by
    ext x
    exact ⟨fun e => ⟨trivial,Subtype.ext e⟩,fun e =>
      congrArg (fun t : S => t.val) (show x.2 = ⟨(0,0),h⟩ from e.2)⟩
  rw [he]
  exact isCompact_univ.prod isCompact_singleton

theorem seamLocal : LocalPlots (seamPlots k q S) := by
  constructor
  · intro n s p z h
    obtain ⟨U,ho,hx,g,hg,he⟩ := h
    have hc : ContinuousAt (fun y => ((p y).1.1.val,(p y).1.2.val,(p y).2.val)) z :=
      ((hg.continuousOn.continuousAt (ho.mem_nhds hx)).comp
        continuous_subtype_val.continuousAt).congr he
    exact ((IsEmbedding.subtypeVal.continuousAt_iff.mpr hc.fst).prodMk
      (IsEmbedding.subtypeVal.continuousAt_iff.mpr hc.snd.fst)).prodMk
      (IsEmbedding.subtypeVal.continuousAt_iff.mpr hc.snd.snd)
  · intro n s p g z he
    constructor
    · rintro ⟨U,ho,hx,F,hF,ef⟩
      exact ⟨U,ho,hx,F,hF,ef.trans (he.fun_comp _)⟩
    · rintro ⟨U,ho,hx,F,hF,ef⟩
      exact ⟨U,ho,hx,F,hF,ef.trans (he.symm.fun_comp _)⟩

theorem planeCutoff {d : ℝ} (hd : 0 < d) :
    ∃ χ : Plane → unitInterval, ContDiff ℝ ∞ (fun x => (χ x).val) ∧
      (∀ᶠ y in 𝓝 ((0,0) : Plane), χ y = 1) ∧
      ∀ y, ¬ (|y.1| ≤ d ∧ |y.2| ≤ d) → χ y = 0 := by
  obtain ⟨η,r,δ,hη,hδ,_,hr,h1,h0⟩ := Surgery.CollarLift.cutoff (show 0 < d^2 by positivity)
  let v (y : Plane) := y.1^2 + y.2^2
  have hv : ContDiff ℝ ∞ v := by unfold v; fun_prop
  refine ⟨η ∘ v,hη.comp hv,?_,?_⟩
  · exact (hv.continuous.continuousAt.eventually
      (gt_mem_nhds (show v (0,0) < δ by simpa [v] using hδ))).mono fun y hy => h1 _ hy.le
  · intro y hy
    apply h0
    unfold v
    rw [not_and_or,not_le,not_le] at hy
    rcases hy with h|h
    · nlinarith [sq_nonneg y.2,sq_abs y.1]
    · nlinarith [sq_nonneg y.1,sq_abs y.2]

def timeCut (a t w : unitInterval) : unitInterval :=
  ⟨(1-w.val)*a.val + w.val*t.val,
    add_nonneg (mul_nonneg (sub_nonneg.mpr w.property.2) a.property.1)
      (mul_nonneg w.property.1 t.property.1),
    by nlinarith [mul_le_mul_of_nonneg_left a.property.2 (sub_nonneg.mpr w.property.2),
      mul_le_mul_of_nonneg_left t.property.2 w.property.1]⟩

@[simp] theorem timeCut_self (a w : unitInterval) : timeCut a a w = a := by
  apply Subtype.ext
  change (1-w.val)*a.val + w.val*a.val = _
  ring

@[simp] theorem timeCut_zero (a t : unitInterval) : timeCut a t 0 = a := by
  apply Subtype.ext; simp [timeCut]

@[simp] theorem timeCut_one (a t : unitInterval) : timeCut a t 1 = t := by
  apply Subtype.ext; simp [timeCut]

end Box

section Supported
variable {S T : Set Plane} {H : unitInterval → Rim k q × S → Rim k q × T}
  {a : unitInterval} {d : ℝ}

def cutFamily (H : unitInterval → Rim k q × S → Rim k q × T)
    (a : unitInterval) (χ : Plane → unitInterval) (t : unitInterval) (x : Rim k q × S) :=
  H (timeCut a t (χ x.2.val)) x

@[simp] theorem cutFamily_self (χ : Plane → unitInterval) :
    cutFamily H a χ a = H a := by funext p; simp [cutFamily]

def ReadyAt (H : unitInterval → Rim k q × S → Rim k q × T)
    (a : unitInterval) (x : Rim k q × S) :=
  ∀ χ : Plane → unitInterval, ContDiff ℝ ∞ (fun z => (χ z).val) →
    TrackAt (seamPlots k q S) (seamPlots k q T) (cutFamily H a χ) a x

theorem ReadyAt.reg {x : Rim k q × S} (h : ReadyAt H a x) :
    Regular (seamPlots k q S) (seamPlots k q T) (H a) x := by
  have hm := (h (fun _ => 0) contDiff_const).reg.self_of_nhds
  simpa using hm

theorem chooseRadius (hs : ((0,0) : Plane) ∈ S)
    (fix : ∀ x : Rim k q × S, x.2.val = (0,0) →
      (H a x).1 = x.1 ∧ (H a x).2.val = (0,0))
    (ready : ∀ x : Rim k q × S, x.2.val = (0,0) → ∀ᶠ y in 𝓝 x, ReadyAt H a y)
    {U : Set (Rim k q × T)} (hu : IsOpen U) (hU : ∀ x, x.2.val = (0,0) → x ∈ U)
    {P : Rim k q × S → Prop} (hp : ∀ x, x.2.val = (0,0) → ∀ᶠ y in 𝓝 x, P y) :
    ∃ r : ℝ, 0 < r ∧ ∀ d < r, InjOn (H a) (box k q S d) ∧
      H a '' box k q S d ⊆ U ∧ ∀ y ∈ box k q S d, ReadyAt H a y ∧ P y := by
  let C : Set (Rim k q × S) := {x | x.2.val = (0,0)}
  have hi : InjOn (H a) C := by
    intro x hx y hy he
    exact Prod.ext ((fix x hx).1.symm.trans ((congrArg Prod.fst he).trans (fix y hy).1))
      (Subtype.ext ((show x.2.val = (0,0) from hx).trans (show y.2.val = (0,0) from hy).symm))
  have reg (x) (hx : x ∈ C) := (ready x hx).self_of_nhds.reg
  obtain ⟨B,ho,hb,hi'⟩ := hi.exists_isOpen_superset (centerCompact hs)
    (fun x hx => (reg x hx).cont) (fun x hx => (reg x hx).inj)
  have h : ∀ x : Rim k q × S, x.2.val = (0,0) →
      ∀ᶠ y in 𝓝 x, y ∈ B ∧ H a y ∈ U ∧ ReadyAt H a y ∧ P y := by
    intro x hx
    exact (ho.eventually_mem (hb hx)).and
      (((reg x hx).cont.eventually (hu.eventually_mem (hU _ (fix x hx).2))).and
        ((ready x hx).and (hp x hx)))
  obtain ⟨r,hr,h'⟩ := uniformSquare hs h
  refine ⟨r,hr,fun d hd => ?_⟩
  have e (x) (hx : x ∈ box k q S d) := h' x ⟨hx.1.trans_lt hd,hx.2.trans_lt hd⟩
  refine ⟨hi'.mono (fun x hx => (e x hx).1),?_,fun x hx => (e x hx).2.2⟩
  rintro _ ⟨x,hx,rfl⟩; exact (e x hx).2.1

theorem changeSide (hd : 0 < d) (hk : IsCompact (box k q S d))
    (hi : InjOn (H a) (box k q S d))
    (ready : ∀ x ∈ box k q S d, ReadyAt H a x)
    {χ : Plane → unitInterval} (hχ : ContDiff ℝ ∞ (fun z => (χ z).val))
    (h1 : ∀ᶠ z in 𝓝 ((0,0) : Plane), χ z = 1)
    (h0 : ∀ z, ¬ (|z.1| ≤ d ∧ |z.2| ≤ d) → χ z = 0) :
    ∀ᶠ t in 𝓝 a, ∃ e : Rim k q × T ≃ₜ Rim k q × T,
      Preserves (seamPlots k q _) (seamPlots k q _) e ∧
      (∀ x ∈ box k q S d, e (H a x) = cutFamily H a χ t x) ∧
      EqOn e id (H a '' box k q S d)ᶜ ∧
      ∀ x, x.2.val = (0,0) → e ∘ H a =ᶠ[𝓝 x] H t := by
  have h := swapNearby (A := cutFamily H a χ) (a := a) seamLocal hk
    (by simpa using hi) (fun x hx => ready x hx χ hχ)
    (fun t x hx => by simp [cutFamily,h0 x.2.val hx])
  rw [cutFamily_self] at h
  filter_upwards [h] with t ht
  obtain ⟨e,pe,fe,oe⟩ := ht
  refine ⟨e,pe,fe,oe,?_⟩
  intro x hx
  have ct : Tendsto (fun y : Rim k q × S => y.2.val) (𝓝 x) (𝓝 (0,0)) :=
    hx ▸ (continuous_snd.subtype_val.continuousAt (x := x))
  have hs : square d ∈ 𝓝 ((0,0) : Plane) :=
    ((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)).mem_nhds (by simpa using hd)
  filter_upwards [ct.eventually h1,ct.eventually (show ∀ᶠ z in 𝓝 ((0,0) : Plane), z ∈ square d from hs)] with y hy hz
  exact (fe y ⟨hz.1.le,hz.2.le⟩).trans (by simp [cutFamily,hy])

end Supported
section Compatibility
variable {s r d : ℝ}

def wallSide (p : Half k q r) := p.2.val.1 = 0 ∧ 0 ≤ p.2.val.2

theorem linked_left {p : Half k q r} {t : Quarter k q r} (h : linked p t) : wallSide p := by
  have he := h.2
  have hp := p.2.property.2
  rw [he] at hp
  unfold wallSide
  rw [he]
  exact ⟨le_antisymm t.2.property.2.1 hp,t.2.property.2.2⟩

theorem linked_right {p : Half k q r} {t : Quarter k q r} (h : linked p t) :
    t.2.val.1 = 0 := by rw [← h.2]; exact (linked_left h).1

theorem mateRight {p : Half k q r} (h : wallSide p) :
    ∃ t : Quarter k q r, linked p t :=
  ⟨(p.1,⟨p.2.val,p.2.property.1,h.1.le,h.2⟩),rfl,rfl⟩

theorem mateLeft {t : Quarter k q r} (h : t.2.val.1 = 0) :
    ∃ p : Half k q r, linked p t :=
  ⟨(t.1,⟨t.2.val,t.2.property.1,h.ge⟩),rfl,rfl⟩

theorem linked_box {p : Half k q r} {t : Quarter k q r} (h : linked p t) :
    p ∈ box k q _ d ↔ t ∈ box k q _ d := by
  change |p.2.val.1| ≤ d ∧ |p.2.val.2| ≤ d ↔ |t.2.val.1| ≤ d ∧ |t.2.val.2| ≤ d
  rw [h.2]

theorem compatibleChanges
    (F : unitInterval → Half k q s → Half k q r)
    (G : unitInterval → Quarter k q s → Quarter k q r)
    (a t : unitInterval) (χ : Plane → unitInterval)
    (hf : ∀ p ∈ box k q (leftHalf s) d, wallSide (F a p) → wallSide p)
    (hg : ∀ b ∈ box k q (quadrant s) d, ∀ i, (G i b).2.val.1 = 0 ↔ b.2.val.1 = 0)
    (hl : ∀ p ∈ box k q (leftHalf s) d, ∀ b, linked p b → ∀ i, linked (F i p) (G i b))
    (l : Half k q r ≃ₜ Half k q r) (j : Quarter k q r ≃ₜ Quarter k q r)
    (fl : ∀ x ∈ box k q (leftHalf s) d, l (F a x) = cutFamily F a χ t x)
    (gj : ∀ x ∈ box k q (quadrant s) d, j (G a x) = cutFamily G a χ t x)
    (ol : EqOn l id (F a '' box k q (leftHalf s) d)ᶜ)
    (oj : EqOn j id (G a '' box k q (quadrant s) d)ᶜ) :
    ∀ p b, linked p b ↔ linked (l p) (j b) := by
  have forward (p b) (h : linked p b) : linked (l p) (j b) := by
    by_cases hb : b ∈ G a '' box k q (quadrant s) d
    · obtain ⟨y,hy,rfl⟩ := hb
      obtain ⟨x,hx⟩ := mateLeft ((hg y hy a).mp (linked_right h))
      have hm := (linked_box hx).mpr hy
      have hh := hl x hm y hx a
      have he : p = F a x := Prod.ext (h.1.trans hh.1.symm) (Subtype.ext (h.2.trans hh.2.symm))
      rw [he,fl x hm,gj y hy]
      unfold cutFamily
      rw [hx.2]
      exact hl x hm y hx _
    have hp : p ∉ F a '' box k q (leftHalf s) d := by
      rintro ⟨x,hx,rfl⟩
      obtain ⟨y,hy⟩ := mateRight (hf x hx (linked_left h))
      have hh := hl x hx y hy a
      exact hb ⟨y,(linked_box hy).mp hx,Prod.ext (hh.1.symm.trans h.1)
        (Subtype.ext (hh.2.symm.trans h.2))⟩
    rw [ol hp,oj hb]; exact h
  intro p b
  refine ⟨forward p b,fun h => ?_⟩
  have hz : b.2.val.1 = 0 := by
    have he := linked_right h
    by_cases hb : b ∈ G a '' box k q (quadrant s) d
    · obtain ⟨y,hy,rfl⟩ := hb
      rw [gj y hy] at he
      exact (hg y hy a).mpr ((hg y hy _).mp he)
    rw [oj hb] at he; exact he
  obtain ⟨x,hx⟩ := mateLeft hz
  have hh := forward x b hx
  have ep : p = x := l.injective (Prod.ext (h.1.trans hh.1.symm)
    (Subtype.ext (h.2.trans hh.2.symm)))
  exact ep.symm ▸ hx

end Compatibility

section Motion
variable {r s : ℝ} {S T : Set Plane}

def motion (ht : ((0,0) : Plane) ∈ T)
    (f : Rim k q × S → Rim k q × T) (a : unitInterval) (p : Rim k q × S) :=
  blend a (start ht p) (f p)

theorem motion_fix {ht : ((0,0) : Plane) ∈ T}
    {f : OpenPartialHomeomorph (Rim k q × S) (Rim k q × T)}
    (hf : FixesCenter f) (a : unitInterval) (x : Rim k q × S) (hx : x.2.val = (0,0)) :
    (motion ht f a x).1 = x.1 ∧ (motion ht f a x).2.val = (0,0) := by
  obtain ⟨_,h1,h2⟩ := hf x hx
  have hi {m} (z : HandleData.Sphere m) : spherePath a z z = z := by
    apply spherePath_of_eq
    rw [← add_smul,sub_add_cancel,one_smul]
  simp [motion,blend,start,hx,ht,h1,h2,hi]

theorem squareConvex (r : ℝ) : Convex ℝ (square r) := by
  have he : square r = Ioo (-r) r ×ˢ Ioo (-r) r := by
    ext x; simp [square,abs_lt]
  rw [he]
  exact (convex_Ioo _ _).prod (convex_Ioo _ _)

theorem halfConvex (r : ℝ) : Convex ℝ (leftHalf r) :=
  (squareConvex r).inter (convex_halfSpace_ge (f := Prod.fst) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0)

theorem quarterConvex (r : ℝ) : Convex ℝ (quadrant r) :=
  (squareConvex r).inter
    ((convex_halfSpace_le (f := Prod.fst) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0).inter
      (convex_halfSpace_ge (f := Prod.snd) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0))

theorem motion_plane (ht : ((0,0) : Plane) ∈ T) (hc : Convex ℝ T)
    (f : Rim k q × S → Rim k q × T) (a : unitInterval) (x : Rim k q × S)
    (hx : x.2.val ∈ T) :
    (motion ht f a x).2.val = (1-a.val) • x.2.val + a.val • (f x).2.val := by
  have hm := hc hx (f x).2.property (sub_nonneg.mpr a.property.2)
    a.property.1 (sub_add_cancel 1 a.val)
  have e : (start ht x).2.val = x.2.val := by simp [start,hx]
  have m : (1-a.val) • (start ht x).2.val + a.val • (f x).2.val ∈ T := by rwa [e]
  simp only [motion,blend,dite_eq_left m,e]

theorem mix_negative (a : unitInterval) {u v : ℝ} (hu : u < 0) (hv : v < 0) :
    (1-a.val)*u + a.val*v < 0 := by
  rcases a.property.1.eq_or_lt with h|h
  · simpa [← h] using hu
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr a.property.2) hu.le)
    (mul_neg_of_pos_of_neg h hv)

theorem mix_zero (a : unitInterval) {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0)
    (h : v = 0 ↔ u = 0) : (1-a.val)*u + a.val*v = 0 ↔ u = 0 := by
  by_cases he : u = 0
  · simp [h.mpr he,he]
  exact iff_of_false (mix_negative a (lt_of_le_of_ne hu he)
    (lt_of_le_of_ne hv (mt h.mp he))).ne he

theorem motion_quarter {ht : ((0,0) : Plane) ∈ quadrant r}
    (g : Quarter k q s → Quarter k q r) (a : unitInterval) (x : Quarter k q s)
    (hx : x.2.val ∈ square r) (hn : (g x).2.val.1 = 0 ↔ x.2.val.1 = 0) :
    (motion ht g a x).2.val.1 = 0 ↔ x.2.val.1 = 0 := by
  rw [motion_plane ht (quarterConvex r) _ _ _ ⟨hx,x.2.property.2⟩]
  exact mix_zero a x.2.property.2.1 (g x).2.property.2.1 hn

theorem motion_half {ht : ((0,0) : Plane) ∈ leftHalf r}
    (f : Half k q s → Half k q r) (a : unitInterval) (x : Half k q s)
    (hx : x.2.val ∈ square r) (hn : (f x).2.val.1 = 0 ↔ x.2.val.1 = 0)
    (hv : wallSide (f x) → wallSide x) :
    wallSide (motion ht f a x) → wallSide x := by
  unfold wallSide
  rw [motion_plane ht (halfConvex r) _ _ _ ⟨hx,x.2.property.2⟩]
  rintro ⟨h1,h2⟩
  change (1-a.val)*x.2.val.1 + a.val*(f x).2.val.1 = 0 at h1
  have hu : x.2.val.1 = 0 := by
    by_contra h
    have e := mix_negative a (neg_neg_of_pos (lt_of_le_of_ne x.2.property.2 (Ne.symm h)))
      (neg_neg_of_pos (lt_of_le_of_ne (f x).2.property.2 (Ne.symm (mt hn.mp h))))
    linarith
  refine ⟨hu,?_⟩
  by_contra! h
  have hy : (f x).2.val.2 < 0 := lt_of_not_ge fun e => h.not_ge (hv ⟨hn.mpr hu,e⟩).2
  exact (mix_negative a h hy).not_ge h2

theorem motion_link {hf : ((0,0) : Plane) ∈ leftHalf r}
    {hg : ((0,0) : Plane) ∈ quadrant r} (f : Half k q s → Half k q r)
    (g : Quarter k q s → Quarter k q r) (a : unitInterval)
    {x : Half k q s} {y : Quarter k q s} (h : linked x y)
    (hx : x.2.val ∈ square r) (he : linked (f x) (g y)) :
    linked (motion hf f a x) (motion hg g a y) := by
  constructor
  · simp only [motion,blend,start,h.1,he.1]
  · rw [motion_plane hf (halfConvex r) _ _ _ ⟨hx,x.2.property.2⟩,
        motion_plane hg (quarterConvex r) _ _ _ ⟨h.2 ▸ hx,y.2.property.2⟩,h.2,he.2]

end Motion

section Foot
variable {r s : ℝ}
  {f : OpenPartialHomeomorph (Half k q s) (Half k q r)}
  {g : OpenPartialHomeomorph (Quarter k q s) (Quarter k q r)}

theorem nearFoot (hs : 0 < s) (hr : 0 < r) (hf : FixesCenter f) (hg : FixesCenter g)
    (link : ∀ p ∈ f.source, ∀ b ∈ g.source, linked p b ↔ linked (f p) (g b))
    (x : Half k q s) (hx : x.2.val = (0,0)) :
    ∀ᶠ y in 𝓝 x, y ∈ f.source ∧ y.2.val ∈ square r ∧ (wallSide (f y) → wallSide y) := by
  have h0 : ((0,0) : Plane) ∈ quadrant s := ⟨by simpa [square] using hs,le_rfl,le_rfl⟩
  have h1 : ((0,0) : Plane) ∈ quadrant r := ⟨by simpa [square] using hr,le_rfl,le_rfl⟩
  have htarget (t : Quarter k q r) (ht : t.2.val = (0,0)) : t ∈ g.target := by
    let b : Quarter k q s := (t.1,⟨(0,0),h0⟩)
    obtain ⟨hb,he,he'⟩ := hg b rfl
    have eq : g b = t := Prod.ext he (Subtype.ext (he'.trans ht.symm))
    exact eq ▸ g.map_source hb
  obtain ⟨d,hd,hg'⟩ := uniformSquare (k := k) (q := q) (P := fun b => b ∈ g.target)
    h1 (fun t ht => g.open_target.eventually_mem (htarget t ht))
  have op (v : ℝ) : IsOpen (square v) :=
    (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
  have hi := (hf x hx).1
  have c : ContinuousAt (fun p => (f p).2.val) x :=
    continuous_subtype_val.continuousAt.comp (f.continuousAt hi).snd
  have e : (f x).2.val ∈ square d := by rw [(hf x hx).2.2]; simpa [square] using hd
  have e' : x.2.val ∈ square r := by rw [hx]; simpa [square] using hr
  have c' : Continuous (fun p : Half k q s => p.2.val) := by fun_prop
  filter_upwards [f.open_source.mem_nhds hi,((op r).preimage c').mem_nhds e',
    c.preimage_mem_nhds ((op d).mem_nhds e)] with y hy hy' he
  refine ⟨hy,hy',fun hw => ?_⟩
  obtain ⟨b,hb⟩ := mateRight hw
  have hm : b ∈ g.target := hg' b (by rw [← hb.2]; exact he)
  apply linked_left ((link y hy _ (g.map_target hm)).mpr ?_)
  rw [g.right_inv hm]
  exact hb

theorem nearQuarter (hr : 0 < r) (hg : FixesCenter g)
    (x : Quarter k q s) (hx : x.2.val = (0,0)) :
    ∀ᶠ y in 𝓝 x, y ∈ g.source ∧ y.2.val ∈ square r := by
  have op : IsOpen (square r) :=
    (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
  have e : x.2.val ∈ square r := by rw [hx]; simpa [square] using hr
  have c : Continuous (fun p : Quarter k q s => p.2.val) := by fun_prop
  exact (g.open_source.eventually_mem (hg x hx).1).and ((op.preimage c).eventually_mem e)

end Foot
def RegularMotions : Prop :=
  ∀ (k q : ℕ) [NeZero k] [NeZero q] (r s : ℝ) (hr : 0 < r), 0 < s →
  ∀ (f : OpenPartialHomeomorph (Half k q s) (Half k q r))
    (g : OpenPartialHomeomorph (Quarter k q s) (Quarter k q r)),
    FixesCenter f → FixesCenter g →
    PlotMap (seamPlots k q _) (seamPlots k q _) f →
    PlotMap (seamPlots k q _) (seamPlots k q _) f.symm →
    PlotMap (seamPlots k q _) (seamPlots k q _) g →
    PlotMap (seamPlots k q _) (seamPlots k q _) g.symm →
    (∀ p ∈ f.source, (f p).2.val.1 = 0 ↔ p.2.val.1 = 0) →
    (∀ t ∈ g.source, ((g t).2.val.1 = 0 ↔ t.2.val.1 = 0) ∧
      ((g t).2.val.2 = 0 ↔ t.2.val.2 = 0)) →
    (∀ p ∈ f.source, ∀ t ∈ g.source, linked p t ↔ linked (f p) (g t)) →
    ∀ a : unitInterval,
    (∀ p : Half k q s, p.2.val = (0,0) →
      ∀ᶠ y in 𝓝 p, ReadyAt (motion (T := leftHalf r) ⟨by simpa [square] using hr,le_rfl⟩ f) a y) ∧
    (∀ b : Quarter k q s, b.2.val = (0,0) →
      ∀ᶠ y in 𝓝 b, ReadyAt (motion (T := quadrant r)
        ⟨by simpa [square] using hr,le_rfl,le_rfl⟩ g) a y)

theorem stepsOfRegular (h : RegularMotions) : LocalSteps := by
  intro k q _ _ r s hr hs f g hf hg pf pf' pg pg' fn gn link U hu hc a
  obtain ⟨rf,rg⟩ := h k q r s hr hs f g hf hg pf pf' pg pg' fn gn link a
  have hr' : ((0,0) : Plane) ∈ square r := by simpa [square] using hr
  have hs' : ((0,0) : Plane) ∈ square s := by simpa [square] using hs
  have lf : ((0,0) : Plane) ∈ leftHalf r := ⟨hr',le_rfl⟩
  have bg : ((0,0) : Plane) ∈ quadrant r := ⟨hr',le_rfl,le_rfl⟩
  let F := motion lf f
  let G := motion bg g
  obtain ⟨u,hu',hfu⟩ := chooseRadius (H := F) ⟨hs',le_rfl⟩
    (motion_fix hf a) rf hu hc (nearFoot hs hr hf hg link)
  obtain ⟨v,hv',hgv⟩ := chooseRadius (H := G) ⟨hs',le_rfl,le_rfl⟩
    (motion_fix hg a) rg isOpen_univ (fun _ _ => trivial) (nearQuarter hr hg)
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hs (lt_min hu' hv'))
  obtain ⟨ds,du,dv⟩ := (show d < s ∧ d < u ∧ d < v by simpa [lt_min_iff] using hd')
  obtain ⟨if',sf,af⟩ := hfu d du
  obtain ⟨ig',_,ag⟩ := hgv d dv
  obtain ⟨χ,hχ,h1,h0⟩ := planeCutoff hd
  have kl : IsCompact (box k q (leftHalf s) d) :=
    boxCompact (C := {p | 0 ≤ p.1}) (isClosed_le continuous_const continuous_fst) ds
  have kb : IsCompact (box k q (quadrant s) d) :=
    boxCompact (C := {p | p.1 ≤ 0} ∩ {p | 0 ≤ p.2})
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_le continuous_const continuous_snd)) ds
  have cl := kl.image_of_continuousOn (f := F a) (fun x hx =>
    (af x hx).1.reg.cont.continuousWithinAt)
  have cb := kb.image_of_continuousOn (f := G a) (fun x hx =>
    (ag x hx).1.reg.cont.continuousWithinAt)
  filter_upwards [changeSide hd kl if' (fun x hx => (af x hx).1) hχ h1 h0,
    changeSide hd kb ig' (fun x hx => (ag x hx).1) hχ h1 h0] with t ht ht'
  obtain ⟨l,pl,fl,ol,gl⟩ := ht
  obtain ⟨b,pb,gb,ob,gb'⟩ := ht'
  refine ⟨l,b,_,_,cl,sf,ol,cb,ob,pl,pb,?_,gl,gb'⟩
  apply compatibleChanges F G a t χ _ _ _ l b fl gb ol ob
  · intro x hx
    obtain ⟨_,hx',hxr,he⟩ := af x hx
    exact motion_half f a x hxr (fn x hx') he
  · intro y hy i
    obtain ⟨_,hy',hyr⟩ := ag y hy
    exact motion_quarter g i y hyr (gn y hy').1
  · intro x hx y he i
    obtain ⟨_,hx',hxr,_⟩ := af x hx
    have hy := (ag y ((linked_box he).mp hx)).2.1
    exact motion_link f g i he hxr ((link x hx' y hy).mp he)

theorem alignOfRegular (h : RegularMotions) : alignRimType.{u} :=
  alignOfModel (modelOfSteps (stepsOfRegular h))


section AmbientTrack

open CollarComparison

/-- Restriction of an ambient map open at a point to two corresponding subsets. -/
theorem restrict_map {X Y D E : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace D] [TopologicalSpace E]
    {i : X → D} {j : Y → E} (hi : IsEmbedding i) (hj : IsEmbedding j)
    {x : X} {F : D → E} {f : X → Y} (hf : map F (𝓝 (i x)) = 𝓝 (F (i x)))
    (he : F ∘ i =ᶠ[𝓝 x] j ∘ f)
    (hs : ∀ᶠ y in 𝓝 (i x), y ∈ range i ↔ F y ∈ range j) :
    map f (𝓝 x) = 𝓝 (f x) := by
  apply Filter.map_injective hj.injective
  have hx : F (i x) = j (f x) := he.eq_of_nhds
  rw [map_map,← Filter.map_congr he,← map_map,hi.map_nhds_eq,hj.map_nhds_eq,← hx,
    nhdsWithin_eq_iff_eventuallyEqSet.mpr (show range i =ᶠ[𝓝 (i x)] F ⁻¹' range j from
      hs.mono fun _ h => propext h)]
  unfold nhdsWithin
  rw [map_inf_principal_preimage,hf]

abbrev Space (k q : ℕ) := V k × V q × Plane
variable {S T : Set Plane}
def posn (x : Rim k q × S) : Space k q := (x.1.1.val,x.1.2.val,x.2.val)
def timed (z : unitInterval × (Rim k q × S)) : ℝ × Space k q := (z.1.val,posn z.2)

theorem posn_emb : IsEmbedding (posn (k := k) (q := q) (S := S)) := by
  let i : Rim k q × S → (V k × V q) × Plane :=
    Prod.map (Prod.map Subtype.val Subtype.val) Subtype.val
  have hi : IsEmbedding i :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal
  exact (Homeomorph.prodAssoc (V k) (V q) Plane).isEmbedding.comp hi

theorem timed_emb : IsEmbedding (timed (k := k) (q := q) (S := S)) :=
  IsEmbedding.subtypeVal.prodMap posn_emb

variable {A : unitInterval → Rim k q × S → Rim k q × T}

theorem slice_map {z : unitInterval × (Rim k q × S)}
    (h : map (track A) (𝓝 z) = 𝓝 (track A z)) :
    map (A z.1) (𝓝 z.2) = 𝓝 (A z.1 z.2) := by
  refine restrict_map (isEmbedding_prodMkRight z.1) (isEmbedding_prodMkRight z.1)
    h EventuallyEq.rfl (Eventually.of_forall ?_)
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨b,hb⟩
    exact ⟨y.2,Prod.ext (Prod.mk.inj hb).1 rfl⟩

theorem pushSlice {a : unitInterval} {x : Rim k q × S}
    {F : ℝ × Space k q → ℝ × Space k q} (h : Nice F (a.val,posn x))
    {m} {s : Set (ModelData.Euclidean m)} {p : s → Rim k q × S} {p₂ : s → Rim k q × T} {z : s}
    (hx : p z = x) (hp : seamPlots k q S s p z)
    (he : ∀ᶠ y in 𝓝 z, F (a.val,posn (p y)) = (a.val,posn (p₂ y))) :
    seamPlots k q T s p₂ z := by
  let l : Space k q → ℝ × Space k q := fun y => (a.val,y)
  have h' : Nice (Prod.snd ∘ F ∘ l) (posn (p z)) := by
    rw [hx]
    exact (Nice.of_global contDiff_snd).comp
      (h.comp (Nice.of_global (contDiff_const.prodMk contDiff_id)))
  obtain ⟨U,ho,hu,hs⟩ := h'
  obtain ⟨V,hv,hz,g,hg,eg⟩ := Surgery.Radial.ambient_comp (i := posn) hp ho hu hs
  exact ⟨V,hv,hz,g,hg,eg.trans (he.mono fun y hy => congrArg Prod.snd hy)⟩


theorem ofAmbient {a : unitInterval} {x : Rim k q × S}
    (e : OpenPartialHomeomorph (ℝ × Space k q) (ℝ × Space k q))
    (hx : timed (a,x) ∈ e.source)
    (hf : Nice e (timed (a,x))) (hg : Nice e.symm (e (timed (a,x))))
    (he : e ∘ timed =ᶠ[𝓝 (a,x)] timed ∘ track A)
    (hs : ∀ᶠ y in 𝓝 (timed (a,x)), y ∈ range (timed (S := S)) ↔
      e y ∈ range (timed (S := T))) :
    TrackAt (seamPlots k q S) (seamPlots k q T) A a x := by
  have ct := (timed_emb (k := k) (q := q) (S := S)).continuous
  let B := timed ⁻¹' e.source ∩ {z | e (timed z) = timed (track A z)}
  have hb : B ∈ 𝓝 (a,x) := inter_mem (ct.continuousAt.preimage_mem_nhds
    (e.open_source.mem_nhds hx)) he
  have inj : InjOn (track A) B := by
    intro z hz w hw h
    exact timed_emb.injective (e.injOn hz.1 hw.1 (hz.2.trans
      ((congrArg timed h).trans hw.2.symm)))
  have localMap (z : unitInterval × (Rim k q × S)) (hz : B ∈ 𝓝 z)
      (hs' : ∀ᶠ y in 𝓝 (timed z), y ∈ range (timed (S := S)) ↔
        e y ∈ range (timed (S := T))) :
      map (track A) (𝓝 z) = 𝓝 (track A z) :=
    restrict_map timed_emb timed_emb (e.map_nhds_eq (mem_of_mem_nhds hz).1)
      (show e ∘ timed =ᶠ[𝓝 z] timed ∘ track A from
        (eventually_mem_set.mpr hz).mono fun _ h => h.2) hs'
  refine ⟨localMap _ hb hs,⟨B,hb,inj⟩,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr (eventually_mem_set.mpr hb),
    ct.continuousAt.eventually (eventually_eventually_nhds.mpr hs),
    ct.continuousAt.eventually hf.near,
    ((e.continuousAt hx).comp ct.continuousAt).eventually hg.near] with z hz hs' h1 h2
  have cc : Continuous (fun y : Rim k q × S => (z.1,y)) :=
    continuous_const.prodMk continuous_id
  have hz' : ∀ᶠ y in 𝓝 z.2, (z.1,y) ∈ B := cc.continuousAt.eventually hz
  refine ⟨slice_map (localMap z hz hs'),⟨_,hz',?_⟩,?_⟩
  · intro y hy w hw h
    exact (Prod.mk.inj (inj hy hw (Prod.ext rfl h))).2
  · intro m s p u hu cp
    have em : ∀ᶠ y in 𝓝 u, (z.1,p y) ∈ B := cp.eventually (by rw [hu]; exact hz')
    constructor
    · intro hp
      exact pushSlice (a := z.1) h1 hu hp (em.mono fun y hy => hy.2)
    · intro hp
      have h2' : Nice e.symm (z.1.val,posn (A z.1 z.2)) := by
        change Nice e.symm (timed (track A z))
        rw [← hz.self_of_nhds.2]
        exact h2
      apply pushSlice (a := z.1) h2' (congrArg (A z.1) hu) hp
      filter_upwards [em] with y hy
      exact (congrArg e.symm hy.2.symm).trans (e.left_inv hy.1)

end AmbientTrack

section VariableTime
open CollarComparison
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem derivative_near {F : E → E} {x : E} (h : Nice F x)
    (hi : Function.Injective (fderiv ℝ F x)) :
    ∀ᶠ y in 𝓝 x, Function.Injective (fderiv ℝ F y) := by
  let D := fderiv ℝ F x
  have hb : Function.Bijective D := ⟨hi,
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi⟩
  let e := (LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv
  obtain ⟨U,ho,hx,ht⟩ := h
  have hv := (ht.continuousOn_fderiv_of_isOpen ho (by simp)).isOpen_inter_preimage
    ho (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := E))
  filter_upwards [hv.mem_nhds ⟨hx,e,rfl⟩] with y hy
  obtain ⟨_,l,hl⟩ := hy
  change (l : E →L[ℝ] E) = fderiv ℝ F y at hl
  rw [← hl]; exact l.injective

omit [FiniteDimensional ℝ E] in
theorem inject_track {F : ℝ × E → E} {a : ℝ} {x : E} (h : Nice F (a,x))
    (hi : Function.Injective (fderiv ℝ (fun y => F (a,y)) x)) :
    Function.Injective (fderiv ℝ (fun z => (z.1,F z)) (a,x)) := by
  let D := fderiv ℝ F (a,x)
  have hd : HasFDerivAt F D (a,x) := h.diff.hasFDerivAt
  have hs := hd.comp x (hasFDerivAt_prodMk_right a x)
  change Function.Injective (fderiv ℝ (F ∘ Prod.mk a) x) at hi
  rw [hs.fderiv] at hi
  rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := (a,x))).prodMk hd).fderiv]
  rintro ⟨b,u⟩ ⟨c,v⟩ he
  obtain ⟨rfl,e⟩ : b = c ∧ D (b,u) = D (c,v) := Prod.mk.inj he
  refine Prod.ext rfl (hi ?_)
  change D (0,u) = D (0,v)
  simpa using (show D ((b,u) - (b,0)) = D ((b,v) - (b,0)) by rw [map_sub,map_sub,e])

variable {S T : Set Plane} {H : unitInterval → Rim k q × S → Rim k q × T}
  {a : unitInterval} {x : Rim k q × S}

def changeParameter (a : unitInterval) (χ : Plane → unitInterval)
    (z : ℝ × Space k q) : ℝ × Space k q :=
  ((1-(χ z.2.2.2).val)*a.val + (χ z.2.2.2).val*z.1,z.2)

@[simp] theorem parameter_base (a : unitInterval) (χ : Plane → unitInterval) (y : Space k q) :
    changeParameter a χ (a.val,y) = (a.val,y) := by
  unfold changeParameter
  congr 1
  ring

theorem ready_of_lift (F : ℝ × Space k q → Space k q)
    (hf : Nice F (timed (a,x)))
    (hi : Function.Injective (fderiv ℝ (fun y => F (a.val,y)) (posn x)))
    (he : ∀ᶠ z in 𝓝 (a,x), F (timed z) = posn (H z.1 z.2))
    (hs : ∀ᶠ z in 𝓝 (timed (a,x)), z.2 ∈ range (posn (S := S)) ↔
      F z ∈ range (posn (S := T))) :
    ∀ᶠ y in 𝓝 x, ReadyAt H a y := by
  have cp := (posn_emb (k := k) (q := q) (S := S)).continuous
  have cy : Continuous (fun p : Rim k q × S => (a,p)) := continuous_const.prodMk continuous_id
  have ct := (timed_emb (k := k) (q := q) (S := S)).continuous.comp cy
  have nn : Nice (fun y => F (a.val,y)) (posn x) :=
    hf.comp (f := fun y : Space k q => (a.val,y)) (x := posn x) (Nice.of_global (contDiff_const.prodMk contDiff_id))
  filter_upwards [cp.continuousAt.eventually (derivative_near nn hi),
    ct.continuousAt.eventually hf.near,
    cy.continuousAt.eventually (eventually_eventually_nhds.mpr he),
    ct.continuousAt.eventually (eventually_eventually_nhds.mpr hs)] with y hy hn ey sy
  intro χ hχ
  let p := timed (a,y)
  let L := changeParameter (k := k) (q := q) a χ
  have smooth : ContDiff ℝ ∞ L := by
    have h : ContDiff ℝ ∞ (fun z : ℝ × Space k q => (χ z.2.2.2).val) :=
      hχ.comp (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × Space k q => z.2.2.2))
    unfold L changeParameter
    fun_prop
  have eq : L p = p := parameter_base _ _ _
  have hl : Nice (F ∘ L) p :=
    (show Nice F (L p) by rw [eq]; exact hn).comp (Nice.of_global smooth)
  have hder : Function.Injective (fderiv ℝ (fun u => (F ∘ L) (a.val,u)) (posn y)) := by
    simpa only [Function.comp_apply,L,parameter_base] using hy
  let M := fun z => (z.1,(F ∘ L) z)
  have hm : Nice M p := (Nice.of_global contDiff_fst).pair hl
  obtain ⟨V,vo,hv,hv'⟩ := hm
  obtain ⟨e,hp,ee,inv⟩ := Surgery.Radial.smoothInverse vo hv' hv (inject_track hl hder)
  refine ofAmbient e hp (by rw [ee]; exact ⟨V,vo,hv,hv'⟩)
    ⟨_,e.open_target,e.map_source hp,inv⟩ ?_ ?_
  · let j : unitInterval × (Rim k q × S) → unitInterval × (Rim k q × S) :=
      fun z => (timeCut a z.1 (χ z.2.2.val),z.2)
    have cj : Continuous j := by
      have cχ : Continuous χ := IsEmbedding.subtypeVal.continuous_iff.mpr hχ.continuous
      unfold j timeCut
      fun_prop
    have tj : Tendsto j (𝓝 (a,y)) (𝓝 (a,y)) := by
      simpa [j] using cj.continuousAt (x := (a,y)) |>.tendsto
    filter_upwards [tj.eventually ey] with z hz
    rw [Function.comp_apply,ee]
    exact Prod.ext rfl hz
  · have tl : Tendsto L (𝓝 p) (𝓝 p) := by simpa only [eq] using (smooth.continuous.continuousAt (x := p)).tendsto
    filter_upwards [tl.eventually sy] with z hz
    rw [ee]
    constructor
    · rintro ⟨⟨b,w⟩,rfl⟩
      obtain ⟨v,he'⟩ := hz.mp ⟨w,rfl⟩
      exact ⟨(b,v),Prod.ext rfl he'⟩
    · rintro ⟨⟨b,w⟩,h⟩
      obtain ⟨v,he'⟩ := hz.mpr ⟨w,congrArg Prod.snd h⟩
      exact ⟨(b,v),Prod.ext (Prod.mk.inj h).1 he'⟩

end VariableTime

section Lifts
open CollarComparison

variable {S T : Set Plane}
  {f : OpenPartialHomeomorph (Rim k q × S) (Rim k q × T)} {x : Rim k q × S}

theorem localExtension (hf : PlotMap (seamPlots k q S) (seamPlots k q T) f)
    (hx : x ∈ f.source) :
    ∃ g : Space k q → Space k q, Nice g (posn x) ∧
      ∀ᶠ y in 𝓝 x, g (posn y) = posn (f y) := by
  let m := Module.finrank ℝ (Space k q)
  let e : Space k q ≃L[ℝ] ModelData.Euclidean m :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [ModelData.Euclidean,m])
  let j := e ∘ (posn (k := k) (q := q) (S := S))
  have hj : IsEmbedding j := e.toHomeomorph.isEmbedding.comp posn_emb
  let b := Equiv.ofInjective j hj.injective
  have he (y : range j) : e.symm y.val = posn (b.symm y) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (congrArg Subtype.val (b.apply_symm_apply y)).symm
  have hplot : seamPlots k q S (range j) b.symm (b x) :=
    ⟨univ,isOpen_univ,mem_univ _,e.symm,e.symm.contDiff.contDiffOn,Eventually.of_forall he⟩
  obtain ⟨U,ho,hu,g,hg,eg⟩ := hf (by rw [b.symm_apply_apply]; exact hx)
    (seamLocal.cont hplot) hplot
  have hb : Continuous b := IsEmbedding.subtypeVal.continuous_iff.mpr hj.continuous
  refine ⟨g ∘ e, (show Nice g (e (posn x)) from ⟨U,ho,hu,hg⟩).comp
    (Nice.of_global e.contDiff),?_⟩
  filter_upwards [hb.continuousAt.eventually eg] with y hy
  change g (e (posn y)) = posn (f (b.symm (b y))) at hy
  rwa [b.symm_apply_apply] at hy

end Lifts

section RadialLift
open CollarComparison Surgery.Radial
variable {S T : Set Plane}

def project (z : Space k q) : Space k q :=
  (normalizeV z.1,normalizeV z.2.1,z.2.2)

def stretch (z w : Space k q) : Space k q := (‖z.1‖ • w.1,‖z.2.1‖ • w.2.1,w.2.2)

@[simp] theorem project_posn (x : Rim k q × S) : project (posn x) = posn x :=
  Prod.ext (normalizeV_unit x.1.1.property)
    (Prod.ext (normalizeV_unit x.1.2.property) rfl)

@[simp] theorem stretch_posn (x : Rim k q × S) (w : Space k q) :
    stretch (posn x) w = w := by
  simp [stretch,posn,x.1.1.property,x.1.2.property]

theorem project_stretch {z : Space k q} (h : z.1 ≠ 0) (h' : z.2.1 ≠ 0)
    (p : Rim k q × S) : project (stretch z (posn p)) = posn p := by
  have e {n} (v : V n) (hv : v ≠ 0) (w : HandleData.Sphere n) :
      normalizeV (‖v‖ • w.val) = w.val := by
    simp [normalizeV,norm_smul,w.property,smul_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  exact Prod.ext (e _ h _) (Prod.ext (e _ h' _) rfl)

theorem stretch_cancel {z : Space k q} (h : z.1 ≠ 0) (h' : z.2.1 ≠ 0)
    (p : Rim k q × S) : stretch (stretch z (posn p)) (project z) = z := by
  simp [stretch,posn,project,normalizeV,norm_smul,p.1.1.property,p.1.2.property,smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),mul_inv_cancel₀ (norm_ne_zero_iff.mpr h')]

def regularRadii (k q : ℕ) := {z : Space k q | z.1 ≠ 0 ∧ z.2.1 ≠ 0}

theorem radii_open : IsOpen (regularRadii k q) :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_snd.fst continuous_const)

theorem radii_posn (x : Rim k q × S) : posn x ∈ regularRadii k q :=
  ⟨norm_ne_zero_iff.mp (by unfold posn; dsimp; rw [x.1.1.property]; exact one_ne_zero),
   norm_ne_zero_iff.mp (by unfold posn; dsimp; rw [x.1.2.property]; exact one_ne_zero)⟩

theorem normalized_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Set E} {p : E → V k} (hp : ContDiffOn ℝ ∞ p u)
    (hn : ∀ y ∈ u, p y ≠ 0) : ContDiffOn ℝ ∞ (fun y => normalizeV (p y)) u :=
  ((hp.norm ℝ hn).inv (fun y hy => norm_ne_zero_iff.mpr (hn y hy))).smul hp

theorem project_nice (x : Rim k q × S) : Nice project (posn x) :=
  ⟨_,radii_open,radii_posn x,
    (normalized_smooth contDiffOn_fst (fun _ h => h.1)).prodMk
      ((normalized_smooth contDiffOn_snd.fst (fun _ h => h.2)).prodMk contDiffOn_snd.snd)⟩

theorem near_project (x : Rim k q × S) {P : Rim k q × S → Prop}
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ z in 𝓝 (posn x), z.2.2 ∈ S → ∃ y, project z = posn y ∧ P y := by
  rw [posn_emb.nhds_eq_comap x] at hp
  obtain ⟨B,hb,h⟩ := mem_comap.mp hp
  have tp : Tendsto project (𝓝 (posn x)) (𝓝 (posn x)) := by
    simpa only [project_posn] using (project_nice x).diff.continuousAt.tendsto
  filter_upwards [radii_open.mem_nhds (radii_posn x), tp hb] with z hz hB
  intro hs
  let y : Rim k q × S :=
    ((⟨_,normalizeV_norm hz.1⟩,⟨_,normalizeV_norm hz.2⟩),⟨_,hs⟩)
  exact ⟨y,rfl,h (a := y) hB⟩

def Lifts (f : Rim k q × S → Rim k q × T) (x : Rim k q × S)
    (F : Space k q → Space k q) :=
  Nice F (posn x) ∧ ∀ᶠ y in 𝓝 x, ∀ z, project z = posn y → F z = stretch z (posn (f y))

theorem lift_exists {f : OpenPartialHomeomorph (Rim k q × S) (Rim k q × T)}
    (hf : PlotMap (seamPlots k q S) (seamPlots k q T) f)
    {x : Rim k q × S} (hx : x ∈ f.source) :
    ∃ F, Lifts f x F := by
  obtain ⟨g,ng,eg⟩ := localExtension hf hx
  have hn := (show Nice g (project (posn x)) by rwa [project_posn]).comp (project_nice x)
  obtain ⟨U,ho,hx',hu⟩ := hn
  refine ⟨fun z => stretch z (g (project z)),⟨_,ho.inter radii_open,⟨hx',radii_posn x⟩,?_⟩,?_⟩
  · have h := hu.mono (inter_subset_left (t := regularRadii k q))
    exact ((contDiffOn_fst.norm ℝ (fun _ hz => hz.2.1)).smul h.fst).prodMk
      (((contDiffOn_snd.fst.norm ℝ (fun _ hz => hz.2.2)).smul h.snd.fst).prodMk h.snd.snd)
  · filter_upwards [eg] with y hy
    intro z hz
    rw [hz,hy]


variable {f : OpenPartialHomeomorph (Rim k q × S) (Rim k q × T)}
  {x : Rim k q × S} {F : Space k q → Space k q}

theorem Lifts.eq (h : Lifts f x F) : F (posn x) = posn (f x) := by
  rw [h.2.self_of_nhds _ (project_posn x),stretch_posn]

theorem Lifts.near (h : Lifts f x F) {P : Rim k q × S → Prop}
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ z in 𝓝 (posn x), z.2.2 ∈ S →
      ∃ y, P y ∧ z.2.2 = y.2.val ∧ (F z).2.2 = (f y).2.val := by
  filter_upwards [near_project x (hp.and h.2)] with z hz
  intro hs
  obtain ⟨y,he,hy,hf⟩ := hz hs
  exact ⟨y,hy,congrArg (fun u : Space k q => u.2.2) he,by rw [hf z he]; rfl⟩

theorem Lifts.fixed (h : Lifts f x F) (hf : FixesCenter f)
    (hx : x.2.val = (0,0)) :
    ∀ᶠ z in 𝓝 (posn x), z.2.2 = (0,0) → F z = z := by
  have hs : ((0,0) : Plane) ∈ S := hx ▸ x.2.property
  filter_upwards [near_project x h.2,radii_open.mem_nhds (radii_posn x)] with z hz hr
  intro he
  obtain ⟨y,hy,ey⟩ := hz (he.symm ▸ hs)
  have hy0 : y.2.val = (0,0) := (congrArg (fun u : Space k q => u.2.2) hy).symm.trans he
  obtain ⟨_,h1,h2⟩ := hf y hy0
  have hpos : posn (f y) = posn y := by simp only [posn,h1,h2,hy0]
  rw [ey z hy,hpos,← hy]
  simp [stretch,project,Surgery.Radial.normalizeV,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr.1),mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr.2)]

theorem Lifts.injective (h : Lifts f x F)
    (hf : PlotMap (seamPlots k q T) (seamPlots k q S) f.symm)
    (hx : x ∈ f.source) (hu : UniqueDiffOn ℝ S) :
    Function.Injective (fderiv ℝ F (posn x)) := by
  obtain ⟨G,hg⟩ := lift_exists hf (f.map_source hx)
  let C := (univ : Set (V k)) ×ˢ ((univ : Set (V q)) ×ˢ S)
  have hc : UniqueDiffOn ℝ C := uniqueDiffOn_univ.prod (uniqueDiffOn_univ.prod hu)
  have hm : posn x ∈ C := ⟨trivial,trivial,x.2.property⟩
  have eq : G ∘ F =ᶠ[𝓝[C] posn x] id := by
    have he := (h.2.and (f.open_source.eventually_mem hx)).and
      ((f.continuousAt hx).eventually hg.2)
    filter_upwards [self_mem_nhdsWithin,(near_project x he).filter_mono nhdsWithin_le_nhds,
      (radii_open.eventually_mem (radii_posn x)).filter_mono nhdsWithin_le_nhds] with z hz hy hr
    obtain ⟨y,ey,⟨ef,hs⟩,eg⟩ := hy hz.2.2
    rw [Function.comp_apply,ef z ey,eg _ (project_stretch hr.1 hr.2 _),f.left_inv hs,
      ← ey,stretch_cancel hr.1 hr.2]
    rfl
  have dg : DifferentiableAt ℝ G (F (posn x)) := by rw [h.eq]; exact hg.1.diff
  have hd := dg.hasFDerivAt.comp (posn x) h.1.diff.hasFDerivAt
  have hi := hc _ hm |>.eq hd.hasFDerivWithinAt
    ((hasFDerivAt_id (𝕜 := ℝ) (posn x)).hasFDerivWithinAt.congr_of_eventuallyEq
      eq (eq.eq_of_nhdsWithin hm))
  intro u v he
  have he' := congrArg (fderiv ℝ G (F (posn x))) he
  change ((fderiv ℝ G (F (posn x))).comp (fderiv ℝ F (posn x))) u =
    ((fderiv ℝ G (F (posn x))).comp (fderiv ℝ F (posn x))) v at he'
  rw [hi] at he'
  exact he'

theorem half_unique {r : ℝ} (hr : 0 < r) : UniqueDiffOn ℝ (leftHalf r) := by
  apply uniqueDiffOn_convex (halfConvex r)
  let U : Set Plane := square r ∩ {z | 0 < z.1}
  have ho : IsOpen U :=
    ((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)).inter
      (isOpen_lt continuous_const continuous_fst)
  refine ⟨(r/2,0),interior_maximal (show U ⊆ leftHalf r from fun _ h => ⟨h.1,h.2.le⟩) ho ?_⟩
  simp [U,square,abs_of_pos (half_pos hr),hr,half_lt_self hr]

theorem quarter_unique {r : ℝ} (hr : 0 < r) : UniqueDiffOn ℝ (quadrant r) := by
  apply uniqueDiffOn_convex (quarterConvex r)
  let U : Set Plane := square r ∩ ({z | z.1 < 0} ∩ {z | 0 < z.2})
  have ho : IsOpen U :=
    ((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)).inter
      ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const continuous_snd))
  refine ⟨(-(r/2),r/2),interior_maximal (show U ⊆ quadrant r from
    fun _ h => ⟨h.1,h.2.1.le,h.2.2.le⟩) ho ?_⟩
  simp [U,square,abs_of_pos (half_pos hr),hr,half_lt_self hr]

end RadialLift

section Axes
open CollarComparison

abbrev uAxis (k q : ℕ) : Space k q := (0,0,1,0)
abbrev vAxis (k q : ℕ) : Space k q := (0,0,0,1)
def uCoord (k q : ℕ) : Space k q →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ (V q) Plane).comp (ContinuousLinearMap.snd ℝ (V k) _))
def vCoord (k q : ℕ) : Space k q →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ (V q) Plane).comp (ContinuousLinearMap.snd ℝ (V k) _))

def tangential (z : Space k q) : Space k q := (z.1,z.2.1,0,0)

theorem decomposition (z : Space k q) :
    tangential z + z.2.2.1 • uAxis k q + z.2.2.2 • vAxis k q = z := by
  ext <;> simp [tangential,uAxis,vAxis]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ray_deriv {F : E → E} {x : E} (hf : DifferentiableAt ℝ F x) (v : E) :
    HasDerivAt (fun t : ℝ => F (x + t • v)) (fderiv ℝ F x v) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hd : HasFDerivAt F (fderiv ℝ F x) (x + (0:ℝ) • v) := by
    simpa using hf.hasFDerivAt
  exact hd.comp_hasDerivAt _ h

theorem fixed_deriv {F : Space k q → Space k q} {x : Space k q} (hf : Nice F x)
    (hx : x.2.2 = 0) (he : ∀ᶠ z in 𝓝 x, z.2.2 = 0 → F z = z)
    (v : Space k q) (hv : v.2.2 = 0) : fderiv ℝ F x v = v := by
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).continuousAt (x := 0) |>.tendsto
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  apply (ray_deriv hf.diff v).unique
  apply h.congr_of_eventuallyEq
  filter_upwards [ht.eventually he] with t h'
  exact h' (by simp [hx,hv])

theorem ray_nonneg {F : E → E} {x : E} (hf : Nice F x) (l : E →L[ℝ] ℝ) (v : E)
    (hz : l (F x) = 0) (hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ l (F (x + t • v))) :
    0 ≤ l (fderiv ℝ F x v) := by
  have hd := l.hasFDerivAt.comp_hasDerivAt 0 (ray_deriv hf.diff v)
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  apply ge_of_tendsto (ht.mono_left (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ by
    intro t ht; exact (ne_of_gt ht))))
  filter_upwards [hp,self_mem_nhdsWithin] with t h ht'
  simp only [slope_def_field,Function.comp_apply,zero_smul,add_zero,hz,sub_zero]
  exact div_nonneg h (le_of_lt ht')

theorem ray_zero {F : E → E} {x : E} (hf : Nice F x) (l : E →L[ℝ] ℝ) (v : E)
    (hz : l (F x) = 0) (hp : ∀ᶠ t : ℝ in 𝓝[>] 0, l (F (x + t • v)) = 0) :
    l (fderiv ℝ F x v) = 0 := by
  have h := ray_nonneg hf (-l) v (by simp [hz]) (hp.mono fun t ht => by simp [ht])
  exact le_antisymm (by simpa using h) (ray_nonneg hf l v hz (hp.mono fun _ e => e.ge))

theorem positive_diagonal {D : Space k q →L[ℝ] Space k q}
    (hi : Function.Injective D) (ht : ∀ z, z.2.2 = 0 → D z = z)
    (h0 : (D (vAxis k q)).2.2.1 = 0)
    (hu : 0 ≤ (D (uAxis k q)).2.2.1) (hv : 0 ≤ (D (vAxis k q)).2.2.2) :
    0 < (D (uAxis k q)).2.2.1 ∧ 0 < (D (vAxis k q)).2.2.2 := by
  have hs := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi
  constructor
  · obtain ⟨z,hz⟩ := hs (uAxis k q)
    change D z = uAxis k q at hz
    have he := congrArg (fun w : Space k q => w.2.2.1)
      ((congrArg D (decomposition z)).trans hz)
    apply lt_of_le_of_ne hu
    intro e
    rw [map_add,map_add,map_smul,map_smul,ht _ rfl] at he
    simp [tangential,h0,← e,uAxis] at he
  · apply lt_of_le_of_ne hv
    intro e
    have hd := ht (D (vAxis k q)) (Prod.ext h0 e.symm)
    have he := hi hd
    have h' := congrArg (fun w : Space k q => w.2.2.2) he
    change (D (vAxis k q)).2.2.2 = 1 at h'
    linarith

end Axes

section Correct
open CollarComparison
variable {r s : ℝ}
def withoutU (z : Space k q) : Space k q := (z.1,z.2.1,0,z.2.2.2)
def withoutV (z : Space k q) : Space k q := (z.1,z.2.1,z.2.2.1,0)

def correct (F : Space k q → Space k q) (z : Space k q) : Space k q :=
  ((F z).1,(F z).2.1,(F z).2.2.1 - (F (withoutU z)).2.2.1,
    (F z).2.2.2 - (F (withoutV z)).2.2.2)

theorem correctU (F : Space k q → Space k q) (z : Space k q) (h : z.2.2.1 = 0) :
    (correct F z).2.2.1 = 0 := by
  have he : withoutU z = z := Prod.ext rfl (Prod.ext rfl (Prod.ext h.symm rfl))
  simp [correct,he]

theorem correctV (F : Space k q → Space k q) (z : Space k q) (h : z.2.2.2 = 0) :
    (correct F z).2.2.2 = 0 := by
  have he : withoutV z = z := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl h.symm))
  simp [correct,he]

theorem correct_nice {F : Space k q → Space k q} {x : Space k q}
    (hf : Nice F x) (hx : x.2.2 = 0) : Nice (correct F) x := by
  have hu : withoutU x = x := Prod.ext rfl (Prod.ext rfl
    (Prod.ext (congrArg Prod.fst hx).symm rfl))
  have hv : withoutV x = x := Prod.ext rfl (Prod.ext rfl
    (Prod.ext rfl (congrArg Prod.snd hx).symm))
  have nu : Nice (F ∘ withoutU) x := (show Nice F (withoutU x) by rwa [hu]).comp
    (Nice.of_global (by unfold withoutU; fun_prop))
  have nv : Nice (F ∘ withoutV) x := (show Nice F (withoutV x) by rwa [hv]).comp
    (Nice.of_global (by unfold withoutV; fun_prop))
  obtain ⟨U,ho,hx',h⟩ := (hf.pair (nu.pair nv))
  exact ⟨U,ho,hx',h.fst.fst.prodMk (h.fst.snd.fst.prodMk
    ((h.fst.snd.snd.fst.sub h.snd.fst.snd.snd.fst).prodMk
      (h.fst.snd.snd.snd.sub h.snd.snd.snd.snd.snd)))⟩

theorem correct_lift {g : OpenPartialHomeomorph (Quarter k q s) (Quarter k q r)}
    {F : Space k q → Space k q} {x : Quarter k q s} (hx : x.2.val = (0,0))
    (hs : 0 < s) (hm : x ∈ g.source) (h : Lifts g x F)
    (gn : ∀ t ∈ g.source, ((g t).2.val.1 = 0 ↔ t.2.val.1 = 0) ∧
      ((g t).2.val.2 = 0 ↔ t.2.val.2 = 0)) : Lifts g x (correct F) := by
  let u (y : Quarter k q s) : Quarter k q s :=
    (y.1,⟨(0,y.2.val.2),⟨by simpa using hs,y.2.property.1.2⟩,le_rfl,y.2.property.2.2⟩)
  let v (y : Quarter k q s) : Quarter k q s :=
    (y.1,⟨(y.2.val.1,0),⟨y.2.property.1.1,by simpa using hs⟩,y.2.property.2.1,le_rfl⟩)
  have cu : Continuous u := by unfold u; fun_prop
  have cv : Continuous v := by unfold v; fun_prop
  have eu : u x = x := Prod.ext rfl (Subtype.ext (Prod.ext (congrArg Prod.fst hx).symm rfl))
  have ev : v x = x := Prod.ext rfl (Subtype.ext (Prod.ext rfl (congrArg Prod.snd hx).symm))
  have hu : Tendsto u (𝓝 x) (𝓝 x) := by simpa only [eu] using (cu.continuousAt (x := x)).tendsto
  have hv : Tendsto v (𝓝 x) (𝓝 x) := by simpa only [ev] using (cv.continuousAt (x := x)).tendsto
  have he := h.2.and (g.open_source.eventually_mem hm)
  refine ⟨correct_nice h.1 hx,?_⟩
  filter_upwards [h.2,hu.eventually he,hv.eventually he] with y hy uy vy
  intro z hz
  have e1 : (F (withoutU z)).2.2.1 = 0 := by
    rw [uy.1 (withoutU z) (congrArg withoutU hz)]
    exact (gn _ uy.2).1.mpr rfl
  have e2 : (F (withoutV z)).2.2.2 = 0 := by
    rw [vy.1 (withoutV z) (congrArg withoutV hz)]
    exact (gn _ vy.2).2.mpr rfl
  simp only [correct,e1,e2,sub_zero,hy z hz]

end Correct

section Sign
open CollarComparison
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-sided sign control from a positive normal derivative along the plane.
Compare a point with its projection using strict differentiability. -/
theorem preservesSign {f : E → ℝ} {x : E} (hf : Nice f x)
    (l : E →L[ℝ] ℝ) (v : E) (hn : ‖v‖ = 1) (hl : l v = 1) (hx : l x = 0)
    (hz : ∀ᶠ y in 𝓝 x, l y = 0 → f y = 0) (hp : 0 < fderiv ℝ f x v) :
    ∀ᶠ y in 𝓝 x, (0 ≤ f y ↔ 0 ≤ l y) ∧ (f y ≤ 0 ↔ l y ≤ 0) := by
  let d := fderiv ℝ f x v
  let p := fun y => y - l y • v
  have cp : Continuous p := by unfold p; fun_prop
  have ep : p x = x := by simp [p,hx]
  have tp : Tendsto p (𝓝 x) (𝓝 x) := by simpa only [ep] using (cp.continuousAt (x := x)).tendsto
  obtain ⟨U,ho,hm,h⟩ := hf
  have hd := ((h.contDiffAt (ho.mem_nhds hm)).hasStrictFDerivAt (by simp)).isLittleO.def (half_pos hp)
  have ht : Tendsto (fun y => (y,p y)) (𝓝 x) (𝓝 (x,x)) := tendsto_id.prodMk_nhds tp
  filter_upwards [ht.eventually hd,tp.eventually hz] with y hy he
  have h0 := he (by simp [p,hl])
  change ‖f y - f (p y) - fderiv ℝ f x (y - p y)‖ ≤ d / 2 * ‖y - p y‖ at hy
  rw [h0,sub_zero,show y - p y = l y • v by simp [p],map_smul,smul_eq_mul,norm_smul,
    hn,mul_one,Real.norm_eq_abs,Real.norm_eq_abs] at hy
  change |f y - l y * d| ≤ d / 2 * |l y| at hy
  have hd' : 0 < d := hp
  rcases lt_trichotomy (l y) 0 with h|h|h
  · rw [abs_of_neg h,abs_le] at hy
    have hh : f y < 0 := by nlinarith
    exact ⟨iff_of_false hh.not_ge h.not_ge,iff_of_true hh.le h.le⟩
  · have e : f y = 0 := by simpa [h] using hy
    simp [h,e]
  · rw [abs_of_pos h,abs_le] at hy
    have hh : 0 < f y := by nlinarith
    exact ⟨iff_of_true hh.le h.le,iff_of_false hh.not_ge h.not_ge⟩

end Sign

section Interpolated
open CollarComparison
open Surgery.Radial (normalizeV normalizeV_unit normalizeV_norm)
variable {S T : Set Plane} {F : Space k q → Space k q} {x : Space k q}

def mixSpace (F : Space k q → Space k q) (y : ℝ × Space k q) :=
  (1-y.1) • y.2 + y.1 • F y.2

def slide (F : Space k q → Space k q) (y : ℝ × Space k q) :=
  stretch y.2 (project (mixSpace F y))

theorem mix_fixed {z : Space k q} (h : F z = z) (t : ℝ) : mixSpace F (t,z) = z := by
  simp only [mixSpace,h,← add_smul,sub_add_cancel,one_smul]

theorem stretch_project {z : Space k q} (h : z ∈ regularRadii k q) :
    stretch z (project z) = z := by
  simp [stretch,project,normalizeV,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h.1),
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr h.2)]

theorem slide_fixed (h : F x = x) (hr : x ∈ regularRadii k q) (t : ℝ) :
    slide F (t,x) = x := by rw [slide,mix_fixed h,stretch_project hr]

theorem mix_nice (hf : Nice F x) (t : ℝ) : Nice (mixSpace F) (t,x) := by
  obtain ⟨U,ho,hu,h⟩ := hf
  refine ⟨Prod.snd ⁻¹' U,ho.preimage continuous_snd,hu,?_⟩
  have hs := h.comp (contDiffOn_snd (𝕜 := ℝ) (s := (Prod.snd ⁻¹' U : Set (ℝ × Space k q))))
    (fun _ h => h)
  exact ((contDiffOn_const.sub contDiffOn_fst).smul contDiffOn_snd).add (contDiffOn_fst.smul hs)

theorem slide_nice (hf : Nice F x) (he : F x = x) (hr : x ∈ regularRadii k q)
    (t : ℝ) : Nice (slide F) (t,x) := by
  obtain ⟨U,ho,hu,h⟩ := mix_nice hf t
  let B : Set (ℝ × Space k q) := U ∩ mixSpace F ⁻¹' regularRadii k q ∩ Prod.snd ⁻¹' regularRadii k q
  have hb : IsOpen B := (h.continuousOn.isOpen_inter_preimage ho radii_open).inter
    (radii_open.preimage continuous_snd)
  have hm : (t,x) ∈ B := ⟨⟨hu,show mixSpace F (t,x) ∈ _ by rwa [mix_fixed he]⟩,hr⟩
  have hg := h.mono (show B ⊆ U from fun _ h => h.1.1)
  have hs : ContDiffOn ℝ ∞ (fun y : ℝ × Space k q => y.2) B := contDiffOn_snd
  exact ⟨B,hb,hm,((hs.fst.norm ℝ (fun _ h => h.2.1)).smul
    (normalized_smooth hg.fst (fun _ h => h.1.2.1))).prodMk
    (((hs.snd.fst.norm ℝ (fun _ h => h.2.2)).smul
      (normalized_smooth hg.snd.fst (fun _ h => h.1.2.2))).prodMk hg.snd.snd)⟩

theorem slide_plane (F : Space k q → Space k q) (y : ℝ × Space k q) :
    (slide F y).2.2 = (1-y.1) • y.2.2.2 + y.1 • (F y.2).2.2 := rfl

theorem slide_deriv (hf : Nice F x) (he : F x = x) (hr : x ∈ regularRadii k q)
    (a : ℝ) (z : Space k q) :
    (fderiv ℝ (fun y => slide F (a,y)) x z).2.2 =
      (1-a) • z.2.2 + a • (fderiv ℝ F x z).2.2 := by
  let π : Space k q →L[ℝ] Plane :=
    (ContinuousLinearMap.snd ℝ (V q) Plane).comp (ContinuousLinearMap.snd ℝ (V k) _)
  have hd := (slide_nice hf he hr a).diff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right a x)
  have h1 := π.hasFDerivAt.comp x hd
  have h2 := ((π.hasFDerivAt (x := x)).const_smul (1-a)).add
    ((π.hasFDerivAt.comp x hf.diff.hasFDerivAt).const_smul a)
  change (fderiv ℝ (slide F ∘ Prod.mk a) x z).2.2 = _
  rw [hd.fderiv]
  exact DFunLike.congr_fun (h1.unique h2) z

end Interpolated

section Triangle
open CollarComparison

structure Triangular (D : Space k q →L[ℝ] Space k q) : Prop where
  base : ∀ z, z.2.2 = 0 → D z = z
  off : (D (vAxis k q)).2.2.1 = 0
  first : 0 < (D (uAxis k q)).2.2.1
  second : 0 < (D (vAxis k q)).2.2.2

theorem Triangular.inj {D : Space k q →L[ℝ] Space k q} (h : Triangular D) :
    Function.Injective D := by
  have hz (w : Space k q) (hw : D w = 0) : w = 0 := by
    have he := (congrArg D (decomposition w)).trans hw
    rw [map_add,map_add,map_smul,map_smul,h.base _ rfl] at he
    have hu := congrArg (fun y : Space k q => y.2.2.1) he
    have hv := congrArg (fun y : Space k q => y.2.2.2) he
    have h1 : w.2.2.1 = 0 := by
      simpa [tangential,h.off,h.first.ne'] using hu
    have h2 : w.2.2.2 = 0 := by
      simpa [tangential,h1,h.second.ne'] using hv
    exact (h.base _ (Prod.ext h1 h2)).symm.trans hw
  intro x y e
  exact sub_eq_zero.mp (hz _ (by rw [map_sub,e,sub_self]))

theorem mixed_pos (a : unitInterval) {v : ℝ} (hv : 0 < v) :
    0 < (1-a.val)*1 + a.val*v := by
  rcases a.property.1.eq_or_lt with h|h
  · simp [← h]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr a.property.2) one_pos.le)
    (mul_pos h hv)

variable {F : Space k q → Space k q} {x : Space k q}

theorem triangle_slide (hf : Nice F x) (hx : x.2.2 = 0) (hr : x ∈ regularRadii k q)
    (he : ∀ᶠ z in 𝓝 x, z.2.2 = 0 → F z = z)
    (h : Triangular (fderiv ℝ F x)) (a : unitInterval) :
    Triangular (fderiv ℝ (fun z => slide F (a.val,z)) x) := by
  have h0 := he.self_of_nhds hx
  have hd := slide_deriv hf h0 hr a.val
  constructor
  · have hn : Nice (fun z => slide F (a.val,z)) x :=
      (slide_nice hf h0 hr a.val).comp (f := fun z : Space k q => (a.val,z))
        (Nice.of_global (contDiff_const.prodMk contDiff_id))
    apply fixed_deriv hn hx
    filter_upwards [he,radii_open.mem_nhds hr] with z hz hm using
      fun h => slide_fixed (hz h) hm a.val
  · rw [hd]
    change (1-a.val)*0 + a.val*_ = 0
    rw [h.off,mul_zero,mul_zero,add_zero]
  · rw [hd]; exact mixed_pos a h.first
  · rw [hd]; exact mixed_pos a h.second

theorem signLift {B : ℝ × Space k q → Space k q} {a : ℝ}
    (h : Nice B (a,x)) (l : Space k q →L[ℝ] ℝ) (v : Space k q) (hv : ‖v‖ = 1)
    (hl : l v = 1) (hx : l x = 0)
    (hz : ∀ᶠ y in 𝓝 (a,x), l y.2 = 0 → l (B y) = 0)
    (hp : 0 < l (fderiv ℝ (fun z => B (a,z)) x v)) :
    ∀ᶠ y in 𝓝 (a,x), (0 ≤ l (B y) ↔ 0 ≤ l y.2) ∧ (l (B y) ≤ 0 ↔ l y.2 ≤ 0) := by
  have hn : Nice (l ∘ B) (a,x) := (Nice.of_global l.contDiff).comp h
  have hv' : ‖((0:ℝ),v)‖ = 1 := by simp [Prod.norm_def,hv]
  refine preservesSign hn (l.comp (ContinuousLinearMap.snd ℝ ℝ _)) (0,v) hv' hl hx hz ?_
  have hd := h.diff.hasFDerivAt
  have ds := hd.comp x (hasFDerivAt_prodMk_right a x)
  rw [(l.hasFDerivAt.comp _ hd).fderiv]
  change 0 < l (fderiv ℝ (B ∘ Prod.mk a) x v) at hp
  rw [ds.fderiv] at hp
  exact hp

end Triangle

section Agreement
open CollarComparison
open Surgery.Radial (normalizeV normalizeV_unit normalizeV_norm)
variable {S T : Set Plane} {F : Space k q → Space k q} {x : Rim k q × S}
  {f : OpenPartialHomeomorph (Rim k q × S) (Rim k q × T)}

theorem posn_range (z : Space k q) :
    z ∈ range (posn (S := S)) ↔ ‖z.1‖ = 1 ∧ ‖z.2.1‖ = 1 ∧ z.2.2 ∈ S := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.1.1.property,y.1.2.property,y.2.property⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨((⟨_,h1⟩,⟨_,h2⟩),⟨_,h3⟩),rfl⟩

theorem slide_range (a : unitInterval) (hf : Nice F (posn x)) (he : F (posn x) = posn x)
    (hs : ∀ᶠ z in 𝓝 (timed (a,x)), z.2.2.2 ∈ S ↔ (slide F z).2.2 ∈ T) :
    ∀ᶠ z in 𝓝 (timed (a,x)), z.2 ∈ range (posn (S := S)) ↔
      slide F z ∈ range (posn (S := T)) := by
  have hn : mixSpace F (timed (a,x)) ∈ regularRadii k q :=
    (mix_fixed he a.val).symm ▸ radii_posn x
  filter_upwards [hs,(mix_nice hf a.val).diff.continuousAt.eventually
    (radii_open.eventually_mem hn)] with z hz hm
  rw [posn_range,posn_range,← hz]
  simp [slide,stretch,project,norm_smul,normalizeV_norm hm.1,normalizeV_norm hm.2]

theorem path_val (a : unitInterval) (x y : HandleData.Sphere k)
    (h : (1-a.val) • x.val + a.val • y.val ≠ 0) :
    (spherePath a x y).val = normalizeV ((1-a.val) • x.val + a.val • y.val) := by
  simp [spherePath,h,normalizeV]

theorem slide_agree (a : unitInterval) (h : Lifts f x F) (hx : x.2.val = (0,0))
    (hf : FixesCenter f) (ht : ((0,0) : Plane) ∈ T) (hc : Convex ℝ T)
    (hs : ∀ᶠ y in 𝓝 x, y.2.val ∈ T) :
    ∀ᶠ z in 𝓝 (a,x), slide F (timed z) = posn (motion ht f z.1 z.2) := by
  have he := (h.fixed hf hx).self_of_nhds hx
  have hn : mixSpace F (timed (a,x)) ∈ regularRadii k q := by
    change mixSpace F (a.val,posn x) ∈ _
    rw [mix_fixed he]; exact radii_posn x
  have cm : ContinuousAt (mixSpace F ∘ timed) (a,x) :=
    (mix_nice h.1 a.val).diff.continuousAt.comp (f := timed) (x := (a,x)) timed_emb.continuous.continuousAt
  filter_upwards [cm.eventually (radii_open.eventually_mem hn),
    continuousAt_snd.eventually (h.2.and hs)] with z hz hy
  have eq : F (posn z.2) = posn (f z.2) := by
    rw [hy.1 _ (project_posn _),stretch_posn]
  have em : mixSpace F (timed z) = (1-z.1.val) • posn z.2 + z.1.val • posn (f z.2) := by
    change (1-z.1.val) • posn z.2 + z.1.val • F (posn z.2) = _
    rw [eq]
  change mixSpace F (timed z) ∈ regularRadii k q at hz
  rw [em] at hz
  unfold slide
  rw [em]
  change stretch (posn z.2) _ = _
  rw [stretch_posn]
  exact Prod.ext (path_val z.1 z.2.1.1 (f z.2).1.1 hz.1).symm
    (Prod.ext (path_val z.1 z.2.1.2 (f z.2).1.2 hz.2).symm
      (motion_plane ht hc f z.1 z.2 hy.2).symm)

end Agreement

section Certification
open CollarComparison
variable {r s : ℝ} {S T : Set Plane} {F : Space k q → Space k q} {x : Rim k q × S}
  {f : OpenPartialHomeomorph (Rim k q × S) (Rim k q × T)}

theorem ray_limit (v : Space k q) (x : Space k q) :
    Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
  have c : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  simpa using (c.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

theorem certify (h : Lifts f x F) (hx : x.2.val = (0,0)) (hf : FixesCenter f)
    (pf : PlotMap (seamPlots k q T) (seamPlots k q S) f.symm) (hd : UniqueDiffOn ℝ S)
    (hz : ∀ᶠ z in 𝓝 (posn x), z.2.2.1 = 0 → (F z).2.2.1 = 0)
    (hu : 0 ≤ (fderiv ℝ F (posn x) (uAxis k q)).2.2.1)
    (hv : ∀ᶠ z in 𝓝 (posn x), z.2.2.1 = 0 → 0 ≤ z.2.2.2 → 0 ≤ (F z).2.2.2) :
    Triangular (fderiv ℝ F (posn x)) := by
  have fe := h.fixed hf hx
  have hy := fe.self_of_nhds hx
  have hm : (F (posn x)).2.2 = 0 := by rw [hy]; exact hx
  have h0 : (fderiv ℝ F (posn x) (vAxis k q)).2.2.1 = 0 := by
    apply ray_zero h.1 (uCoord k q) (vAxis k q) (congrArg Prod.fst hm)
    filter_upwards [(ray_limit (vAxis k q) (posn x)).eventually hz] with t ht
    exact ht (by simp [vAxis,posn,hx])
  have h2 : 0 ≤ (fderiv ℝ F (posn x) (vAxis k q)).2.2.2 := by
    apply ray_nonneg h.1 (vCoord k q) (vAxis k q) (congrArg Prod.snd hm)
    filter_upwards [(ray_limit (vAxis k q) (posn x)).eventually hv,self_mem_nhdsWithin]
      with t ht ht'
    exact ht (by simp [vAxis,posn,hx]) (by simpa [vAxis,posn,hx] using (le_of_lt ht' : 0 ≤ t))
  have hh := fixed_deriv h.1 (show (posn x).2.2 = 0 from hx) fe
  have d := positive_diagonal (h.injective pf (hf x hx).1 hd) hh h0 hu h2
  exact ⟨hh,h0,d.1,d.2⟩

theorem square_near {x : Space k q} (hx : x.2.2 = 0) (hs : 0 < s) :
    ∀ᶠ z in 𝓝 x, z.2.2 ∈ square s := by
  have ho : IsOpen (square s) := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  exact (ho.preimage (show Continuous (fun z : Space k q => z.2.2) by fun_prop)).eventually_mem
    (show x.2.2 ∈ square s by rw [hx]; simpa [square] using hs)

theorem norm_u : ‖uAxis k q‖ = 1 := by simp [uAxis,Prod.norm_def]
theorem norm_v : ‖vAxis k q‖ = 1 := by simp [vAxis,Prod.norm_def]

theorem uSign (a : unitInterval) (h : Lifts f x F) (hx : x.2.val = (0,0))
    (hf : FixesCenter f) (hd : Triangular (fderiv ℝ F (posn x)))
    (hz : ∀ᶠ z in 𝓝 (posn x), z.2.2.1 = 0 → (F z).2.2.1 = 0) :
    ∀ᶠ y in 𝓝 (a.val,posn x), (0 ≤ (slide F y).2.2.1 ↔ 0 ≤ y.2.2.2.1) ∧
      ((slide F y).2.2.1 ≤ 0 ↔ y.2.2.2.1 ≤ 0) := by
  have fe := h.fixed hf hx
  have hn := slide_nice h.1 (fe.self_of_nhds hx) (radii_posn x) a.val
  have ht := triangle_slide h.1 hx (radii_posn x) fe hd a
  apply signLift hn (uCoord k q) (uAxis k q) norm_u rfl (congrArg Prod.fst hx) _ ht.first
  filter_upwards [continuousAt_snd.eventually hz] with y hy
  intro he
  change (1-y.1)*y.2.2.2.1 + y.1*(F y.2).2.2.1 = 0
  change y.2.2.2.1 = 0 at he
  rw [hy he,he,mul_zero,mul_zero,add_zero]

theorem vSign (a : unitInterval) (h : Lifts f x F) (hx : x.2.val = (0,0))
    (hf : FixesCenter f) (hd : Triangular (fderiv ℝ F (posn x)))
    (hz : ∀ z, z.2.2.2 = 0 → (F z).2.2.2 = 0) :
    ∀ᶠ y in 𝓝 (a.val,posn x), 0 ≤ (slide F y).2.2.2 ↔ 0 ≤ y.2.2.2.2 := by
  have fe := h.fixed hf hx
  have hn := slide_nice h.1 (fe.self_of_nhds hx) (radii_posn x) a.val
  have ht := triangle_slide h.1 hx (radii_posn x) fe hd a
  refine (signLift hn (vCoord k q) (vAxis k q) norm_v rfl
    (congrArg Prod.snd hx) ?_ ht.second).mono fun _ e => e.1
  filter_upwards with y
  intro he
  change (1-y.1)*y.2.2.2.2 + y.1*(F y.2).2.2.2 = 0
  change y.2.2.2.2 = 0 at he
  rw [hz _ he,he,mul_zero,mul_zero,add_zero]

end Certification

section Finale
variable {s r : ℝ}
  {f : OpenPartialHomeomorph (Half k q s) (Half k q r)}
  {g : OpenPartialHomeomorph (Quarter k q s) (Quarter k q r)}

theorem squareAt {E : Type} [TopologicalSpace E] {x : E} {p : E → Plane}
    (h : ContinuousAt p x) (he : p x = (0,0)) (hr : 0 < r) :
    ∀ᶠ z in 𝓝 x, p z ∈ square r := by
  have ho : IsOpen (square r) := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  exact h.eventually (ho.eventually_mem (show p x ∈ square r by rw [he]; simpa [square] using hr))

theorem sharedFoot (hs : 0 < s) (hf : FixesCenter f) (hg : FixesCenter g)
    (link : ∀ p ∈ f.source, ∀ b ∈ g.source, linked p b ↔ linked (f p) (g b))
    {x : Half k q s} (hx : x.2.val = (0,0)) :
    ∀ᶠ y in 𝓝 x, wallSide y → wallSide (f y) := by
  have h0 : ((0,0) : Plane) ∈ quadrant s := ⟨by simpa [square] using hs,le_rfl,le_rfl⟩
  obtain ⟨d,hd,h⟩ := uniformSquare (k := k) (q := q) (P := fun p => p ∈ g.source)
    h0 (fun b hb => g.open_source.eventually_mem (hg b hb).1)
  have c : Continuous (fun p : Half k q s => p.2.val) := by fun_prop
  filter_upwards [squareAt c.continuousAt hx hd,
    f.open_source.mem_nhds (hf x hx).1] with y hy hm
  intro hw
  obtain ⟨t,ht⟩ := mateRight hw
  exact linked_left ((link y hm t (h t (by rw [← ht.2]; exact hy))).mp ht)

theorem halfReady (hs : 0 < s) (hr : 0 < r) (hf : FixesCenter f)
    (pf : PlotMap (seamPlots k q _) (seamPlots k q _) f)
    (pi : PlotMap (seamPlots k q _) (seamPlots k q _) f.symm)
    (fn : ∀ p ∈ f.source, (f p).2.val.1 = 0 ↔ p.2.val.1 = 0)
    {x : Half k q s} (hx : x.2.val = (0,0))
    (hw : ∀ᶠ y in 𝓝 x, wallSide y → wallSide (f y))
    (a : unitInterval) (ht : ((0,0) : Plane) ∈ leftHalf r) :
    ∀ᶠ y in 𝓝 x, ReadyAt (motion ht f) a y := by
  obtain ⟨F,h⟩ := lift_exists pf (hf x hx).1
  have eq := (h.fixed hf hx).self_of_nhds hx
  have hp : (posn x).2.2 = 0 := hx
  have near := h.near ((f.open_source.eventually_mem (hf x hx).1).and hw)
  have hz : ∀ᶠ z in 𝓝 (posn x), z.2.2.1 = 0 → (F z).2.2.1 = 0 := by
    filter_upwards [near,square_near hp hs] with z h' hzs
    intro hu
    obtain ⟨y,⟨hy,_⟩,ey,ey'⟩ := h' ⟨hzs,hu.ge⟩
    rw [ey',fn _ hy,← ey]; exact hu
  have hv : ∀ᶠ z in 𝓝 (posn x), z.2.2.1 = 0 → 0 ≤ z.2.2.2 → 0 ≤ (F z).2.2.2 := by
    filter_upwards [near,square_near hp hs] with z h' hzs
    intro hu hv
    obtain ⟨y,⟨_,hy⟩,ey,ey'⟩ := h' ⟨hzs,hu.ge⟩
    rw [ey']
    exact (hy (by unfold wallSide; rw [← ey]; exact ⟨hu,hv⟩)).2
  have hu : 0 ≤ (fderiv ℝ F (posn x) (uAxis k q)).2.2.1 := by
    apply ray_nonneg h.1 (uCoord k q) (uAxis k q)
      (by rw [eq]; exact congrArg Prod.fst hx)
    filter_upwards [(ray_limit (uAxis k q) (posn x)).eventually (near.and (square_near hp hs)),
      self_mem_nhdsWithin] with t h' ht'
    obtain ⟨y,_,_,ey'⟩ := h'.1 ⟨h'.2,by simpa [posn,hx,uAxis] using (le_of_lt ht' : 0 ≤ t)⟩
    exact (show 0 ≤ (F (posn x + t • uAxis k q)).2.2.1 by rw [ey']; exact (f y).2.property.2)
  have hd := certify h hx hf pi (half_unique hs) hz hu hv
  have ha := triangle_slide h.1 hp (radii_posn x) (h.fixed hf hx) hd a
  have hn := slide_nice h.1 eq (radii_posn x) a.val
  have c : Continuous (fun p : Half k q s => p.2.val) := by fun_prop
  apply ready_of_lift (slide F) hn ha.inj
    (slide_agree a h hx hf ht (halfConvex r)
      ((squareAt c.continuousAt hx hr).mono fun y hy => ⟨hy,y.2.property.2⟩))
  apply slide_range a h.1 eq
  have hy : (slide F (a.val,posn x)).2.2 = (0,0) := by
    rw [slide_fixed eq (radii_posn x)]; exact hx
  filter_upwards [uSign a h hx hf hd hz,
    squareAt hn.diff.continuousAt.snd.snd hy hr,
    continuousAt_snd.eventually (square_near hp hs)] with z h1 h2 h3
  exact ⟨fun b => ⟨h2,h1.1.mpr b.2⟩,fun b => ⟨h3,h1.1.mp b.2⟩⟩

theorem quarterReady (hs : 0 < s) (hr : 0 < r) (hg : FixesCenter g)
    (pg : PlotMap (seamPlots k q _) (seamPlots k q _) g)
    (pi : PlotMap (seamPlots k q _) (seamPlots k q _) g.symm)
    (gn : ∀ t ∈ g.source, ((g t).2.val.1 = 0 ↔ t.2.val.1 = 0) ∧
      ((g t).2.val.2 = 0 ↔ t.2.val.2 = 0))
    {x : Quarter k q s} (hx : x.2.val = (0,0))
    (a : unitInterval) (ht : ((0,0) : Plane) ∈ quadrant r) :
    ∀ᶠ y in 𝓝 x, ReadyAt (motion ht g) a y := by
  obtain ⟨B,hb⟩ := lift_exists pg (hg x hx).1
  let F := correct B
  have h : Lifts g x F := correct_lift hx hs (hg x hx).1 hb gn
  have eq := (h.fixed hg hx).self_of_nhds hx
  have hp : (posn x).2.2 = 0 := hx
  have near := h.near (g.open_source.eventually_mem (hg x hx).1)
  have hz : ∀ᶠ z in 𝓝 (posn x), z.2.2.1 = 0 → (F z).2.2.1 = 0 :=
    Eventually.of_forall (correctU B)
  have hv : ∀ᶠ z in 𝓝 (posn x), z.2.2.1 = 0 → 0 ≤ z.2.2.2 → 0 ≤ (F z).2.2.2 := by
    filter_upwards [near,square_near hp hs] with z h' hzs
    intro hu hv
    obtain ⟨y,_,_,ey'⟩ := h' ⟨hzs,hu.le,hv⟩
    rw [ey']
    exact (g y).2.property.2.2
  have hu : 0 ≤ (fderiv ℝ F (posn x) (uAxis k q)).2.2.1 := by
    have h0 := ray_nonneg h.1 (-(uCoord k q)) (-(uAxis k q))
      (by rw [eq]; simp [uCoord,posn,hx])
    have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (-uCoord k q) (F (posn x + t • (-uAxis k q))) := by
      filter_upwards [(ray_limit (-uAxis k q) (posn x)).eventually (near.and (square_near hp hs)),
        self_mem_nhdsWithin] with t h' ht'
      obtain ⟨y,_,_,ey'⟩ := h'.1 ⟨h'.2,
        by simpa [posn,hx,uAxis] using (le_of_lt ht' : 0 ≤ t),by simp [posn,hx,uAxis]⟩
      rw [neg_apply,neg_nonneg]
      change (F _).2.2.1 ≤ 0
      rw [ey']
      exact (g y).2.property.2.1
    have hpos := h0 hm
    simp only [map_neg,neg_apply,neg_neg] at hpos
    exact hpos
  have hd := certify h hx hg pi (quarter_unique hs) hz hu hv
  have ha := triangle_slide h.1 hp (radii_posn x) (h.fixed hg hx) hd a
  have hn := slide_nice h.1 eq (radii_posn x) a.val
  have c : Continuous (fun p : Quarter k q s => p.2.val) := by fun_prop
  apply ready_of_lift (slide F) hn ha.inj
    (slide_agree a h hx hg ht (quarterConvex r)
      ((squareAt c.continuousAt hx hr).mono fun y hy => ⟨hy,y.2.property.2⟩))
  apply slide_range a h.1 eq
  have hy : (slide F (a.val,posn x)).2.2 = (0,0) := by
    rw [slide_fixed eq (radii_posn x)]; exact hx
  filter_upwards [uSign a h hx hg hd hz,vSign a h hx hg hd (correctV B),
    squareAt hn.diff.continuousAt.snd.snd hy hr,
    continuousAt_snd.eventually (square_near hp hs)] with z h1 hv' h2 h3
  exact ⟨fun b => ⟨h2,h1.2.mpr b.2.1,hv'.mpr b.2.2⟩,
    fun b => ⟨h3,h1.2.mp b.2.1,hv'.mp b.2.2⟩⟩

theorem regularMotions : RegularMotions := by
  intro k q _ _ r s hr hs f g hf hg pf pf' pg pg' fn gn link a
  exact ⟨fun _ hx => halfReady hs hr hf pf pf' fn hx (sharedFoot hs hf hg link hx) a _,
    fun _ hx => quarterReady hs hr hg pg pg' gn hx a _⟩

end Finale
end JointTopology.Cancellation.StepCompare.RimAlignment

namespace JointTopology.Cancellation.StepCompare
universe u

theorem alignRim : alignRimType.{u} :=
  RimAlignment.alignOfRegular RimAlignment.regularMotions

end JointTopology.Cancellation.StepCompare
