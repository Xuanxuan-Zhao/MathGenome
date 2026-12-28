import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STraceLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Surgery
open HandleData Topology Set SmoothManifolds ModelData
open Filter hiding join
universe u
variable {d k q : ℕ} {L : Closed.{u} d}
attribute [local instance] Radial.sphereCompact Radial.ballCompact
open SurgeryData Radial
set_option maxHeartbeats 600000

/-- Thicken the sphere by its radius, then apply invariance of domain
in the positive dimension d+1. -/
theorem open_wide {r : ℝ} (dim : k + q = d + 1) (a : RimData.Wide k q r → L.X) (ha : IsEmbedding a) :
    IsOpen (a '' {z | ‖z.2.val‖ < r}) := by
  let e : V (d+1) ≃L[ℝ] V k × V q :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,dim])
  let t : (ℝ × ModelData.Euclidean d) ≃L[ℝ] V (d+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod, Nat.add_comm])
  let U := {x : V (d+1) | (e x).1 ≠ 0 ∧ ‖(e x).2‖ < r}
  have hu : IsOpen U := (isOpen_ne_fun e.continuous.fst continuous_const).inter
    (isOpen_lt e.continuous.snd.norm continuous_const)
  let f : U → RimData.Wide k q r := fun x =>
    (⟨normalizeV (e x.val).1, normalizeV_norm x.property.1⟩,⟨(e x.val).2,x.property.2.le⟩)
  have cf : Continuous f := by
    have ce := e.continuous.comp (continuous_subtype_val (p := fun x => x ∈ U))
    exact ((ce.fst.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property.1)).smul ce.fst
      |>.subtype_mk _).prodMk (ce.snd.subtype_mk _)
  have ca := ha.continuous.comp cf
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨c,_,hc⟩ := L.smooth.smoothStructure.property.1.1 (a p)
  let W := (a ∘ f) ⁻¹' c.source
  let D := Subtype.val '' W
  have hd : IsOpen D := hu.isOpenEmbedding_subtypeVal.isOpenMap W (c.open_source.preimage ca)
  let i : D → U := fun x => ⟨x.val, by obtain ⟨y,_,hy⟩ := x.property; rw [← hy]; exact y.property⟩
  have hi (x : D) : a (f (i x)) ∈ c.source := by
    obtain ⟨y,hy,h⟩ := x.property
    rw [show i x = y from Subtype.ext h.symm]
    exact hy
  let g : D → V (d+1) := fun x => t (‖(e x.val).1‖,(c (a (f (i x)))).val)
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have cg : Continuous g := t.continuous.comp
    (((e.continuous.comp continuous_subtype_val).fst.norm).prodMk
      (continuous_subtype_val.comp (c.continuousOn.comp_continuous (ca.comp ci) hi)))
  have ig : Function.Injective g := by
    intro x y h
    have he := t.injective h
    have hn : ‖(e x.val).1‖ = ‖(e y.val).1‖ := congrArg Prod.fst he
    have hf := ha.injective (c.injOn (hi x) (hi y) (Subtype.ext (congrArg Prod.snd he)))
    apply Subtype.ext
    apply e.injective
    refine Prod.ext ?_ (congrArg (fun z => z.2.val) hf)
    have h₁ : ‖(e x.val).1‖⁻¹ • (e x.val).1 = ‖(e y.val).1‖⁻¹ • (e y.val).1 :=
      congrArg (fun z => z.1.val) hf
    rw [← hn] at h₁
    exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.mpr (i x).property.1)) h₁
  have ho := (P202.InvarianceDomain.isOpenMap_injection d D hd g cg ig).isOpen_range
  let j : L.X → V (d+1) := fun x => t (1,(c x).val)
  have cj : ContinuousAt j (a p) := t.continuous.continuousAt.comp
    (continuousAt_const.prodMk (continuous_subtype_val.continuousAt.comp (c.continuousAt hc)))
  have hj : j (a p) ∈ range g := by
    let x := e.symm (p.1.val,p.2.val)
    have ex : e x = (p.1.val,p.2.val) := e.apply_symm_apply _
    have hx : x ∈ U := by
      change (e x).1 ≠ 0 ∧ ‖(e x).2‖ < r
      rw [ex]
      exact ⟨norm_ne_zero_iff.mp (by rw [show ‖p.1.val‖ = 1 from p.1.property]; norm_num),hp⟩
    have fx : f ⟨x,hx⟩ = p := by
      apply Prod.ext <;> apply Subtype.ext
      · exact (congrArg normalizeV (congrArg Prod.fst ex)).trans (normalizeV_unit p.1.property)
      · exact congrArg Prod.snd ex
    have hw : (⟨x,hx⟩ : U) ∈ W := by change a (f ⟨x,hx⟩) ∈ c.source; rwa [fx]
    refine ⟨⟨x,⟨_,hw,rfl⟩⟩,?_⟩
    change t (‖(e x).1‖,(c (a (f ⟨x,hx⟩))).val) = _
    rw [fx,ex]
    simp [j,p.1.property]
  filter_upwards [cj.preimage_mem_nhds (ho.mem_nhds hj), c.open_source.mem_nhds hc] with y hy hyc
  obtain ⟨x,hx⟩ := hy
  exact ⟨f (i x),(i x).property.2,c.injOn (hi x) hyc (Subtype.ext (congrArg Prod.snd (t.injective hx)))⟩

theorem open_foot (a : Framing L k q) :
    IsOpen (a.a '' {z | ‖z.2.val‖ < 1}) :=
  open_wide (L := L) a.dim a.a a.emb

open private join closedRel separated from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue

open TopologicalSpace

private theorem countableUnion {X : Type u} {Y : Type u} {Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [CompactSpace Y] [T2Space Z]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {i : X → Z} {j : Y → Z} (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hs' : Function.Surjective (Sum.elim i j)) : SecondCountableTopology Z := by
  let B (A : Type u) [TopologicalSpace A] [SecondCountableTopology A] :=
    insert (∅ : Set A) (countableBasis A)
  have basis {A : Type u} [TopologicalSpace A] [SecondCountableTopology A]
      (f : A → Z) (hf : IsEmbedding f) {z : Z} {U : Set Z} (hz : z ∈ U) (hU : IsOpen U) :
      ∃ s ∈ B A, z ∉ f '' sᶜ ∧ s ⊆ f ⁻¹' U := by
    by_cases h : z ∈ range f
    · obtain ⟨x,rfl⟩ := h
      obtain ⟨s,hs,hx,hu⟩ := (isBasis_countableBasis A).exists_subset_of_mem_open
        (show x ∈ f ⁻¹' U from hz) (hU.preimage hf.continuous)
      refine ⟨s,Or.inr hs,?_,hu⟩
      rintro ⟨y,hy,e⟩
      exact hy (hf.injective e ▸ hx)
    · exact ⟨∅,Or.inl rfl,fun ⟨x,_,e⟩ => h ⟨x,e⟩,empty_subset _⟩
  let g : Set X × Set Y → Set Z := fun p => (i '' p.1ᶜ ∪ j '' p.2ᶜ)ᶜ
  have hb : IsTopologicalBasis (g '' (B X ×ˢ B Y)) := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩
      change s ∈ B X at hs
      change t ∈ B Y at ht
      have os : IsOpen s := hs.elim (fun e => e.symm ▸ isOpen_empty) (isBasis_countableBasis X).isOpen
      have ot : IsOpen t := ht.elim (fun e => e.symm ▸ isOpen_empty) (isBasis_countableBasis Y).isOpen
      exact (((os.isClosed_compl.isCompact.image hi.continuous).isClosed).union
        (ot.isClosed_compl.isCompact.image hj.continuous).isClosed).isOpen_compl
    · intro z U hz hu
      obtain ⟨s,h,hs,ss⟩ := basis i hi hz hu
      obtain ⟨t,k,ht,st⟩ := basis j hj hz hu
      refine ⟨_,⟨(s,t),⟨h,k⟩,rfl⟩,fun e => e.elim hs ht,?_⟩
      intro y hy
      obtain ⟨x|x,rfl⟩ := hs' y
      · exact ss (by by_contra h; exact hy (Or.inl ⟨x,h,rfl⟩))
      · exact st (by by_contra h; exact hy (Or.inr ⟨x,h,rfl⟩))
  exact hb.secondCountableTopology ((((countable_countableBasis X).insert ∅).prod
    ((countable_countableBasis Y).insert ∅)).image g)

theorem joined {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] {a : Wall k q → X} (ha : IsEmbedding a) :
    Nonempty (Joined a) := by
  let e : ULift.{u} (Wall k q) ≃ₜ Wall k q := Homeomorph.ulift
  let b : ULift.{u} (Handle k q) ≃ₜ Handle k q := Homeomorph.ulift
  let f := a ∘ e
  let g := b.symm ∘ wall ∘ e
  have hf := ha.comp e.isEmbedding
  have cw : Continuous (@wall k q) := by unfold wall; fun_prop
  have cg := b.symm.continuous.comp (cw.comp e.continuous)
  have ig : Function.Injective g := by
    intro x y h
    have h' := b.symm.injective h
    apply e.injective
    exact Prod.ext (Subtype.ext (congrArg (fun z : Handle k q => z.1.val) h'))
      (congrArg (fun z : Handle k q => z.2) h')
  let s := join f g hf.injective ig
  let π := Quotient.mk s
  have hπ : IsQuotientMap π := isQuotientMap_quotient_mk'
  have hclosed : IsClosed {p : (X ⊕ ULift.{u} (Handle k q)) × (X ⊕ ULift.{u} (Handle k q)) | π p.1 = π p.2} := by
    convert closedRel f g hf.continuous cg using 1
    ext p
    exact Quotient.eq
  have sep := separated hπ hclosed
  let i := π ∘ Sum.inl
  let j := π ∘ Sum.inr
  have hi : IsEmbedding i := (hπ.continuous.comp continuous_inl |>.isClosedEmbedding
    (fun _ _ h => Quotient.exact h)).toIsEmbedding
  have hj : IsEmbedding j := (hπ.continuous.comp continuous_inr |>.isClosedEmbedding
    (fun _ _ h => Quotient.exact h)).toIsEmbedding
  have hs : Function.Surjective (Sum.elim i j) := by
    rw [show Sum.elim i j = π by funext x; cases x <;> rfl]
    exact hπ.surjective
  have hr := hj.comp b.symm.isEmbedding
  refine ⟨⟨Quotient s,inferInstance,sep,countableUnion hi hj hs,i,j ∘ b.symm,hi,hr,?_,?_⟩⟩
  · intro x p
    change π (.inl x) = π (.inr (b.symm p)) ↔ _
    rw [Quotient.eq]
    change (∃ z, f z = x ∧ g z = b.symm p) ↔ _
    constructor
    · rintro ⟨z,h,l⟩
      exact ⟨e z,h,b.symm.injective l⟩
    · rintro ⟨z,rfl,rfl⟩
      exact ⟨e.symm z,rfl,rfl⟩
  · have hc := hi.continuous.sumElim hr.continuous
    apply hc.isClosedMap.isQuotientMap hc
    intro z
    obtain ⟨x|y,rfl⟩ := hs z
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr (b y),rfl⟩

theorem topologicalTrace (a : Framing L k q) : Nonempty (Joined (topFoot a)) := by
  have := L.closed.1
  have := L.smooth.topologicalManifold.hausdorff
  have := L.smooth.topologicalManifold.secondCountable
  exact joined ((isEmbedding_prodMkLeft (1 : unitInterval)).comp a.emb)

namespace Joined
variable {a : Framing L k q} (P : Joined (topFoot a))

theorem distinct : Disjoint (range P.bottom) P.outgoing := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ (⟨y,h⟩|⟨y,h⟩)
  · exact one_ne_zero (congrArg Prod.snd (P.left.injective h))
  · obtain ⟨z,hz,_⟩ := (P.meet _ _).mp h.symm
    exact one_ne_zero (congrArg Prod.snd hz)

theorem topMeet (x : complement a) (y : Wall q k) :
    P.topKeep x = P.topInsert y ↔ ∃ z : Rim k q,
      x.val = a.a (rim z) ∧ y = rim z.swap := by
  rw [topKeep,topInsert,P.meet]
  constructor
  · rintro ⟨w,h,e⟩
    have e₁ : w.1.val = y.2.val := congrArg (fun p : Handle k q => p.1.val) e
    have e₂ : w.2.val = y.1.val := congrArg (fun p : Handle k q => p.2.val) e
    refine ⟨(w.1,y.1),?_,Prod.ext rfl (Subtype.ext e₁.symm)⟩
    exact (congrArg Prod.fst h).symm.trans (congrArg a.a (Prod.ext rfl (Subtype.ext e₂)))
  · rintro ⟨z,h,rfl⟩
    exact ⟨rim z,Prod.ext h.symm rfl,rfl⟩

theorem endTopology : IsEmbedding P.keep ∧ IsEmbedding P.insert ∧
    IsQuotientMap (Sum.elim P.keep P.insert) := by
  have := L.closed.1
  have := P.sep
  have c : CompactSpace (complement a) :=
    isCompact_iff_compactSpace.mp (open_foot a).isClosed_compl.isCompact
  have hk : IsEmbedding P.keep := by
    have h := P.left.comp ((isEmbedding_prodMkLeft (1 : unitInterval)).comp
      (IsEmbedding.subtypeVal (p := fun x => x ∈ complement a)))
    exact .of_comp (h.continuous.subtype_mk _) continuous_subtype_val h
  have hh : IsEmbedding P.insert := by
    have h : Continuous (@free k q) := by unfold free wall; fun_prop
    refine ((P.right.continuous.comp h).subtype_mk (fun x => Or.inr
      (mem_range_self (f := P.topInsert) x)) |>.isClosedEmbedding ?_).toIsEmbedding
    intro x y he
    have e : free x = free y := P.right.injective (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext (congrArg (fun p : Handle k q => p.2.val) e))
      (congrArg (fun p : Handle k q => p.1) e)
  have hc := hk.continuous.sumElim hh.continuous
  refine ⟨hk,hh,hc.isClosedMap.isQuotientMap hc ?_⟩
  rintro ⟨_,⟨x,rfl⟩|⟨y,rfl⟩⟩
  · exact ⟨.inl x,rfl⟩
  · exact ⟨.inr y,rfl⟩

end Joined

open Corners
open scoped ContDiff
open private move low slide diff_move sum_move control small inv_move cont_move oldGraph
  from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2

/-- Reentrant rounding preserving the signed longitudinal coordinate,
including the exact correspondence between the two boundary graphs. -/
theorem seamRounding {s r : ℝ} (hs : 0 < s) (hr : s < r) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ angle r ⊆ rounded b r ∧
      ∃ f : angle r ≃ₜ rounded b r,
        (∀ p, p.val ∉ square s → (f p).val = p.val) ∧
        ∀ p, (f p).val.1 - (f p).val.2 = p.val.1 - p.val.2 ∧
          ((f p).val.1 + (f p).val.2 = b (p.val.1 - p.val.2) ↔
            p.val.1 + p.val.2 = -|p.val.1 - p.val.2|) := by
  obtain ⟨φ,hφ,_,h,_,_⟩ := DRound.exists_rounding (s/4) (by linarith)
  let a := fun w : ℝ => -|w|
  let b := fun w => -φ w
  let c := fun w => a w + s/2
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := hφ.continuous.neg
  have cc : Continuous c := ca.add continuous_const
  have ha : ∀ w, a w < c w := fun w => lt_add_of_pos_right _ (by positivity)
  have le (w) : b w ≤ a w := neg_le_neg (h w).1
  have hb : ∀ w, b w < c w := fun w => (le w).trans_lt (ha w)
  have sm : small s c a b := by
    intro w
    obtain ⟨hl,hu,_,ht⟩ := h w
    rcases lt_or_ge |w| (s/4) with hw|hw
    · exact Or.inr ⟨hw,by unfold a; linarith,by unfold b; linarith,
        by unfold c a; linarith [abs_nonneg w]⟩
    · exact Or.inl (congrArg Neg.neg (ht hw).symm)
  have rev : small s c b a := by
    intro w
    rcases sm w with e | ⟨l,u,v,m⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨l,v,u,m⟩
  let H : Plane ≃ₜ Plane :=
    ⟨⟨move c a b,move c b a,inv_move ha hb,inv_move hb ha⟩,
      cont_move cc ca cb ha,cont_move cc cb ca hb⟩
  have eq : angle r = rounded a r := oldGraph false r
  have he : angle r = H ⁻¹' rounded b r := by
    rw [eq]
    ext p
    refine ⟨fun hp => (control hr ha hb sm p hp).1, fun hp => ?_⟩
    have hh := (control hr hb ha rev (H p) hp).1
    simpa using (show H.symm (H p) ∈ rounded a r from hh)
  refine ⟨b,hφ.neg,?_,H.sets he,fun p hp =>
    ((control hr ha hb sm p.val (eq ▸ p.property)).2 hp).1,?_⟩
  · rw [eq]
    exact fun p hp => ⟨hp.1,(le _).trans hp.2⟩
  · intro p
    refine ⟨diff_move c a b p.val,?_⟩
    have edge {x y : ℝ} (hx : x < y) (z : ℝ) : slide y x z x = z := by
      rw [low _ _ hx.le,div_mul_cancel₀ _ (sub_pos.mpr hx).ne',sub_sub_cancel]
    change (move c a b p.val).1 + (move c a b p.val).2 = _ ↔ _
    constructor
    · intro hsum
      have e := sum_move c b a (move c a b p.val)
      rw [inv_move ha hb,diff_move,hsum,edge (hb _)] at e
      exact e
    · intro hsum
      rw [sum_move,hsum]
      exact edge (ha _) _

open RimData

/-- A uniform open thickening of the whole foot with the original
disk coordinate detecting exactly the two sides of the cut. -/
theorem wideFoot (a : Framing L k q) :
    ∃ r : ℝ, ∃ h : 1 < r, ∃ b : Wide k q r → L.X, Full L b ∧
      (∀ p, b (includeWall h p) = a.a p) ∧
      IsOpen (b '' {p | ‖p.2.val‖ < r}) ∧
      ∀ p, (b p ∈ complement a ↔ 1 ≤ ‖p.2.val‖) ∧
        (b p ∈ range a.a ↔ ‖p.2.val‖ ≤ 1) := by
  have ext : ∃ r : ℝ, ∃ h : 1 < r, ∃ b : Wide k q r → L.X,
      Full L b ∧ ∀ p, b (includeWall h p) = a.a p := by
    cases q with
    | succ m => exact extend (Nat.succ_pos _) a
    | zero =>
      let f : Wide k 0 2 → Wall k 0 := fun p =>
        (p.1,⟨p.2.val,by rw [Subsingleton.elim p.2.val 0]; simp⟩)
      have cf : Continuous f := by unfold f; fun_prop
      have hf : Function.Injective f := by
        intro x y e
        exact Prod.ext (congrArg (fun p : Wall k 0 => p.1) e) (Subsingleton.elim _ _)
      refine ⟨2,by norm_num,a.a ∘ f,⟨a.emb.comp (cf.isClosedEmbedding hf).toIsEmbedding,?_⟩,fun _ => rfl⟩
      intro z n s g x hx
      exact a.smooth (f z) n s (f ∘ g) x (congrArg f hx)
  obtain ⟨r,h,b,hb,he⟩ := ext
  refine ⟨r,h,b,hb,he,open_wide (L := L) a.dim b hb.1,?_⟩
  intro p
  have eq (z : Wall k q) (hz : a.a z = b p) : includeWall h z = p :=
    hb.1.injective ((he z).trans hz)
  constructor
  · constructor
    · intro hp
      by_contra! hl
      exact hp ⟨(p.1,⟨p.2.val,hl.le⟩),hl,(he _).symm⟩
    · rintro hp ⟨z,hz,hzp⟩
      rw [← eq z hzp] at hp
      exact not_lt.mpr hp hz
  · constructor
    · rintro ⟨z,hz⟩
      rw [← eq z hz]
      exact z.2.property
    · intro hp
      exact ⟨(p.1,⟨p.2.val,hp⟩),(he _).symm⟩


/-- Common pasting step for the signed band and the reentrant square.
The closed halves A and B cover D. The last two conditions ensure
that the open patches include the other representative of every
identification they encounter. -/
theorem Joined.patch {X : Type u} [TopologicalSpace X] {a : Wall k q → X}
    (P : Joined a) {A B D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] (l : A → D) (r : B → D)
    (cl : IsClosedEmbedding l) (cr : IsClosedEmbedding r)
    (cover : ∀ z, z ∈ range l ∨ z ∈ range r)
    (i : A → X) (j : B → Handle k q) (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (same : ∀ x y, l x = r y → P.old (i x) = P.block (j y))
    (sl : ∀ x z, i x = a z → ∃ y, l x = r y ∧ j y = wall z)
    (sr : ∀ y z, j y = wall z → ∃ x, l x = r y ∧ i x = a z) :
    ∃ f : D → P.Z, IsOpenEmbedding f ∧
      (∀ x, f (l x) = P.old (i x)) ∧ ∀ y, f (r y) = P.block (j y) := by
  classical
  have ex (z : D) : ∃ w : P.Z, (∀ x, l x = z → w = P.old (i x)) ∧
      (∀ y, r y = z → w = P.block (j y)) := by
    rcases cover z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨_,fun x' h => by rw [cl.injective h],fun y h => same x y h.symm⟩
    · exact ⟨P.block (j y),fun x h => (same x y h).symm,fun y' h => by rw [cr.injective h]⟩
  choose f hf using ex
  have fl (x) := (hf (l x)).1 x rfl
  have fr (y) := (hf (r y)).2 y rfl
  have left {z x} (e : f z = P.old x) : ∃ p, l p = z ∧ i p = x := by
    rcases cover z with ⟨p,rfl⟩|⟨p,rfl⟩
    · exact ⟨p,rfl,P.left.injective ((fl p).symm.trans e)⟩
    obtain ⟨w,rfl,h⟩ := (P.meet _ _).mp (e.symm.trans (fr p))
    exact sr p w h.symm
  have right {z y} (e : f z = P.block y) : ∃ p, r p = z ∧ j p = y := by
    rcases cover z with ⟨p,rfl⟩|⟨p,rfl⟩
    · obtain ⟨w,h,rfl⟩ := (P.meet _ _).mp ((fl p).symm.trans e)
      obtain ⟨t,ht,et⟩ := sl p w h.symm
      exact ⟨t,ht.symm,et⟩
    exact ⟨p,rfl,P.right.injective ((fr p).symm.trans e)⟩
  refine ⟨f,.of_continuous_injective_isOpenMap ?_ ?_ ?_,fl,fr⟩
  · apply continuous_iff_isClosed.mpr
    intro s hs
    have h : f ⁻¹' s = l '' ((P.old ∘ i) ⁻¹' s) ∪ r '' ((P.block ∘ j) ⁻¹' s) := by
      ext z
      constructor
      · intro hz
        rcases cover z with ⟨x,rfl⟩|⟨y,rfl⟩
        · exact Or.inl ⟨x,show P.old (i x) ∈ s from fl x ▸ (show f (l x) ∈ s from hz),rfl⟩
        · exact Or.inr ⟨y,show P.block (j y) ∈ s from fr y ▸ (show f (r y) ∈ s from hz),rfl⟩
      · rintro (⟨x,hx,rfl⟩|⟨y,hy,rfl⟩)
        · rw [mem_preimage,fl]; exact hx
        · rw [mem_preimage,fr]; exact hy
    rw [h]
    exact (cl.isClosedMap _ (hs.preimage (P.left.continuous.comp hi.continuous))).union
      (cr.isClosedMap _ (hs.preimage (P.right.continuous.comp hj.continuous)))
  · intro x y h
    rcases cover y with ⟨p,rfl⟩|⟨p,rfl⟩
    · obtain ⟨q,rfl,e⟩ := left (h.trans (fl p))
      exact congrArg l (hi.injective e)
    · obtain ⟨q,rfl,e⟩ := right (h.trans (fr p))
      exact congrArg r (hj.injective e)
  · intro s hs
    rw [← P.quotient.isCoinducing.isOpen_preimage,isOpen_sum_iff]
    change IsOpen (P.old ⁻¹' (f '' s)) ∧ IsOpen (P.block ⁻¹' (f '' s))
    have hl : P.old ⁻¹' (f '' s) = i '' (l ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨z,hz,e⟩
        obtain ⟨p,rfl,rfl⟩ := left e
        exact ⟨p,hz,rfl⟩
      · rintro ⟨p,hp,rfl⟩
        exact ⟨_,hp,fl p⟩
    have hr : P.block ⁻¹' (f '' s) = j '' (r ⁻¹' s) := by
      ext y
      constructor
      · rintro ⟨z,hz,e⟩
        obtain ⟨p,rfl,rfl⟩ := right e
        exact ⟨p,hz,rfl⟩
      · rintro ⟨p,hp,rfl⟩
        exact ⟨_,hp,fr p⟩
    rw [hl,hr]
    exact ⟨hi.isOpenMap _ (hs.preimage cl.continuous),hj.isOpenMap _ (hs.preimage cr.continuous)⟩


namespace TraceCharts
open HandleData
variable {r R : ℝ}

private lemma openInverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (cf : Continuous f) {U : Set Y} (ho : IsOpen U)
    (h : ∀ x, f x ∈ U) (g : U → X) (cg : Continuous g)
    (left : ∀ x, g ⟨f x,h x⟩ = x) (right : ∀ y, f (g y) = y.val) :
    IsOpenEmbedding f := by
  let i : X → U := fun x => ⟨f x,h x⟩
  have ei : IsEmbedding i := .of_leftInverse (g := i) (f := g) left cg (cf.subtype_mk _)
  exact ho.isOpenEmbedding_subtypeVal.comp
    (ei.isOpenEmbedding_of_surjective (fun y => ⟨g y,Subtype.ext (right y)⟩))

variable {T : Set ℝ}
lemma norm_polar (bd : ∀ t ∈ T, 0 < 1 - t ∧ 1 - t ≤ R)
    (p : HandleData.Sphere k × T) :
    ‖(polar bd p).val‖ = 1 - p.2.val := by
  simp [polar,norm_smul,p.1.property,abs_of_pos (bd _ p.2.property).1]

lemma polar_open (bd : ∀ t ∈ T, 0 < 1 - t ∧ 1 - t ≤ R)
    (ho : IsOpen {x : Ball k R | 1 - ‖x.val‖ ∈ T}) :
    IsOpenEmbedding (polar (k := k) bd) := by
  let U := {x : Ball k R | 1 - ‖x.val‖ ∈ T}
  have nz (x : U) : x.val.val ≠ 0 := by
    have h := (bd _ x.property).1
    rw [sub_sub_cancel] at h
    exact norm_pos_iff.mp h
  let g : U → HandleData.Sphere k × T := fun x =>
    (⟨normalizeV x.val.val,normalizeV_norm (nz x)⟩,⟨_,x.property⟩)
  have cv : Continuous (fun x : U => x.val.val) := continuous_subtype_val.comp continuous_subtype_val
  have cg : Continuous g := ((cv.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nz x))).smul cv
    |>.subtype_mk _).prodMk ((continuous_const.sub cv.norm).subtype_mk _)
  have h (p : HandleData.Sphere k × T) : polar bd p ∈ U := by
    change 1 - ‖_‖ ∈ T
    rw [norm_polar,sub_sub_cancel]
    exact p.2.property
  refine openInverse (by unfold polar; fun_prop) ho h g cg ?_ ?_
  · intro p
    apply Prod.ext <;> apply Subtype.ext
    · change ‖(polar bd p).val‖⁻¹ • (polar bd p).val = p.1.val
      rw [norm_polar]
      exact inv_smul_smul₀ (bd _ p.2.property).1.ne' _
    · exact (congrArg (1 - ·) (norm_polar bd p)).trans (sub_sub_cancel _ _)
  · intro x
    apply Subtype.ext
    change (1 - (1 - ‖x.val.val‖)) • normalizeV x.val.val = _
    rw [sub_sub_cancel,normalizeV,smul_inv_smul₀ (norm_ne_zero_iff.mpr (nz x))]

lemma halfOpen (hr : r < 1) :
    IsOpenEmbedding (polar (k := k) (halfBound hr)) := by
  apply polar_open
  have h (x : Ball k 1) : 0 ≤ 1 - ‖x.val‖ := sub_nonneg.mpr x.property
  simp only [Half,mem_Ico,h,true_and]
  exact isOpen_lt (continuous_const.sub continuous_subtype_val.norm) continuous_const

lemma bothOpen (hr : r < 1) (hR : 1 + r < R) :
    IsOpenEmbedding (polar (k := k) (bothBound hr hR)) :=
  polar_open _ (isOpen_Ioo.preimage (continuous_const.sub continuous_subtype_val.norm))

lemma heightOpen (hr : r < 1) : IsOpenEmbedding (height hr) := by
  let U := {x : unitInterval | 1 - x.val < r}
  have ho : IsOpen U := isOpen_lt (continuous_const.sub continuous_subtype_val) continuous_const
  let g : U → Half r := fun x => ⟨_,sub_nonneg.mpr x.val.property.2,x.property⟩
  refine openInverse (by unfold height; fun_prop) ho ?_ g (by unfold g; fun_prop)
    (fun x => Subtype.ext (sub_sub_cancel _ _)) (fun x => Subtype.ext (sub_sub_cancel _ _))
  intro t
  change 1 - (1 - t.val) < r
  rw [sub_sub_cancel]; exact t.property.2

private lemma openWithin {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : Y → Z} {f : X → Y} (hg : IsEmbedding g)
    (hf : IsOpenEmbedding f) {s : Set Y} (ho : IsOpen (g '' s)) (hs : range f ⊆ s) :
    IsOpenEmbedding (g ∘ f) := by
  refine ⟨hg.comp hf.isEmbedding,?_⟩
  obtain ⟨U,hU,e⟩ := hg.isInducing.isOpen_iff.mp hf.isOpen_range
  rw [range_comp,← inter_eq_self_of_subset_left hs,← e,image_preimage_inter]
  exact hU.inter ho

lemma leftOpen (hr : r < 1) (hR : 1+r < R) {b : Wide k q R → L.X}
    (hb : IsEmbedding b) (ho : IsOpen (b '' {p | ‖p.2.val‖ < R})) :
    IsOpenEmbedding (left (L := L) hr hR b) := by
  have h := openWithin hb (IsOpenEmbedding.id.prodMap (bothOpen hr hR)) ho (by
    rintro _ ⟨p,rfl⟩
    change ‖(polar (bothBound hr hR) p.2).val‖ < R
    rw [norm_polar]
    linarith [p.2.2.property.1])
  exact (h.prodMap (heightOpen hr)).comp leftSplit.isOpenEmbedding

lemma rightOpen (hr : r < 1) : IsOpenEmbedding (right (k := k) (q := q) hr) :=
  ((halfOpen hr).prodMap (halfOpen hr)).comp rightSplit.isOpenEmbedding

lemma rightNorm (hr : r < 1) (p : Rim k q × quadrant r) :
    ‖(right hr p).1.val‖ = 1 + p.2.val.1 ∧ ‖(right hr p).2.val‖ = 1 - p.2.val.2 :=
  ⟨(norm_polar (halfBound hr) (rightSplit p).1).trans (sub_neg_eq_add _ _),norm_polar (halfBound hr) (rightSplit p).2⟩

lemma leftNorm (hr : r < 1) (hR : 1+r < R) (p : Rim k q × leftHalf r) :
    ‖(stripPoint hr hR p).2.val‖ = 1 - p.2.val.2 := norm_polar (bothBound hr hR) (leftSplit p).1.2

lemma ilClosed : IsClosedEmbedding (il (r := r)) := by
  refine ⟨.of_comp (by unfold il; fun_prop) continuous_subtype_val
    (IsEmbedding.subtypeVal (p := fun p => p ∈ leftHalf r)),?_⟩
  have e : range (il (r := r)) = {p : angle r | 0 ≤ p.val.1} :=
    Set.ext fun p => ⟨by rintro ⟨x,rfl⟩; exact x.property.2,
      fun h => ⟨⟨p.val,p.property.1,h⟩,rfl⟩⟩
  rw [e]
  exact isClosed_le continuous_const continuous_subtype_val.fst

lemma irClosed : IsClosedEmbedding (ir (r := r)) := by
  refine ⟨.of_comp (by unfold ir; fun_prop) continuous_subtype_val
    (IsEmbedding.subtypeVal (p := fun p => p ∈ quadrant r)),?_⟩
  have e : range (ir (r := r)) = {p : angle r | p.val.1 ≤ 0 ∧ 0 ≤ p.val.2} :=
    Set.ext fun p => ⟨by rintro ⟨x,rfl⟩; exact x.property.2,
      fun h => ⟨⟨p.val,p.property.1,h⟩,rfl⟩⟩
  rw [e]
  exact (isClosed_le continuous_subtype_val.fst continuous_const).inter
    (isClosed_le continuous_const continuous_subtype_val.snd)

lemma splitAngle (p : Rim k q × angle r) :
    p ∈ range (Prod.map id il) ∨ p ∈ range (Prod.map id ir) := by
  rcases p.2.property.2 with h|h
  · exact Or.inl ⟨(p.1,⟨p.2.val,p.2.property.1,h⟩),rfl⟩
  rcases le_total p.2.val.1 0 with g|g
  · exact Or.inr ⟨(p.1,⟨p.2.val,p.2.property.1,g,h⟩),rfl⟩
  exact Or.inl ⟨(p.1,⟨p.2.val,p.2.property.1,g⟩),rfl⟩

lemma rightZero (hr : r < 1) (p : Rim k q × quadrant r) (h : p.2.val.1 = 0) :
    right hr p = wall (toWall hr p) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change (1 - -p.2.val.1) • p.1.1.val = p.1.1.val
  simp [h]

lemma rightWall (hr : r < 1) (p : Rim k q × quadrant r) :
    right hr p ∈ range wall ↔ p.2.val.1 = 0 := by
  constructor
  · rintro ⟨w,hw⟩
    have h := (rightNorm hr p).1
    rw [← hw, show ‖(wall w).1.val‖ = 1 from w.1.property] at h
    linarith
  · exact fun h => ⟨_,(rightZero hr p h).symm⟩

lemma rightFree (hr : r < 1) (p : Rim k q × quadrant r) :
    right hr p ∈ freeFace k q ↔ p.2.val.2 = 0 := by
  change ‖(right hr p).2.val‖ = 1 ↔ _
  rw [(rightNorm hr p).2]
  constructor <;> intro h <;> linarith

lemma rightCenter (hr : r < 1) (p : Rim k q × quadrant r) (h : p.2.val = (0,0)) :
    right hr p = wall (rim p.1) := by
  rw [rightZero hr p (congrArg Prod.fst h)]
  apply congrArg wall
  refine Prod.ext rfl (Subtype.ext ?_)
  change (1 - p.2.val.2) • p.1.2.val = p.1.2.val
  simp [h]

variable {a : Framing L k q} (P : Joined (topFoot a))

lemma leftLevel (hr : r < 1) (hR : 1+r < R) (b : Wide k q R → L.X)
    (x : Rim k q × leftHalf r) :
    (left (L := L) hr hR b x).2 = 1 ↔ x.2.val.1 = 0 := by
  rw [Subtype.ext_iff]
  change 1 - x.2.val.1 = 1 ↔ _
  constructor <;> intro h <;> linarith

theorem corner : Nonempty (Corner P) := by
  obtain ⟨R,h,b,hb,he,ho,hs⟩ := wideFoot a
  obtain ⟨r,hp,hl⟩ := exists_between (show 0 < min (1:ℝ) (R-1) from
    lt_min one_pos (sub_pos.mpr h))
  have hr := (lt_min_iff.mp hl).1
  have hR : 1+r < R := by linarith [(lt_min_iff.mp hl).2]
  let i := left (L := L) hr hR b
  let j := right (k := k) (q := q) hr
  have agree (x : Rim k q × leftHalf r) (y : Rim k q × quadrant r)
      (e : Prod.map id il x = Prod.map id ir y) :
      i x = topFoot a (toWall hr y) ∧ j y = wall (toWall hr y) := by
    have e₁ : x.1 = y.1 := congrArg Prod.fst e
    have e₂ : x.2.val = y.2.val := congrArg (fun z => z.2.val) e
    have x0 : x.2.val.1 = 0 := le_antisymm
      ((congrArg Prod.fst e₂).le.trans y.2.property.2.1) x.2.property.2
    have y0 := (congrArg Prod.fst e₂).symm.trans x0
    refine ⟨Prod.ext ?_ ((leftLevel (L := L) hr hR b x).mpr x0),rightZero hr y y0⟩
    change b (stripPoint hr hR x) = a.a (toWall hr y)
    rw [← he]
    apply congrArg b
    refine Prod.ext (congrArg (fun z : Rim k q => z.1) e₁) (Subtype.ext ?_)
    change (1 - x.2.val.2) • x.1.2.val = (1 - y.2.val.2) • y.1.2.val
    rw [e₁,e₂]
  have pe := P.patch (Prod.map id il) (Prod.map id ir)
    (IsClosedEmbedding.id.prodMap ilClosed) (IsClosedEmbedding.id.prodMap irClosed)
    splitAngle i j (leftOpen (L := L) hr hR hb.1 ho) (rightOpen hr)
  have same : ∀ x y, Prod.map id il x = Prod.map id ir y → P.old (i x) = P.block (j y) :=
    fun x y e => (P.meet _ _).mpr ⟨_,(agree x y e).1.symm,(agree x y e).2.symm⟩
  have sl (x) (z : Wall k q) (e : i x = topFoot a z) :
      ∃ y, Prod.map id il x = Prod.map id ir y ∧ j y = wall z := by
    have hx := (leftLevel (L := L) hr hR b x).mp (congrArg Prod.snd e)
    have hv := (hs (stripPoint hr hR x)).2.mp ⟨z,(congrArg Prod.fst e).symm⟩
    rw [leftNorm] at hv
    let y : Rim k q × quadrant r := (x.1,⟨x.2.val,x.2.property.1,hx.le,by linarith⟩)
    have ag := agree x y rfl
    have eq : toWall hr y = z := a.emb.injective (congrArg Prod.fst (ag.1.symm.trans e))
    exact ⟨y,rfl,ag.2.trans (congrArg wall eq)⟩
  have sr (y) (z : Wall k q) (e : j y = wall z) :
      ∃ x, Prod.map id il x = Prod.map id ir y ∧ i x = topFoot a z := by
    have hy := (rightWall hr y).mp ⟨_,e.symm⟩
    let x : Rim k q × leftHalf r := (y.1,⟨y.2.val,y.2.property.1,hy.ge⟩)
    have ag := agree x y rfl
    have hw := ag.2.symm.trans e
    have eq : toWall hr y = z := Prod.ext
      (Subtype.ext (congrArg (fun z : Handle k q => z.1.val) hw))
      (congrArg (fun z : Handle k q => z.2) hw)
    exact ⟨x,rfl,ag.1.trans (congrArg _ eq)⟩
  obtain ⟨f,hf,fl,fr⟩ := pe same sl sr
  exact ⟨⟨R,r,h,hp,hr,hR,b,hb,he,ho,hs,f,hf,fl,fr⟩⟩

theorem oldEnd (x : L.X × unitInterval) :
    P.old x ∈ P.outgoing ↔ x.2 = 1 ∧ x.1 ∈ complement a := by
  constructor
  · rintro (⟨y,h⟩|⟨y,h⟩)
    · rw [← P.left.injective h]
      exact ⟨rfl,y.property⟩
    · obtain ⟨w,rfl,e⟩ := (P.meet _ _).mp h.symm
      refine ⟨rfl,?_⟩
      rintro ⟨z,hz,h⟩
      have eq : z = w := a.emb.injective h
      subst z
      have ey := congrArg (fun p : Handle k q => p.2.val) e
      change ‖(wall w).2.val‖ < 1 at hz
      rw [ey,show ‖(free y).2.val‖ = 1 from y.1.property] at hz
      exact lt_irrefl _ hz
  · rintro ⟨ht,h⟩
    exact Or.inl ⟨⟨x.1,h⟩,congrArg P.old (Prod.ext rfl ht.symm)⟩

theorem blockEnd (p : Handle k q) :
    P.block p ∈ P.outgoing ↔ p ∈ freeFace k q := by
  constructor
  · rintro (⟨y,h⟩|⟨y,h⟩)
    · obtain ⟨z,hz,rfl⟩ := (P.meet _ _).mp h
      exact le_antisymm z.2.property (le_of_not_gt fun hlt =>
        y.property ⟨z,hlt,congrArg Prod.fst hz⟩)
    · rw [← P.right.injective h]
      exact y.1.property
  · intro hp
    exact Or.inr ⟨(⟨p.2.val,hp⟩,p.1),rfl⟩

namespace Corner
variable {P} (C : Corner P)

theorem oldEnd_iff (x : Rim k q × leftHalf C.r) :
    C.j (x.1,il x.2) ∈ P.outgoing ↔ x.2.val.1 = 0 ∧ x.2.val.2 ≤ 0 := by
  rw [C.old,oldEnd,leftLevel (L := L)]
  change _ ∧ C.b (stripPoint C.small C.bound x) ∈ complement a ↔ _
  rw [(C.sides _).1,leftNorm]
  exact and_congr_right fun _ => by constructor <;> intro h <;> linarith

theorem end_iff (p : Rim k q × angle C.r) :
    C.j p ∈ P.outgoing ↔ p.2.val.1 + p.2.val.2 = -|p.2.val.1 - p.2.val.2| := by
  rcases splitAngle p with ⟨x,rfl⟩|⟨y,rfl⟩
  · change C.j (x.1,il x.2) ∈ P.outgoing ↔ x.2.val.1 + x.2.val.2 = -|x.2.val.1 - x.2.val.2|
    rw [C.oldEnd_iff]
    have hx := x.2.property.2
    rcases le_total 0 (x.2.val.1 - x.2.val.2) with h|h
    · rw [abs_of_nonneg h]; constructor <;> intro e <;> (try constructor) <;> linarith
    · rw [abs_of_nonpos h]; constructor <;> intro e <;> (try constructor) <;> linarith
  · change C.j (y.1,ir y.2) ∈ P.outgoing ↔ y.2.val.1 + y.2.val.2 = -|y.2.val.1 - y.2.val.2|
    rw [C.block,blockEnd,rightFree,abs_of_nonpos (sub_nonpos.mpr
      (y.2.property.2.1.trans y.2.property.2.2))]
    constructor <;> intro e <;> linarith

theorem bottom_away : Disjoint (range P.bottom) (range C.j) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨p,h⟩
  rcases splitAngle p with ⟨y,rfl⟩|⟨y,rfl⟩
  · have e := P.left.injective ((C.old y).symm.trans h)
    have z : 1 - y.2.val.1 = 0 := congrArg (fun w : L.X × unitInterval => w.2.val) e
    linarith [(abs_lt.mp y.2.property.1.1).2,C.small]
  · obtain ⟨z,hz,_⟩ := (P.meet _ _).mp (h.symm.trans (C.block y))
    exact one_ne_zero (congrArg Prod.snd hz)

theorem block_ne (p : Handle k q) (h : P.block p ∈ range C.j) :
    p.1.val ≠ 0 ∧ p.2.val ≠ 0 := by
  obtain ⟨z,e⟩ := h
  rcases splitAngle z with ⟨x,rfl⟩|⟨y,rfl⟩
  · obtain ⟨w,hw,rfl⟩ := (P.meet _ _).mp ((C.old x).symm.trans e)
    have eq := C.full.1.injective ((C.agrees w).trans (congrArg Prod.fst hw))
    have hn : ‖w.2.val‖ = 1 - x.2.val.2 :=
      (congrArg (fun v : Wide k q C.R => ‖v.2.val‖) eq).trans (leftNorm C.small C.bound x)
    exact ⟨norm_pos_iff.mp (show 0 < ‖w.1.val‖ by rw [w.1.property]; norm_num),
      norm_pos_iff.mp (show 0 < ‖w.2.val‖ by linarith [C.small,(abs_lt.mp x.2.property.1.2).2])⟩
  · rw [← P.right.injective ((C.block y).symm.trans e)]
    obtain ⟨h₁,h₂⟩ := rightNorm C.small y
    exact ⟨norm_pos_iff.mp (by linarith [C.small,(abs_lt.mp y.2.property.1.1).1]),
      norm_pos_iff.mp (by linarith [C.small,(abs_lt.mp y.2.property.1.2).2])⟩
end Corner

lemma plusClosed : IsClosedEmbedding (plus (r := r)) := by
  refine ⟨.of_comp (by unfold plus; fun_prop) continuous_subtype_val
    (IsEmbedding.subtypeVal (p := fun t => t ∈ Half r)),?_⟩
  have e : range (plus (r := r)) = {t : Both r | 0 ≤ t.val} :=
    Set.ext fun t => ⟨by rintro ⟨x,rfl⟩; exact x.property.1,
      fun h => ⟨⟨t.val,h,t.property.2⟩,rfl⟩⟩
  rw [e]
  exact isClosed_le continuous_const continuous_subtype_val

lemma minusClosed : IsClosedEmbedding (minus (r := r)) := by
  let n : Both r ≃ₜ Both r :=
    { toFun := fun x => ⟨-x.val,neg_lt_neg x.property.2,by linarith [x.property.1]⟩
      invFun := fun x => ⟨-x.val,neg_lt_neg x.property.2,by linarith [x.property.1]⟩
      left_inv := fun _ => Subtype.ext (neg_neg _)
      right_inv := fun _ => Subtype.ext (neg_neg _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact n.isClosedEmbedding.comp plusClosed

variable {U : Set (Wall k q)}

lemma cylinderBandOpen (a : Framing L k q) (hr : r < 1) (ho : IsOpen U)
    (hu : U ⊆ {z | ‖z.2.val‖ < 1}) :
    IsOpenEmbedding (cylinderBand (U := U) a hr) :=
  (openWithin a.emb ho.isOpenEmbedding_subtypeVal (open_foot a)
    (by rintro _ ⟨p,rfl⟩; exact hu p.property)).prodMap (heightOpen hr)

lemma diskBandOpen (hr : r < 1) (ho : IsOpen U) : IsOpenEmbedding (diskBand (U := U) hr) := by
  let e : Wall k q × Half r ≃ₜ (HandleData.Sphere k × Half r) × Disk q :=
    { toFun := fun p => ((p.1.1,p.2),p.1.2)
      invFun := fun p => ((p.1.1,p.2),p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ((halfOpen hr).prodMap IsOpenEmbedding.id).comp
    (e.isOpenEmbedding.comp (ho.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id))

lemma bandBase (a : Framing L k q) (hr : r < 1) (p : U × Half r) (h : p.2.val = 0) :
    cylinderBand a hr p = topFoot a p.1.val ∧ diskBand hr p = wall p.1.val := by
  refine ⟨Prod.ext rfl (Subtype.ext (by change 1 - p.2.val = 1; simp [h])),
    Prod.ext (Subtype.ext ?_) rfl⟩
  change (1 - p.2.val) • p.1.val.1.val = p.1.val.1.val
  simp [h]

lemma bandPatch (hr : r < 1) (ho : IsOpen U) (hu : U ⊆ {z | ‖z.2.val‖ < 1}) :
    ∃ f : Band U r → P.Z, IsOpenEmbedding f ∧
      (∀ p : U × Half r, f (p.1,plus p.2) = P.old (cylinderBand a hr p)) ∧
      ∀ p : U × Half r, f (p.1,minus p.2) = P.block (diskBand hr p) := by
  apply P.patch (Prod.map id plus) (Prod.map id minus)
    (IsClosedEmbedding.id.prodMap plusClosed) (IsClosedEmbedding.id.prodMap minusClosed)
    _ _ _ (cylinderBandOpen a hr ho hu) (diskBandOpen hr ho)
  · intro x y h
    have h1 : x.1 = y.1 := congrArg (fun z : Band U r => z.1) h
    have h2 : x.2.val = -y.2.val := congrArg (fun z => z.2.val) h
    rw [(bandBase a hr x (by linarith [x.2.property.1,y.2.property.1])).1,
      (bandBase a hr y (by linarith [x.2.property.1,y.2.property.1])).2,h1]
    exact (P.meet _ _).mpr ⟨_,rfl,rfl⟩
  · intro x z e
    have hz : 1 - x.2.val = 1 := congrArg (fun p : L.X × unitInterval => p.2.val) e
    have h0 : x.2.val = 0 := by linarith
    have h1 : x.1.val = z := a.emb.injective (congrArg Prod.fst e)
    exact ⟨x,Prod.ext rfl (Subtype.ext (show x.2.val = -x.2.val by linarith)),
      (bandBase a hr x h0).2.trans (congrArg wall h1)⟩
  · intro y z e
    have h : ‖(diskBand hr y).1.val‖ = 1 := by rw [e]; exact z.1.property
    have hn : ‖(diskBand hr y).1.val‖ = 1-y.2.val :=
      norm_polar (halfBound hr) (y.1.val.1,y.2)
    have h0 : y.2.val = 0 := by linarith
    have hw := (bandBase a hr y h0).2.symm.trans e
    have h1 : y.1.val = z := Prod.ext
      (Subtype.ext (congrArg (fun z : Handle k q => z.1.val) hw))
      (congrArg (fun z : Handle k q => z.2) hw)
    exact ⟨y,Prod.ext rfl (Subtype.ext (show y.2.val = -y.2.val by linarith)),
      (bandBase a hr y h0).1.trans (congrArg _ h1)⟩
  · intro z
    rcases le_total 0 z.2.val with h|h
    · exact Or.inl ⟨(z.1,⟨z.2.val,h,z.2.property.2⟩),rfl⟩
    · exact Or.inr ⟨(z.1,⟨-z.2.val,neg_nonneg.mpr h,by linarith [z.2.property.1]⟩),
        Prod.ext rfl (Subtype.ext (neg_neg _))⟩

section Plots
open scoped ContDiff
variable {m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem goodPair {f : s → E} {g : s → F} :
    Good x (fun t => (f t,g t)) ↔ Good x f ∧ Good x g := by
  constructor
  · rintro ⟨U,ho,hx,a,ha,he⟩
    exact ⟨⟨U,ho,hx,Prod.fst ∘ a,ha.fst,he.mono fun t h => congrArg Prod.fst h⟩,
      ⟨U,ho,hx,Prod.snd ∘ a,ha.snd,he.mono fun t h => congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨U,ho,hx,a,ha,he⟩,⟨W,hw,hy,b,hb,hf⟩⟩
    refine ⟨U ∩ W,ho.inter hw,⟨hx,hy⟩,fun t => (a t,b t),
      (ha.mono inter_subset_left).prodMk (hb.mono inter_subset_right),?_⟩
    exact (he.and hf).mono fun _ h => Prod.ext h.1 h.2

theorem Good.oneSub {f : s → ℝ} (h : Good x f) : Good x (fun t => 1 - f t) := by
  obtain ⟨U,ho,hx,a,ha,he⟩ := h
  exact ⟨U,ho,hx,fun t => 1 - a t,contDiffOn_const.sub ha,he.mono fun _ e => congrArg (1 - ·) e⟩

theorem Good.neg {f : s → ℝ} (h : Good x f) : Good x (fun t => -f t) := by
  obtain ⟨U,ho,hx,a,ha,he⟩ := h
  exact ⟨U,ho,hx,fun t => -a t,ha.neg,he.mono fun _ e => congrArg Neg.neg e⟩

theorem Good.smul {f : s → ℝ} {g : s → E} (h : Good x f) (k : Good x g) :
    Good x (fun t => f t • g t) := by
  obtain ⟨U,ho,hx,a,ha,he⟩ := h
  obtain ⟨W,hw,hy,b,hb,hf⟩ := k
  exact ⟨U ∩ W,ho.inter hw,⟨hx,hy⟩,fun t => a t • b t,
    (ha.mono inter_subset_left).smul (hb.mono inter_subset_right),
    (he.and hf).mono fun _ h => congrArg₂ HSMul.hSMul h.1 h.2⟩

theorem Good.norm {f : s → V k} (h : Good x f) (hn : f x ≠ 0) :
    Good x (fun t => ‖f t‖) :=
  ambient_comp (i := id) h (isOpen_ne_fun continuous_id (continuous_const (y := 0))) hn (g := fun z => ‖z‖)
    (contDiffOn_id.norm ℝ fun _ hz => hz)

theorem Good.normalized {f : s → V k} (h : Good x f) (hn : f x ≠ 0) :
    Good x (fun t => normalizeV (f t)) := by
  have hi : Good x (fun t => ‖f t‖⁻¹) :=
    ambient_comp (i := id) (h.norm hn) (isOpen_ne_fun continuous_id (continuous_const (y := 0))) (norm_ne_zero_iff.mpr hn)
      (g := fun z => z⁻¹) (contDiffOn_id.inv fun _ hz => hz)
  exact hi.smul h

theorem goodOneSub {f : s → ℝ} : Good x (fun t => 1-f t) ↔ Good x f :=
  ⟨fun h => by simpa only [sub_sub_cancel] using h.oneSub,Good.oneSub⟩

theorem goodNeg {f : s → ℝ} : Good x (fun t => -f t) ↔ Good x f :=
  ⟨fun h => by simpa only [neg_neg] using h.neg,Good.neg⟩

theorem goodPolar (bd : ∀ t ∈ T, 0 < 1 - t ∧ 1 - t ≤ R)
    (f : s → HandleData.Sphere k × T) :
    Good x (fun y => (polar bd (f y)).val) ↔
      Good x (fun y => (f y).1.val) ∧ Good x (fun y => (f y).2.val) := by
  constructor
  · intro h
    have nz : (polar bd (f x)).val ≠ 0 :=
      norm_pos_iff.mp ((norm_polar bd (f x)).symm ▸ (bd _ (f x).2.property).1)
    have eq (y : s) : normalizeV (polar bd (f y)).val = (f y).1.val := by
      rw [normalizeV,norm_polar]
      exact inv_smul_smul₀ (bd _ (f y).2.property).1.ne' _
    exact ⟨by simpa only [eq] using h.normalized nz,
      by simpa only [norm_polar,sub_sub_cancel] using (h.norm nz).oneSub⟩
  · exact fun h => h.2.oneSub.smul h.1

theorem goodSeam {D : Set Plane} (f : s → Rim k q × D) :
    seamPlots k q D s f x ↔
      Good x (fun y => (f y).1.1.val) ∧ Good x (fun y => (f y).1.2.val) ∧
      Good x (fun y => (f y).2.val.1) ∧ Good x (fun y => (f y).2.val.2) := by
  change Good x (fun y => ((f y).1.1.val,(f y).1.2.val,((f y).2.val.1,(f y).2.val.2))) ↔ _
  rw [goodPair,goodPair,goodPair]

theorem rightProduct (hr : r < 1) : openProduct (seamPlots k q (quadrant r))
    (handlePlots k q) (right hr) := by
  refine ⟨rightOpen hr,?_⟩
  intro z n s f x _
  refine (goodSeam (x := x) f).trans ?_
  change _ ↔ Good x (fun t => ((polar (halfBound hr) (rightSplit (f t)).1).val,
    (polar (halfBound hr) (rightSplit (f t)).2).val))
  rw [goodPair,goodPolar (halfBound hr) (fun t => (rightSplit (f t)).1),
    goodPolar (halfBound hr) (fun t => (rightSplit (f t)).2)]
  change _ ↔ (Good x (fun y => (f y).1.1.val) ∧ Good x (fun y => -(f y).2.val.1)) ∧
    Good x (fun y => (f y).1.2.val) ∧ Good x (fun y => (f y).2.val.2)
  rw [goodNeg]
  tauto

theorem leftProduct (hr : r < 1) (hR : 1+r < R) {b : Wide k q R → L.X}
    (hb : Full L b) (ho : IsOpen (b '' {p | ‖p.2.val‖ < R})) :
    openProduct (seamPlots k q (leftHalf r)) (cyl L) (left (L := L) hr hR b) := by
  refine ⟨leftOpen (L := L) hr hR hb.1 ho,?_⟩
  intro z n s f x _
  refine (goodSeam (x := x) f).trans ?_
  change _ ↔ charts L.smooth s (b ∘ (stripPoint hr hR ∘ f)) x ∧
    Good x (fun y => 1 - (f y).2.val.1)
  rw [goodOneSub]
  refine Iff.trans ?_ (and_congr (hb.2 _ n s (stripPoint hr hR ∘ f) x rfl) Iff.rfl)
  change _ ↔ Good x (fun t => ((f t).1.1.val,(polar (bothBound hr hR)
    (leftSplit (f t)).1.2).val)) ∧ _
  rw [goodPair,goodPolar (bothBound hr hR) (fun t => (leftSplit (f t)).1.2)]
  change _ ↔ (Good x (fun y => (f y).1.1.val) ∧ Good x (fun y => (f y).1.2.val) ∧
    Good x (fun y => (f y).2.val.2)) ∧ Good x (fun y => (f y).2.val.1)
  tauto

theorem diskBandProduct (hr : r < 1) (ho : IsOpen U) :
    openProduct (halfPlots U r) (handlePlots k q) (diskBand hr) := by
  refine ⟨diskBandOpen hr ho,?_⟩
  intro z n s f x _
  change Good x (fun t => ((f t).1.val.1.val,(f t).1.val.2.val,(f t).2.val)) ↔
    Good x (fun t => ((polar (halfBound hr) ((f t).1.val.1,(f t).2)).val,(f t).1.val.2.val))
  rw [goodPair,goodPair,goodPair,goodPolar (halfBound hr) (fun t => ((f t).1.val.1,(f t).2))]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

theorem cylinderBandProduct (a : Framing L k q) (hr : r < 1) (ho : IsOpen U)
    (hu : U ⊆ {z | ‖z.2.val‖ < 1}) :
    openProduct (halfPlots U r) (cyl L) (cylinderBand a hr) := by
  refine ⟨cylinderBandOpen a hr ho hu,?_⟩
  intro z n s f x _
  change Good x (fun t => ((f t).1.val.1.val,(f t).1.val.2.val,(f t).2.val)) ↔
    charts L.smooth s (a.a ∘ (fun t => (f t).1.val)) x ∧ Good x (fun t => 1 - (f t).2.val)
  rw [goodPair,goodPair,goodOneSub]
  refine Iff.trans ?_ (and_congr (a.smooth _ n s (fun t => (f t).1.val) x rfl) Iff.rfl)
  change _ ↔ Good x (fun t => ((f t).1.val.1.val,(f t).1.val.2.val)) ∧ _
  rw [goodPair,and_assoc]
end Plots

open scoped ContDiff

lemma insideOpen (s : ℝ) : IsOpen (inside k q s) :=
  isOpen_lt (continuous_subtype_val.comp continuous_snd).norm continuous_const

lemma insideSub {s : ℝ} (hs : 0 < s) : inside k q s ⊆ {p | ‖p.2.val‖ < 1} :=
  fun _ h => lt_trans h (sub_lt_self _ hs)

theorem prepare : Nonempty (Prepared P) := by
  obtain ⟨C⟩ := corner P
  obtain ⟨s,hs,ht⟩ := exists_between C.pos
  obtain ⟨g,hg,ha,f,hf,he⟩ := seamRounding (half_pos hs) ((half_lt_self hs).trans ht)
  obtain ⟨j,hj,hp,hm⟩ := bandPatch P C.small (insideOpen (s/2)) (insideSub (half_pos hs))
  exact ⟨⟨C,s,hs,ht,g,hg,ha,f,hf,he,j,hj,hp,hm⟩⟩

namespace Prepared
variable {P} (D : Prepared P)

lemma chartOpen : IsOpenEmbedding D.chart :=
  D.patch.comp (IsOpenEmbedding.id.prodMap D.change.symm.isOpenEmbedding)

lemma chart_eq (z : Rim k q) (p : angle D.r) : D.chart (z,D.change p) = D.j (z,p) := by
  simp [chart]

lemma chart_end (p : Rim k q × rounded D.g D.r) :
    D.chart p ∈ P.outgoing ↔ p.2.val.1 + p.2.val.2 = D.g (p.2.val.1 - p.2.val.2) := by
  obtain ⟨z,t⟩ := p
  obtain ⟨u,rfl⟩ := D.change.surjective t
  change D.chart (z,D.change u) ∈ P.outgoing ↔
    (D.change u).val.1 + (D.change u).val.2 = D.g ((D.change u).val.1 - (D.change u).val.2)
  rw [chart_eq,D.toCorner.end_iff,(D.graph u).1,(D.graph u).2]

lemma zone_sub : D.zone ⊆ range D.j :=
  fun _ ⟨p,_,h⟩ => ⟨(p.1,D.change.symm p.2),h⟩

lemma away : Disjoint (range P.bottom) D.zone ∧
    Disjoint (P.block '' core k q) D.zone ∧ Disjoint (P.block '' cocore k q) D.zone := by
  refine ⟨D.toCorner.bottom_away.mono_right D.zone_sub,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · rintro _ ⟨p,hp,rfl⟩ hz
    exact (D.toCorner.block_ne p (D.zone_sub hz)).2 hp
  · rintro _ ⟨p,hp,rfl⟩ hz
    exact (D.toCorner.block_ne p (D.zone_sub hz)).1 hp

lemma zone_foot (z : Wall k q) (hz : z ∉ inside k q (D.s/2)) :
    P.old (topFoot a z) ∈ D.zone := by
  have hu : 1 - D.s/2 ≤ ‖z.2.val‖ := le_of_not_gt hz
  have hn : z.2.val ≠ 0 := norm_pos_iff.mp (by linarith [D.smaller,D.small])
  let v := 1 - ‖z.2.val‖
  have hv : 0 ≤ v := sub_nonneg.mpr z.2.property
  have hv' : v < D.s := by unfold v; linarith [D.spos]
  have sq : (0,v) ∈ square D.s := ⟨by simpa using D.spos,by simpa [abs_of_nonneg hv] using hv'⟩
  let y : Rim k q × quadrant D.r :=
    ((z.1,⟨normalizeV z.2.val,normalizeV_norm hn⟩),⟨(0,v),
      ⟨sq.1.trans D.smaller,sq.2.trans D.smaller⟩,le_rfl,hv⟩)
  have ey : right D.small y = wall z := by
    rw [rightZero D.small y rfl]
    apply congrArg wall
    refine Prod.ext rfl (Subtype.ext ?_)
    change (1 - (1 - ‖z.2.val‖)) • normalizeV z.2.val = _
    rw [sub_sub_cancel,normalizeV,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]
  refine ⟨(y.1,D.change (ir y.2)),?_,?_⟩
  · change (D.change.symm (D.change _)).val ∈ square D.s
    rw [D.change.symm_apply_apply]
    exact sq
  · rw [chart_eq,D.block,ey]
    exact ((P.meet _ _).mpr ⟨z,rfl,rfl⟩).symm
end Prepared

theorem goodPi {n m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s}
    {f : s → ModelData.Euclidean n} : Good x f ↔ ∀ i, Good x (fun t => f t i) := by
  constructor
  · rintro ⟨U,ho,hx,g,hg,he⟩ i
    exact ⟨U,ho,hx,fun y => g y i,contDiffOn_pi.mp hg i,he.mono fun _ h => congrFun h i⟩
  · intro h
    unfold Good ambient at h
    choose U ho hx g hg he using h
    refine ⟨⋂ i, U i,isOpen_iInter_of_finite ho,mem_iInter.mpr hx,
      fun t i => g i t,contDiffOn_pi.mpr (fun i => (hg i).mono (iInter_subset _ i)),?_⟩
    filter_upwards [eventually_all.mpr he] with y hy
    exact funext (fun i => hy i)

end TraceCharts
end JointTopology.Surgery
