import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MonotoneInterval
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C06_01
import Mathlib.Order.WithBotTop

namespace JointGeometry.GEO13

open Set Filter Topology Specs.JointGeometry.GEO13_C06_01

open private dCongr dPull dAnd dNot dImp dLt dIio no_definable_cut
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private Pred GraphDefinable dExists dForall dMember dIoi' dIoo' dEval dGraphAt
  dGraphDomain dGraphImage dGraphRestrict dGraphNeg dFiber infinite_has_interval
  strictMono_of_local_signs from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MonotoneInterval

universe u v w
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
variable {E : Expansion.{u,v,w} F}

local instance : TopologicalSpace F := Preorder.topology F
local instance : OrderTopology F := ⟨rfl⟩

private def continuousPoints (s : Set F) (f : F → F) : Set F :=
  {x ∈ s | ContinuousWithinAt f s x}

private theorem definable_continuousPoints {s : Set F} {f : F → F}
    (hg : GraphDefinable E s f) : Definable₁ E (continuousPoints s f) := by
  let S : Set (Fin 1 → F) := {z | z 0 ∈ s}
  let g : S → Fin 1 → F := fun z _ => f (z.val 0)
  let R : Set (Fin 1 ⊕ Fin 1 → F) :=
    Specs.JointGeometry.GEO13_Definability.graph g
  have hR (z : Fin 1 ⊕ Fin 1 → F) :
      z ∈ R ↔ z (Sum.inl 0) ∈ s ∧ f (z (Sum.inl 0)) = z (Sum.inr 0) := by
    constructor
    · rintro ⟨x, hx, hy⟩
      have hx' : z (Sum.inl 0) = x.val 0 := congrFun hx 0
      have hy' : z (Sum.inr 0) = f (x.val 0) := congrFun hy 0
      rw [hx', hy']
      exact ⟨x.property, rfl⟩
    · intro h
      refine ⟨⟨z ∘ Sum.inl, h.1⟩, rfl, funext fun i => ?_⟩
      rw [Fin.eq_zero i]
      exact h.2.symm
  let lift : (Fin 1 ⊕ Fin 1) → Empty ⊕ (Fin 1 ⊕ Fin 1) := Sum.inr
  have hLift : Definable E {z | z ∘ lift ∈ R} :=
    dCongr (dGraphAt hg (lift (.inl 0)) (lift (.inr 0))) (fun z => hR (z ∘ lift))
  have h := definable_continuity_family E hLift
  let lower : Empty ⊕ (Fin 1 ⊕ Fin 1) → Fin 1 ⊕ Fin 1 := Sum.elim Empty.elim id
  have h' := dPull h lower
  have h'' : Pred E (fun z : Fin 1 ⊕ Fin 1 → F =>
      z (Sum.inl 0) ∈ s ∧ ContinuousWithinAt f s (z (Sum.inl 0)) ∧
        f (z (Sum.inl 0)) = z (Sum.inr 0)) := by
    refine dCongr h' fun z => ?_
    change _ ↔ z ∈ R ∧ Specs.JointGeometry.GEO13_Definability.graphLimit R
      (z ∘ Sum.inl) (z ∘ Sum.inr)
    rw [hR]
    by_cases hx : z (Sum.inl 0) ∈ s
    · by_cases hy : f (z (Sum.inl 0)) = z (Sum.inr 0)
      · simp only [hx, hy, true_and, and_true]
        let x : S := ⟨z ∘ Sum.inl, hx⟩
        have hz : z ∘ Sum.inr = g x := funext fun i => by
          rw [Fin.eq_zero i]
          exact hy.symm
        rw [hz]
        change _ ↔ Specs.JointGeometry.GEO13_Definability.graphLimit
          (Specs.JointGeometry.GEO13_Definability.graph g) x.val (g x)
        rw [graphLimit_continuousAt_iff g x]
        let e : s ≃ₜ S :=
          { toEquiv :=
              { toFun := fun t => ⟨fun _ => t.val, t.property⟩
                invFun := fun t => ⟨t.val 0, t.property⟩
                left_inv := fun _ => rfl
                right_inv := fun t => Subtype.ext (funext fun i => by rw [Fin.eq_zero i]) }
            continuous_toFun := (continuous_pi fun _ => continuous_subtype_val).subtype_mk _
            continuous_invFun := ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _ }
        have ex : e ⟨z (Sum.inl 0), hx⟩ = x := Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; rfl)
        rw [continuousWithinAt_iff_continuousAt_domRestrict f hx]
        constructor
        · intro hf
          have hh := hf.comp (f := e.symm) (x := x) e.symm.continuous.continuousAt
          exact continuousAt_pi.mpr fun _ => hh
        · intro hg'
          have hh := (continuous_apply 0).continuousAt.comp hg'
          rw [← ex] at hh
          exact hh.comp (f := e) e.continuous.continuousAt
      · simp [hx, hy]
    · simp [hx]
  exact dCongr (dExists (P := fun z y => z 0 ∈ s ∧ ContinuousWithinAt f s (z 0) ∧
      f (z 0) = y) h'') (fun z => by simp [continuousPoints])

/-- A point lies in the locus if its whole neighborhood has the same behavior. -/
private def localBehavior (C : Set F) (f : F → F) (r : F → F → Prop) : Set F :=
  {x | ∃ a b, x ∈ Ioo a b ∧ Ioo a b ⊆ C ∧
    ∀ t ∈ Ioo a b, ∀ y ∈ Ioo a b, t < y → r (f t) (f y)}

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem localBehavior_open {C : Set F} {f : F → F} {r : F → F → Prop} :
    IsOpen (localBehavior C f r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨a, b, hx, hc, hr⟩
  exact mem_of_superset (isOpen_Ioo.mem_nhds hx)
    (fun _ hy => ⟨a, b, hy, hc, hr⟩)

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem localBehavior_subset {C : Set F} {f : F → F} {r : F → F → Prop} :
    localBehavior C f r ⊆ C := by
  rintro _ ⟨a, b, hx, hc, hr⟩
  exact hc hx

private theorem definable_localBehavior {C s : Set F} {f : F → F} {r : F → F → Prop}
    (hC : Definable₁ E C) (hCs : C ⊆ s) (hg : GraphDefinable E s f)
    (hr : Pred E (fun z : Fin 2 → F => r (z 0) (z 1))) :
    Definable₁ E (localBehavior C f r) := by
  have hrel {ι : Type} (i j : ι) :
      Pred E (fun z => (z i ∈ s ∧ z j ∈ s ∧ r (f (z i)) (f (z j)))) :=
    dEval hg i (P := fun z u => z j ∈ s ∧ r u (f (z j)))
      (dEval hg (Sum.inl j) (P := fun z v => r (z (Sum.inr 0)) v)
        (dPull hr ![Sum.inl (Sum.inr 0), Sum.inr 0]))
  have hband {ι : Type} (i l u : ι) :
      Pred E (fun z => z i ∈ Ioo (z l) (z u)) :=
    dAnd (dLt l i) (dLt i u)
  have hsub {ι : Type} (l u : ι) :
      Pred E (fun z => Ioo (z l) (z u) ⊆ C) :=
    dForall (P := fun z t => t ∈ Ioo (z l) (z u) → t ∈ C)
      (dImp (hband (Sum.inr 0) (Sum.inl l) (Sum.inl u)) (dMember hC (Sum.inr 0)))
  have hall {ι : Type} (l u : ι) :
      Pred E (fun z => Ioo (z l) (z u) ⊆ C ∧
        ∀ t ∈ Ioo (z l) (z u), ∀ y ∈ Ioo (z l) (z u),
          t < y → r (f t) (f y)) := by
    have htest := dForall (P := fun (z : ι ⊕ Fin 1 → F) y => (z (Sum.inr 0) ∈ Ioo (z (Sum.inl l)) (z (Sum.inl u)) ∧
        y ∈ Ioo (z (Sum.inl l)) (z (Sum.inl u)) ∧ z (Sum.inr 0) < y) →
        (z (Sum.inr 0) ∈ s ∧ y ∈ s ∧ r (f (z (Sum.inr 0))) (f y)))
      (dImp
        (dAnd (hband (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl l)) (Sum.inl (Sum.inl u)))
          (dAnd (hband (Sum.inr 0) (Sum.inl (Sum.inl l)) (Sum.inl (Sum.inl u)))
            (dLt (Sum.inl (Sum.inr 0)) (Sum.inr 0))))
        (hrel (Sum.inl (Sum.inr 0)) (Sum.inr 0)))
    refine dCongr (dAnd (hsub l u) (dForall (P := fun z t => ∀ y,
      (t ∈ Ioo (z l) (z u) ∧ y ∈ Ioo (z l) (z u) ∧ t < y) →
        t ∈ s ∧ y ∈ s ∧ r (f t) (f y)) htest)) ?_
    intro z
    refine and_congr_right fun hs => ⟨?_, ?_⟩
    · intro h t y hy
      exact ⟨hCs (hs hy.1), hCs (hs hy.2.1), h t hy.1 y hy.2.1 hy.2.2⟩
    · intro h t ht y hy hty
      exact (h t y ⟨ht, hy, hty⟩).2.2
  exact dExists (P := fun (z : Fin 1 → F) a => ∃ b, z 0 ∈ Ioo a b ∧ Ioo a b ⊆ C ∧
    ∀ t ∈ Ioo a b, ∀ y ∈ Ioo a b, t < y → r (f t) (f y))
    (dExists (P := fun z b => z (Sum.inl 0) ∈ Ioo (z (Sum.inr 0)) b ∧
      Ioo (z (Sum.inr 0)) b ⊆ C ∧ ∀ t ∈ Ioo (z (Sum.inr 0)) b,
        ∀ y ∈ Ioo (z (Sum.inr 0)) b, t < y → r (f t) (f y))
      (dAnd (hband (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr 0)) (Sum.inr 0))
        (hall (Sum.inl (Sum.inr 0)) (Sum.inr 0))))


private def comparison (k : Ordering) (x y : F) : Prop :=
  match k with
  | .lt => x < y
  | .eq => x = y
  | .gt => y < x

private theorem comparison_definable (k : Ordering) :
    Pred E (fun z : Fin 2 → F => comparison k (z 0) (z 1)) := by
  cases k
  · exact dLt 0 1
  · exact dCongr (dAnd (dNot (dLt 0 1)) (dNot (dLt 1 0)))
      (fun z => ⟨fun h => by simp [comparison] at h; simp [h],
        fun h => le_antisymm (le_of_not_gt h.2) (le_of_not_gt h.1)⟩)
  · exact dLt 1 0

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem comparison_unique {x y : F} {j k : Ordering}
    (hj : comparison j x y) (hk : comparison k x y) : j = k := by
  cases j <;> cases k <;> simp_all [comparison] <;> exact (hj.asymm hk).elim

omit [IsRealClosed F] in
private theorem localBehavior_unique {C : Set F} {f : F → F} {x : F} {j k : Ordering}
    (hj : x ∈ localBehavior C f (comparison j))
    (hk : x ∈ localBehavior C f (comparison k)) : j = k := by
  obtain ⟨a, b, hx, _, hr⟩ := hj
  obtain ⟨c, d, hy, _, hr'⟩ := hk
  obtain ⟨z, hxz, hz⟩ := exists_between (lt_min hx.2 hy.2)
  exact comparison_unique (hr x hx z ⟨hx.1.trans hxz, hz.trans_le (min_le_left _ _)⟩ hxz)
    (hr' x hy z ⟨hy.1.trans hxz, hz.trans_le (min_le_right _ _)⟩ hxz)

private theorem localBehavior_strictMono {C s t : Set F} {f : F → F} (ho : IsOMinimal E)
    (hg : GraphDefinable E s f) (hCs : C ⊆ s) (ht : OrdConnected t)
    (h : t ⊆ localBehavior C f (· < ·)) : StrictMonoOn f t := by
  intro x hx y hy hxy
  let U := localBehavior C f (· < ·)
  have hU : IsOpen U := localBehavior_open
  obtain ⟨a, b, ⟨hxa, hxb⟩, hxU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds (h hx))
  obtain ⟨c, d, ⟨hyc, hyd⟩, hyU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds (h hy))
  have hsub : Ioo a d ⊆ U := by
    intro z hz
    by_cases hzx : z < x
    · exact hxU ⟨hz.1, hzx.trans hxb⟩
    by_cases hyz : y < z
    · exact hyU ⟨hyc.trans hyz, hz.2⟩
    exact h (ht.out hx hy ⟨le_of_not_gt hzx, le_of_not_gt hyz⟩)
  have hsign (z : F) (hz : z ∈ Ioo a d) :
      (∃ l' < z, ∀ u ∈ Ioo l' z, f u < f z) ∧
        (∃ r' > z, ∀ u ∈ Ioo z r', f z < f u) := by
    obtain ⟨l, r, hlr, _, hCmp⟩ := hsub hz
    exact ⟨⟨l, hlr.1, fun u hu => hCmp u ⟨hu.1, hu.2.trans hlr.2⟩ z hlr hu.2⟩,
        ⟨r, hlr.2, fun u hu => hCmp z hlr u ⟨hlr.1.trans hu.1, hu.2⟩ hu.1⟩⟩
  exact strictMono_of_local_signs ho
    (dGraphRestrict hg (dIoo' E a d) (hsub.trans (localBehavior_subset.trans hCs)))
    hsign ⟨hxa, hxy.trans hyd⟩ ⟨hxa.trans hxy, hyd⟩ hxy

private theorem localBehavior_constant {C s t : Set F} {f : F → F} (ho : IsOMinimal E)
    (hg : GraphDefinable E s f) (ht : OrdConnected t) (hts : t ⊆ s)
    (h : t ⊆ localBehavior C f (· = ·)) (x : F) (hx : x ∈ t) :
    ∀ y ∈ t, f y = f x := by
  let A := {z ∈ s | f z = f x}
  have hloc (z : t) : ∀ᶠ w : t in 𝓝 z, f w.val = f z.val := by
    obtain ⟨a, b, hz, _, hb⟩ := h z.property
    have hn := (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds
      (show z ∈ (Subtype.val : t → F) ⁻¹' Ioo a b from hz)
    filter_upwards [hn] with w hw
    change w.val ∈ Ioo a b at hw
    rcases lt_trichotomy w.val z.val with hl | he | hr
    · exact hb _ hw _ hz hl
    · rw [he]
    · exact (hb _ hz _ hw hr).symm
  have hA : IsClopen ((Subtype.val : t → F) ⁻¹' A) := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      filter_upwards [hloc z] with w hw
      exact fun hwA => hz ⟨hts z.property, hw.symm.trans hwA.2⟩
    · apply isOpen_iff_mem_nhds.mpr
      intro z hz
      filter_upwards [hloc z] with w hw
      exact ⟨hts w.property, hw.trans hz.2⟩
  intro y hy
  by_contra hbad
  exact no_definable_cut ho ht (dFiber hg (f x)) hA hx hy ⟨hts hx, rfl⟩
    (fun hAy => hbad hAy.2)

private theorem finite_monotone_partition (E : Expansion.{u,v,w} F) (ho : IsOMinimal E)
    {s : Set F} {f : F → F} (hg : GraphDefinable E s f) :
    ∃ cuts : Finset F, (cuts : Set F) ⊆ s ∧
      ∀ t : Set F, t.Nonempty → OrdConnected t → t ⊆ s \ (cuts : Set F) →
        ContinuousOn f t ∧
          ((∃ y : F, ∀ x ∈ t, f x = y) ∨ StrictMonoOn f t ∨ StrictAntiOn f t) := by
  classical
  let C := continuousPoints s f
  let U (k : Ordering) := localBehavior C f (comparison k)
  have hC : Definable₁ E C := definable_continuousPoints hg
  have hsC : C ⊆ s := fun _ h => h.1
  have hdU (k) : Definable₁ E (U k) :=
    definable_localBehavior hC hsC hg (comparison_definable k)
  let bad := {x ∈ s | x ∉ U .lt ∧ x ∉ U .eq ∧ x ∉ U .gt}
  have hdBad : Definable₁ E bad :=
    dAnd (dGraphDomain hg) (dAnd (dNot (hdU .lt)) (dAnd (dNot (hdU .eq)) (dNot (hdU .gt))))
  have hfin : bad.Finite := by
    by_contra h
    obtain ⟨a, b, hab, hsub⟩ := infinite_has_interval ho hdBad h
    have hI : Ioo a b ⊆ s := fun _ hx => (hsub hx).1
    have heq : Specs.JointGeometry.GEO13_OMin.openInterval (a : WithBot F) (b : WithTop F) = Ioo a b := by
      ext x
      exact and_congr WithBot.coe_lt_coe WithTop.coe_lt_coe
    obtain ⟨l, r, hlr, hlrI, hcont, hmode⟩ := monotone_interval E ho (f := f)
      (a := (a : WithBot F)) (b := (b : WithTop F))
      (by rw [heq]; exact nonempty_Ioo.mpr hab)
      (by rw [heq]; exact dGraphRestrict hg (dIoo' E a b) hI)
    rw [heq] at hlrI
    have hlrC : Ioo l r ⊆ C := fun x hx => ⟨hI (hlrI hx),
      ((hcont x hx).continuousAt (isOpen_Ioo.mem_nhds hx)).continuousWithinAt⟩
    obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hlr
    obtain ⟨_, hlt, he, hgt⟩ := hsub (hlrI hx)
    rcases hmode with ⟨v, hv⟩ | hinc | hdec
    · exact he ⟨l, r, hx, hlrC, fun t ht y hy _ => (hv t ht).trans (hv y hy).symm⟩
    · exact hlt ⟨l, r, hx, hlrC, fun _ ht _ hy hty => hinc ht hy hty⟩
    · exact hgt ⟨l, r, hx, hlrC, fun _ ht _ hy hty => hdec ht hy hty⟩
  refine ⟨hfin.toFinset, fun x hx => (hfin.mem_toFinset.mp hx).1, ?_⟩
  intro t htne ht hts
  have hcover (x : F) (hx : x ∈ t) : ∃ k, x ∈ U k := by
    by_contra! h
    exact (hts hx).2 (hfin.mem_toFinset.mpr ⟨(hts hx).1, h .lt, h .eq, h .gt⟩)
  obtain ⟨x, hx⟩ := htne
  obtain ⟨k, hk⟩ := hcover x hx
  have hcl : IsClopen ((Subtype.val : t → F) ⁻¹' U k) := by
    refine ⟨isOpen_compl_iff.mp ?_, localBehavior_open.preimage continuous_subtype_val⟩
    have hcompl : ((Subtype.val : t → F) ⁻¹' U k)ᶜ =
        ⋃ j : {j : Ordering // j ≠ k}, (Subtype.val : t → F) ⁻¹' U j.val := by
      ext z
      simp only [mem_compl_iff, mem_preimage, mem_iUnion, Subtype.exists]
      constructor
      · intro hz
        obtain ⟨j, hj⟩ := hcover z.val z.property
        exact ⟨j, fun he => hz (he ▸ hj), hj⟩
      · rintro ⟨j, hj, hz⟩ hzk
        exact hj (localBehavior_unique hz hzk)
    rw [hcompl]
    exact isOpen_iUnion fun _ => localBehavior_open.preimage continuous_subtype_val
  have htype : t ⊆ U k := fun y hy => by
    by_contra hbad
    exact no_definable_cut ho ht (hdU k) hcl hx hy hk hbad
  refine ⟨fun y hy => (localBehavior_subset (htype hy)).2.mono
    (hts.trans sdiff_subset), ?_⟩
  cases k
  · exact Or.inr (Or.inl (localBehavior_strictMono ho hg hsC ht htype))
  · exact Or.inl ⟨f x, localBehavior_constant ho hg ht (hts.trans sdiff_subset) htype x hx⟩
  · apply Or.inr ∘ Or.inr
    have hneg : t ⊆ localBehavior C (fun z => -f z) (· < ·) := by
      intro z hz
      obtain ⟨a, b, hab, hCab, hm⟩ := htype hz
      exact ⟨a, b, hab, hCab, fun _ h₁ _ h₂ h₃ => neg_lt_neg (hm _ h₁ _ h₂ h₃)⟩
    have hm := localBehavior_strictMono ho (dGraphNeg hg) hsC ht hneg
    exact fun y hy z hz hlt => neg_lt_neg_iff.mp (hm hy hz hlt)


section EndpointLimits

local instance : TopologicalSpace (WithBotTop F) := Preorder.topology _
local instance : OrderTopology (WithBotTop F) := ⟨rfl⟩

private theorem extended_lub (ho : IsOMinimal E) {s : Set F}
    (hd : Definable₁ E s) (hs : s.Nonempty) :
    ∃ L : WithBotTop F, IsLUB ((WithBotTop.coe : F → WithBotTop F) '' s) L := by
  by_cases hb : BddAbove s
  · obtain ⟨b, hb'⟩ := exists_isLUB_of_definable E ho hd hs hb
    refine ⟨(b : WithBotTop F), ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact WithBotTop.coe_le_coe.mpr (hb'.1 hx)
    · intro z hz
      induction z using WithBotTop.rec with
      | bot =>
        obtain ⟨x, hx⟩ := hs
        exact ((WithBotTop.coe_ne_bot x) (le_bot_iff.mp (hz ⟨x, hx, rfl⟩))).elim
      | coe x => exact WithBotTop.coe_le_coe.mpr (hb'.2
          (fun y hy => WithBotTop.coe_le_coe.mp (hz ⟨y, hy, rfl⟩)))
      | top => exact le_top
  · refine ⟨⊤, fun _ _ => le_top, ?_⟩
    intro z hz
    induction z using WithBotTop.rec with
    | bot =>
      obtain ⟨x, hx⟩ := hs
      exact ((WithBotTop.coe_ne_bot x) (le_bot_iff.mp (hz ⟨x, hx, rfl⟩))).elim
    | coe x => exact (hb ⟨x, fun y hy => WithBotTop.coe_le_coe.mp (hz ⟨y, hy, rfl⟩)⟩).elim
    | top => exact le_rfl

private theorem extended_glb (ho : IsOMinimal E) {s : Set F}
    (hd : Definable₁ E s) (hs : s.Nonempty) :
    ∃ L : WithBotTop F, IsGLB ((WithBotTop.coe : F → WithBotTop F) '' s) L := by
  by_cases hb : BddBelow s
  · obtain ⟨b, hb'⟩ := exists_isGLB_of_definable E ho hd hs hb
    refine ⟨(b : WithBotTop F), ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact WithBotTop.coe_le_coe.mpr (hb'.1 hx)
    · intro z hz
      induction z using WithBotTop.rec with
      | bot => exact bot_le
      | coe x => exact WithBotTop.coe_le_coe.mpr (hb'.2
          (fun y hy => WithBotTop.coe_le_coe.mp (hz ⟨y, hy, rfl⟩)))
      | top =>
        obtain ⟨x, hx⟩ := hs
        exact ((WithBotTop.coe_ne_top x) (top_le_iff.mp (hz ⟨x, hx, rfl⟩))).elim
  · refine ⟨⊥, fun _ _ => bot_le, ?_⟩
    intro z hz
    induction z using WithBotTop.rec with
    | bot => exact le_rfl
    | coe x => exact (hb ⟨x, fun y hy => WithBotTop.coe_le_coe.mp (hz ⟨y, hy, rfl⟩)⟩).elim
    | top =>
      obtain ⟨x, hx⟩ := hs
      exact ((WithBotTop.coe_ne_top x) (top_le_iff.mp (hz ⟨x, hx, rfl⟩))).elim

private theorem tendsto_of_eventually_above
    {α β : Type*} [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
    {l : Filter α} {t : Set α} {g : α → β} {b : β}
    (ht : ∀ᶠ x in l, x ∈ t) (hb : IsLUB (g '' t) b)
    (h : ∀ y ∈ t, ∀ᶠ x in l, g y ≤ g x) : Tendsto g l (𝓝 b) := by
  refine tendsto_order.2 ⟨?_, fun c hc => ht.mono fun x hx => (hb.1 ⟨x, hx, rfl⟩).trans_lt hc⟩
  intro c hc
  obtain ⟨_, ⟨y, hy, rfl⟩, hcy, _⟩ := hb.exists_between hc
  exact (h y hy).mono fun x hyx => hcy.trans_le hyx

private theorem limit_on_monotone_tail (ho : IsOMinimal E)
    {s t : Set F} {f : F → F} (hg : GraphDefinable E s f)
    (hdt : Definable₁ E t) (hts : t ⊆ s) (htne : t.Nonempty)
    {l : Filter F} (ht : ∀ᶠ x in l, x ∈ t)
    (h : (∀ y ∈ t, ∀ᶠ x in l, f y ≤ f x) ∨ (∀ y ∈ t, ∀ᶠ x in l, f x ≤ f y)) :
    ∃ b : WithBotTop F, Tendsto (fun x => (f x : WithBotTop F)) l (𝓝 b) := by
  have hdi := dGraphImage (dGraphRestrict hg hdt hts)
  have hne := htne.image f
  rcases h with h | h
  · obtain ⟨b, hb⟩ := extended_lub ho hdi hne
    rw [image_image] at hb
    exact ⟨b, tendsto_of_eventually_above ht hb
      (fun y hy => (h y hy).mono fun _ hh => WithBotTop.coe_le_coe.mpr hh)⟩
  · obtain ⟨b, hb⟩ := extended_glb ho hdi hne
    rw [image_image] at hb
    exact ⟨b, tendsto_of_eventually_above (β := (WithBotTop F)ᵒᵈ) ht hb.dual
      (fun y hy => (h y hy).mono fun _ hh => WithBotTop.coe_le_coe.mpr hh)⟩

private theorem initial_tail {α : Type*} [LinearOrder α] {I : Set α} (hI : I.Nonempty)
    (hbelow : ∀ x ∈ I, ∃ y ∈ I, y < x) (cuts : Finset α) :
    ∃ c ∈ I, (I ∩ Iio c).Nonempty ∧ I ∩ Iio c ⊆ I \ (cuts : Set α) := by
  classical
  obtain ⟨x, hx⟩ := hI
  let A := insert x (cuts.filter fun y => y ∈ I)
  have hA : A.Nonempty := ⟨x, Finset.mem_insert_self _ _⟩
  let c := A.min' hA
  have hc : c ∈ I := by
    have hm := A.min'_mem hA
    rcases Finset.mem_insert.mp hm with he | he
    · change c = x at he
      rwa [he]
    · exact (Finset.mem_filter.mp he).2
  obtain ⟨y, hy, hyc⟩ := hbelow c hc
  refine ⟨c, hc, ⟨y, hy, hyc⟩, fun z hz => ⟨hz.1, ?_⟩⟩
  intro hcut
  exact hz.2.not_ge (A.min'_le z (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hcut, hz.1⟩)))

private theorem definable_openInterval (E : Expansion.{u,v,w} F) (a : WithBot F) (b : WithTop F) :
    Definable₁ E (openInterval a b) := by
  have h₁ : Pred E (fun z : Fin 1 → F => a < (z 0 : WithBot F)) := by
    cases a with
    | bot => exact dCongr (dNot (dLt 0 0)) fun _ => by simp
    | coe x => exact dCongr (dIoi' E x) fun _ => WithBot.coe_lt_coe
  have h₂ : Pred E (fun z : Fin 1 → F => (z 0 : WithTop F) < b) := by
    cases b with
    | top => exact dCongr (dNot (dLt 0 0)) fun _ => by simp
    | coe x => exact dCongr (dIio E x) fun _ => WithTop.coe_lt_coe
  exact dAnd h₁ h₂

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem openInterval_ordConnected (a : WithBot F) (b : WithTop F) :
    OrdConnected (openInterval a b) :=
  ⟨fun _ hx _ hy _ hz => ⟨hx.1.trans_le (WithBot.coe_le_coe.mpr hz.1),
    (WithTop.coe_le_coe.mpr hz.2).trans_lt hy.2⟩⟩

omit [IsRealClosed F] in
private theorem openInterval_exists_lt {a : WithBot F} {b : WithTop F} {x : F}
    (hx : x ∈ openInterval a b) : ∃ y ∈ openInterval a b, y < x := by
  have h : ∃ y : F, a < (y : WithBot F) ∧ y < x := by
    cases a with
    | bot => obtain ⟨y, hy⟩ := exists_lt x; exact ⟨y, WithBot.bot_lt_coe _, hy⟩
    | coe a =>
      obtain ⟨y, ha, hy⟩ := exists_between (WithBot.coe_lt_coe.mp hx.1)
      exact ⟨y, WithBot.coe_lt_coe.mpr ha, hy⟩
  obtain ⟨y, ha, hy⟩ := h
  exact ⟨y, ⟨ha, (WithTop.coe_lt_coe.mpr hy).trans hx.2⟩, hy⟩

omit [IsRealClosed F] in
private theorem openInterval_exists_gt {a : WithBot F} {b : WithTop F} {x : F}
    (hx : x ∈ openInterval a b) : ∃ y ∈ openInterval a b, x < y := by
  have h : ∃ y : F, (y : WithTop F) < b ∧ x < y := by
    cases b with
    | top => obtain ⟨y, hy⟩ := exists_gt x; exact ⟨y, WithTop.coe_lt_top _, hy⟩
    | coe b =>
      obtain ⟨y, hy, hb⟩ := exists_between (WithTop.coe_lt_coe.mp hx.2)
      exact ⟨y, WithTop.coe_lt_coe.mpr hb, hy⟩
  obtain ⟨y, hb, hy⟩ := h
  exact ⟨y, ⟨hx.1.trans (WithBot.coe_lt_coe.mpr hy), hb⟩, hy⟩

omit [IsRealClosed F] in
private theorem eventually_lt_lowerEndpoint {a : WithBot F} {b : WithTop F} {x : F}
    (hx : x ∈ openInterval a b) : ∀ᶠ y in lowerEndpointFilter a b, y < x := by
  unfold lowerEndpointFilter
  cases a with
  | bot => exact (eventually_lt_atBot x).filter_mono inf_le_left
  | coe a => exact (eventually_lt_nhds (WithBot.coe_lt_coe.mp hx.1)).filter_mono inf_le_left

omit [IsRealClosed F] in
private theorem eventually_gt_upperEndpoint {a : WithBot F} {b : WithTop F} {x : F}
    (hx : x ∈ openInterval a b) : ∀ᶠ y in upperEndpointFilter a b, x < y := by
  unfold upperEndpointFilter
  cases b with
  | top => exact (eventually_gt_atTop x).filter_mono inf_le_left
  | coe b => exact (eventually_gt_nhds (WithTop.coe_lt_coe.mp hx.2)).filter_mono inf_le_left

private theorem limit_on_partition_piece (ho : IsOMinimal E)
    {s t : Set F} {f : F → F} (hg : GraphDefinable E s f)
    (hdt : Definable₁ E t) (hts : t ⊆ s) (htne : t.Nonempty)
    (hm : (∃ y, ∀ x ∈ t, f x = y) ∨ StrictMonoOn f t ∨ StrictAntiOn f t)
    {l : Filter F} (ht : ∀ᶠ x in l, x ∈ t)
    (hdir : (∀ y ∈ t, ∀ᶠ x in l, x < y) ∨ (∀ y ∈ t, ∀ᶠ x in l, y < x)) :
    ∃ b : WithBotTop F, Tendsto (fun x => (f x : WithBotTop F)) l (𝓝 b) := by
  apply limit_on_monotone_tail ho hg hdt hts htne ht
  rcases hm with ⟨c, hc⟩ | hinc | hdec
  · exact Or.inl fun y hy => ht.mono fun x hx => le_of_eq ((hc y hy).trans (hc x hx).symm)
  · rcases hdir with h | h
    · exact Or.inr fun y hy => (ht.and (h y hy)).mono fun x hx => (hinc hx.1 hy hx.2).le
    · exact Or.inl fun y hy => (ht.and (h y hy)).mono fun x hx => (hinc hy hx.1 hx.2).le
  · rcases hdir with h | h
    · exact Or.inl fun y hy => (ht.and (h y hy)).mono fun x hx => (hdec hx.1 hy hx.2).le
    · exact Or.inr fun y hy => (ht.and (h y hy)).mono fun x hx => (hdec hy hx.1 hx.2).le

/-- A definable scalar function on an interval is piecewise continuous and
monotone and admits all extended one-sided limits along its domain. -/
theorem monotonicity_and_one_sided_limits : monotonicityAndLimitsStatement.{u,v,w} := by
  intro F _ _ _ _ E ho s f _ hg
  have hp := finite_monotone_partition E ho hg
  refine ⟨hp, ?_⟩
  obtain ⟨cuts, _, hpieces⟩ := hp
  intro a b hne hsub
  let I := openInterval a b
  have hdI : Definable₁ E I := definable_openInterval E a b
  have hoI : OrdConnected I := openInterval_ordConnected a b
  obtain ⟨c, hc, hcl, hcsub⟩ :=
    initial_tail (I := I) hne (fun _ hx => openInterval_exists_lt hx) cuts
  obtain ⟨d, hd, hdr, hdsub⟩ :=
    @initial_tail (Fᵒᵈ) (OrderDual.instLinearOrder F) I hne
      (fun x hx => by
        change ∃ y : F, y ∈ I ∧ OrderDual.ofDual x < y
        exact openInterval_exists_gt (F := F) (a := a) (b := b) hx) cuts
  change OrderDual.ofDual d ∈ I at hd
  change (I ∩ Ioi (OrderDual.ofDual d)).Nonempty at hdr
  change I ∩ Ioi (OrderDual.ofDual d) ⊆ I \ (cuts : Set F) at hdsub
  have hsL : I ∩ Iio c ⊆ s \ (cuts : Set F) := fun x hx =>
    ⟨hsub (hcsub hx).1, (hcsub hx).2⟩
  have hsR : I ∩ Ioi (OrderDual.ofDual d) ⊆ s \ (cuts : Set F) := fun x hx =>
    ⟨hsub (hdsub hx).1, (hdsub hx).2⟩
  have hL : ∀ᶠ x in lowerEndpointFilter a b, x ∈ I ∩ Iio c :=
    (show ∀ᶠ x in lowerEndpointFilter a b, x ∈ I from
      (eventually_mem_principal I).filter_mono inf_le_right).and (eventually_lt_lowerEndpoint hc)
  have hR : ∀ᶠ x in upperEndpointFilter a b, x ∈ I ∩ Ioi (OrderDual.ofDual d) :=
    (show ∀ᶠ x in upperEndpointFilter a b, x ∈ I from
      (eventually_mem_principal I).filter_mono inf_le_right).and (eventually_gt_upperEndpoint hd)
  obtain ⟨l, hl⟩ := limit_on_partition_piece (t := I ∩ Iio c) ho hg
    (dAnd hdI (dIio E c)) (hsL.trans sdiff_subset) hcl
    (hpieces _ hcl (hoI.inter ordConnected_Iio) hsL).2 hL
    (Or.inl fun _ hx => eventually_lt_lowerEndpoint hx.1)
  obtain ⟨r, hr⟩ := limit_on_partition_piece (F := F) (t := I ∩ Ioi (OrderDual.ofDual d)) ho hg
    (dAnd hdI (dIoi' E (OrderDual.ofDual d)))
    (hsR.trans sdiff_subset) hdr
    (hpieces _ hdr (hoI.inter ordConnected_Ioi) hsR).2 hR
    (Or.inr fun _ hx => eventually_gt_upperEndpoint hx.1)
  exact ⟨l, r, hl, hr⟩

end EndpointLimits

end JointGeometry.GEO13
