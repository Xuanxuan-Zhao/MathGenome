import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMorseFilter
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Set.Card

namespace JointTopology.MorseFilter
open SmoothManifolds ModelData MorseData HandleData Set Filter Topology
noncomputable section
universe u
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {f : M → ℝ}

private theorem cont (h : IsSmoothReal S f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (continuous_apply (0 : Fin 1)).continuousAt.comp (h x).1

private theorem reg (h : IsSmoothReal S f) {t : ℝ}
    (ht : ∀ x ∈ level f t, ¬ IsCritical S f x) : IsRegularLevel S f t := by
  intro x hx
  obtain ⟨c,hc,hs⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨U,ho,hu,F,hF,he⟩ := (h x).2 c hc hs
  have ex : IsChartExtension S f x c (fun z => F z 0) := by
    refine ⟨hc,hs,U,ho,hu,(contDiffOn_pi.mp hF) 0,?_⟩
    exact he.mono fun y hy => congrFun hy 0
  exact ⟨c,_,ex,fun hz => ht x hx ⟨c,_,ex,hz⟩⟩

private theorem gap {s : Set M} (hs : IsCompact s) (hc : Continuous f)
    (hp : ∀ x ∈ s, 0 < f x) : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ s, d ≤ f x := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · exact ⟨1,one_pos,by simp⟩
  obtain ⟨x,hx,hm⟩ := hs.exists_isMinOn hne hc.continuousOn
  exact ⟨_,hp x hx,fun _ hy => hm hy⟩

private theorem build (hm : IsMorse S f) (hs : Separated S f)
    {b : ℝ} (hb : ∀ x, IsCritical S f x → f x < b)
    {bound : M → ℝ} (hd : ∀ x, IsCritical S f x → 0 < bound x)
    (s : Set M) (l : ℝ) (hl : l < b)
    (eq : ∀ x, x ∈ s ↔ IsCritical S f x ∧ l ≤ f x)
    (strict : ∀ x ∈ s, l < f x) :
    ∃ L : List (M × ℕ), (L.map Prod.fst).Nodup ∧
      (∀ x, x ∈ L.map Prod.fst ↔ x ∈ s) ∧ Steps S f bound b l L := by
  have fin := hs.1.subset (show s ⊆ {p | IsCritical S f p} from fun x hx => ((eq x).mp hx).1)
  have rl : IsRegularLevel S f l := by
    apply reg hm.1
    intro x (hx : f x = l) h
    exact (strict x ((eq x).mpr ⟨h,hx.ge⟩)).ne hx.symm
  rcases s.eq_empty_or_nonempty with he|hne
  · refine ⟨[],by simp,by simp [he],.finish hl rl (reg hm.1 ?_) ?_⟩
    · intro x (hx : f x = b) h
      exact (hb x h).ne hx
    · intro x hx h
      exact Set.notMem_empty x (he ▸ (eq x).mpr ⟨h,hx.1⟩)
  obtain ⟨p,hp,hmin⟩ := fin.isCompact.exists_isMinOn hne (cont hm.1).continuousOn
  have cp := ((eq p).mp hp).1
  let t := s \ {p}
  have sub : t ⊂ s := ⟨sdiff_subset,fun h => (h hp).2 rfl⟩
  obtain ⟨d,hpos,hsep⟩ := gap (fin.subset sub.1).isCompact
    ((cont hm.1).sub continuous_const (g := fun _ => f p)) (by
      intro x hx
      exact sub_pos.mpr (lt_of_le_of_ne (hmin hx.1)
        (fun e => hx.2 (hs.2 ((eq x).mp hx.1).1 cp e.symm))))
  obtain ⟨r,hr,hsmall⟩ := exists_between (lt_min (hd p cp)
    (lt_min hpos (lt_min (sub_pos.mpr (strict p hp)) (sub_pos.mpr (hb p cp)))))
  simp only [lt_min_iff] at hsmall
  obtain ⟨hrb,hrd,hrl,hru⟩ := hsmall
  have far : ∀ x ∈ t, f p + r < f x := by
    intro x hx
    have h : d ≤ f x - f p := hsep x hx
    linarith
  have ht : ∀ x, x ∈ t ↔ IsCritical S f x ∧ f p + r ≤ f x := by
    intro x
    constructor
    · exact fun hx => ⟨((eq x).mp hx.1).1,(far x hx).le⟩
    · rintro ⟨hc,hx⟩
      refine ⟨(eq x).mpr ⟨hc,by linarith⟩,?_⟩
      rintro (e : x = p)
      rw [e] at hx
      linarith
  have dec := ncard_lt_ncard sub fin
  obtain ⟨L,hn,hL,hst⟩ := build hm hs hb hd t (f p + r) (by linarith) ht far
  have free : ∀ x ∈ slab f l (f p - r), ¬ IsCritical S f x := by
    intro x hx hc
    have h : f p ≤ f x := hmin ((eq x).mpr ⟨hc,hx.1⟩)
    linarith [show f x ≤ f p - r from hx.2]
  obtain ⟨c,g,H,hH,_⟩ := hm.2 p cp
  refine ⟨(p,negativeIndex H) :: L, ?_, ?_, .next hr hrb (by linarith) (by linarith)
    rl (reg hm.1 ?_) free cp ⟨c,g,H,hH,rfl⟩ ?_ hst⟩
  · simp [hL,t,hn]
  · intro x
    simp only [List.map_cons,List.mem_cons,hL]
    by_cases h : x = p <;> simp [t,h,hp]
  · intro x (hx : f x = f p - r)
    exact free x ⟨by linarith,hx.le⟩
  · intro x hx hc
    by_contra h
    exact (far x ⟨(eq x).mpr ⟨hc,le_trans (by linarith : l ≤ f p - r) hx.1⟩,h⟩).not_ge hx.2
termination_by s.ncard

private theorem assemble [CompactSpace M] (hm : IsMorse S f) (hs : Separated S f)
    {l b : ℝ} (hl : l < b) (low : ∀ x, IsCritical S f x → l < f x)
    (high : ∀ x, IsCritical S f x → f x < b)
    (dis : Disjoint (slab f l b) (boundary S)) : Filtration S f l b := by
  refine ⟨(isClosed_Icc.preimage (cont hm.1)).isCompact,dis,?_⟩
  intro bound hd
  exact build hm hs high hd {x | IsCritical S f x} l hl
    (fun x => ⟨fun h => ⟨h,(low x h).le⟩,And.left⟩) low

theorem closedFiltration : closedType.{u} := by
  intro n W g hm hs
  let := W.closed.1
  have hc := isCompact_range (cont hm.1)
  obtain ⟨a,ha⟩ := hc.bddBelow
  obtain ⟨b,hb⟩ := hc.bddAbove
  have lo (x) : a - 1 < g x := by linarith [show a ≤ g x from ha (mem_range_self x)]
  have hi (x) : g x < max b a + 1 := by
    linarith [show g x ≤ b from hb (mem_range_self x),le_max_left b a]
  refine ⟨a-1,max b a+1, Set.eq_empty_of_forall_notMem (fun x => (lo x).not_ge),
    Set.eq_univ_of_forall (fun x => (hi x).le),Set.eq_empty_of_forall_notMem
    (fun x => (hi x).ne),assemble hm hs (by linarith [le_max_right b a])
    (fun x _ => lo x) (fun x _ => hi x) ?_⟩
  rw [show boundary W.smooth = ∅ from W.closed.2]
  exact disjoint_empty _

variable {D : Closed.{u} n} {W : Body.{u} (n+1)} {i : D.X → W.X}
    {J : Collar D.smooth W i} {g : W.X → ℝ}

private theorem truncateEnd [CompactSpace W.X] (h : EndFormula J g)
    (hc : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, t < e → Truncated J g t := by
  obtain ⟨hz,d,hd,hj⟩ := h
  let U := {z : D.X × Ico (0:ℝ) J.width | z.2.val < d}
  have ho : IsOpen (J.j '' U) := J.product.1.isOpenMap _
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  obtain ⟨r,hr,hh⟩ := gap ho.isClosed_compl.isCompact hc (by
    intro x hx
    apply lt_of_le_of_ne (hn x)
    intro eq
    have hx0 : x ∈ level g 0 := eq.symm
    rw [hz] at hx0
    obtain ⟨y,rfl⟩ := hx0
    exact hx ⟨(y,⟨0,le_rfl,J.pos⟩),hd,J.base y⟩)
  refine ⟨_,lt_min J.pos (lt_min hd hr),?_⟩
  intro t ht
  rw [lt_min_iff,lt_min_iff] at ht
  refine ⟨ht.1,Set.Subset.antisymm ?_ ?_,fun z hz' => hj z (hz'.trans_lt ht.2.1)⟩
  · intro x (hx : g x ≤ t)
    have mem : x ∈ J.j '' U := by
      by_contra hn'
      exact ht.2.2.not_ge ((hh x hn').trans hx)
    obtain ⟨z,hz',rfl⟩ := mem
    rw [hj z hz'] at hx
    exact ⟨z,hx,rfl⟩
  · rintro _ ⟨z,hz',rfl⟩
    exact (hj z (lt_of_le_of_lt hz' ht.2.1)).le.trans hz'

private theorem endRegular (h : EndFormula J g) (x : W.X) (hx : g x = 0) :
    ¬ IsCritical W.smooth g x := by
  obtain ⟨hz,d,hd,hj⟩ := h
  obtain ⟨y,rfl⟩ := (show x ∈ range i from hz ▸ (show x ∈ level g 0 from hx))
  rintro ⟨c,G,⟨hc,hs,U,ho,hu,hG,he⟩,hzero⟩
  let I := Ico (0:ℝ) J.width
  have h0 : (0:ℝ) ∈ I := ⟨le_rfl,J.pos⟩
  let s := {v : Euclidean 1 | v 0 ∈ I}
  let z : s := ⟨0,h0⟩
  let P : s → D.X × I := fun v => (y,⟨v.val 0,v.property⟩)
  have plot : pair (charts D.smooth) (ambient Subtype.val) s P z := by
    refine ⟨⟨continuousAt_const,?_⟩,?_⟩
    · intro e _ _
      exact ⟨univ,isOpen_univ,mem_univ _,fun _ => (e y).val,contDiffOn_const,EventuallyEq.rfl⟩
    · exact ⟨univ,isOpen_univ,mem_univ _,fun v => v 0, (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn,EventuallyEq.rfl⟩
  have H := (J.product.2 (P z) 1 s P z rfl).mp plot
  have base : (J.j ∘ P) z = i y := J.base y
  obtain ⟨V,hV,hzV,F,hF,hfe⟩ := H.2 c hc (base.symm ▸ hs)
  have hv : F 0 = (c (i y)).val := by
    change F z.val = _
    rw [hfe.eq_of_nhds]
    exact congrArg (fun w => (c w).val) base
  let L : ℝ → Euclidean 1 := fun t _ => t
  let A : I → s := fun t => ⟨L t.val,t.property⟩
  have hL : ContDiff ℝ (⊤ : ℕ∞) L := contDiff_pi.mpr fun _ => contDiff_id
  have ha : Continuous A := (hL.continuous.comp continuous_subtype_val).subtype_mk _
  have E : (fun v : s => G (F v.val)) =ᶠ[𝓝 z] fun v => v.val 0 := by
    rw [← base] at he
    have ht : ∀ᶠ v : s in 𝓝 z, v.val 0 < d :=
      (show Continuous (fun v : s => v.val 0) from (continuous_apply _).comp continuous_subtype_val).continuousAt (x := z) (Iio_mem_nhds (show z.val 0 < d from hd))
    filter_upwards [hfe,H.1.eventually he,ht] with v h1 h2 h3
    exact (congrArg G h1).trans (h2.trans (hj (P v) h3))
  have E' : (G ∘ (F ∘ L)) =ᶠ[𝓝[I] (0:ℝ)] id := by
    rw [nhdsWithin_eq_map_subtype_coe h0]
    exact (ha.continuousAt (x := (⟨0,h0⟩ : I))).eventually E
  have dg : HasFDerivAt G (0 : Euclidean (n+1) →L[ℝ] ℝ) ((F ∘ L) 0) := by
    change HasFDerivAt G _ (F 0)
    rw [hv,← hzero]
    exact ((hG.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have df : DifferentiableAt ℝ (F ∘ L) 0 :=
    ((hF.contDiffAt (hV.mem_nhds hzV)).differentiableAt (by simp)).comp 0 (hL.differentiable (by simp) 0)
  have der : HasDerivAt (G ∘ (F ∘ L)) 0 0 := dg.comp_hasDerivAt 0 df.hasDerivAt
  have du := uniqueDiffOn_Ico 0 J.width 0 h0
  have hid : HasDerivWithinAt (id : ℝ → ℝ) 0 I 0 :=
    der.hasDerivWithinAt.congr_of_eventuallyEq E'.symm (E'.symm.eq_of_nhdsWithin h0)
  exact zero_ne_one ((hid.derivWithin du).symm.trans
    ((hasDerivAt_id (0:ℝ)).hasDerivWithinAt.derivWithin du))

private theorem reflectCritical {x : M} (h : IsCritical S f x) :
    IsCritical S (fun y => 1 - f y) x := by
  obtain ⟨c,G,⟨hc,hs,U,ho,hu,hG,he⟩,hz⟩ := h
  refine ⟨c,fun z => 1 - G z,⟨hc,hs,U,ho,hu,contDiffOn_const.sub hG,?_⟩,?_⟩
  · exact he.mono fun y hy => congrArg (fun v : ℝ => 1 - v) hy
  · rw [fderiv_const_sub,hz,neg_zero]

theorem relativeFiltration : relativeType.{u} := by
  intro n A B C K f hm hs hr hleft hright ε hε
  let := C.compact
  have hc := cont hm.1
  have hc' : Continuous (fun x => 1 - f x) := continuous_const.sub hc
  obtain ⟨a,ha,hl⟩ := truncateEnd hleft hc (fun x => (hr x).1)
  obtain ⟨b,hb,hu⟩ := truncateEnd hright hc' (fun x => sub_nonneg.mpr (hr x).2)
  obtain ⟨r,hrp,hmin⟩ := gap hs.1.isCompact hc (by
    intro x hx
    exact lt_of_le_of_ne (hr x).1 (fun e => endRegular hleft x e.symm hx))
  obtain ⟨s,hsp,hmax⟩ := gap hs.1.isCompact hc' (by
    intro x hx
    exact lt_of_le_of_ne (sub_nonneg.mpr (hr x).2)
      (fun e => endRegular hright x e.symm (reflectCritical hx)))
  obtain ⟨t,ht,hts⟩ := exists_between (lt_min hε (lt_min ha (lt_min hb
    (lt_min hrp (lt_min hsp (show (0:ℝ) < 1/2 by norm_num))))))
  simp only [lt_min_iff] at hts
  obtain ⟨he,hta,htb,htr,hts',half⟩ := hts
  have lt : t < 1 - t := by linarith
  refine ⟨t,ht,he,lt,hl t hta,hu t htb,assemble hm hs lt
    (fun x hx => htr.trans_le (hmin x hx)) ?_ ?_⟩
  · intro x hx
    have h : s ≤ 1 - f x := hmax x hx
    linarith
  · apply Set.disjoint_left.mpr
    intro x hx hbd
    have hmem : (⟨x,hbd⟩ : boundary C.W.smooth) ∈
        range C.incoming.incl ∪ range C.outgoing.incl := by rw [C.cover]; trivial
    rcases hmem with h|h
    · have h0 : x ∈ level f 0 := by
        rw [hleft.1]
        obtain ⟨y,hy⟩ := h
        exact ⟨y,congrArg Subtype.val hy⟩
      exact ht.not_ge (le_trans hx.1 (show f x = 0 from h0).le)
    · have h1 : x ∈ level (fun y => 1 - f y) 0 := by
        rw [hright.1]
        obtain ⟨y,hy⟩ := h
        exact ⟨y,congrArg Subtype.val hy⟩
      linarith [show 1 - f x = 0 from h1,show f x ≤ 1 - t from hx.2]

end
end JointTopology.MorseFilter
