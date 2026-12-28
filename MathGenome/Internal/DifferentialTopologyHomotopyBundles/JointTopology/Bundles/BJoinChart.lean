import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BJoinChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BJoin
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BWeight

noncomputable section
namespace JointTopology.Bundles
open Specs.Geo0702.Core.Principal TopologicalSpace Topology Filter
universe u v
variable {G : Type u} [TopologicalSpace G]

namespace EG

theorem continuous_weight (i : ℕ+) : Continuous (fun x : EG G => x.weight i) := by
  exact continuous_def.mpr fun U hU =>
    isOpen_generateFrom_of_mem (g := subbasis G) ⟨i, .inl ⟨U, hU, rfl⟩⟩

def active (i : ℕ+) : Set (EG G) := {x | 0 < x.weight i}

theorem open_active (i : ℕ+) : IsOpen (active (G := G) i) :=
  isOpen_lt continuous_const (continuous_weight i)

def coord (i : ℕ+) (x : active (G := G) i) : G := x.val.label i x.property

theorem continuous_coord (i : ℕ+) : Continuous (coord (G := G) i) := by
  apply continuous_def.mpr
  intro V hV
  have h : IsOpen {x : EG G | ∃ p : 0 < x.weight i, x.label i p ∈ V} :=
    isOpen_generateFrom_of_mem (g := subbasis G) ⟨i, .inr ⟨V, hV, rfl⟩⟩
  convert h.preimage (continuous_subtype_val (p := fun x => x ∈ active i)) using 1
  ext x
  exact ⟨fun hx => ⟨x.property, hx⟩, fun ⟨_, hx⟩ => hx⟩

omit [TopologicalSpace G] in
theorem exists_active (x : EG G) : ∃ i, 0 < x.weight i := by
  by_contra! h
  have ht := x.total
  rw [Finset.sum_eq_zero (fun i _ => le_antisymm (h i) (x.nonneg i))] at ht
  exact zero_ne_one ht

private theorem local_eq {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {s : Set X} (hs : IsOpen s)
    {f : s → Y} (hf : Continuous f) (x y : s)
    (h : ¬ Disjoint (𝓝 x.val) (𝓝 y.val)) : f x = f y := by
  by_contra hn
  apply h
  have he (z : s) : Filter.map Subtype.val (𝓝 z) = 𝓝 z.val := hs.isOpenMap_subtype_val.map_nhds_eq
    continuous_subtype_val.continuousAt
  rw [← he x, ← he y, Filter.disjoint_map Subtype.val_injective]
  exact (hf.continuousAt (x := x)).tendsto.disjoint
    (disjoint_nhds_nhds.mpr hn) (hf.continuousAt (x := y)).tendsto

private theorem global_eq {X : Type u} [TopologicalSpace X] {x y : X}
    (h : ¬ Disjoint (𝓝 x) (𝓝 y)) {f : X → ℝ} (hf : Continuous f) : f x = f y :=
  Classical.byContradiction fun hn => h (hf.continuousAt.tendsto.disjoint
    (disjoint_nhds_nhds.mpr hn) hf.continuousAt.tendsto)

theorem hausdorff [T2Space G] : T2Space (EG G) := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hn
  by_contra h
  apply hn
  have hw : x.weight = y.weight := Finsupp.ext fun i => global_eq h (continuous_weight i)
  have hl : ∀ i (p : 0 < x.weight i) (q : 0 < y.weight i), x.label i p = y.label i q :=
    fun i p q => local_eq (open_active i) (continuous_coord i) ⟨x,p⟩ ⟨y,q⟩ h
  cases x
  cases y
  simp only at hw
  cases hw
  congr 1
  exact funext fun i => funext fun p => hl i p p

variable [Group G] [IsTopologicalGroup G]

theorem continuous_action : Continuous (fun z : EG G × G => (action G).act z.1 z.2) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨i, (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩)⟩
  · exact hU.preimage ((continuous_weight i).comp continuous_fst)
  let s : Set (EG G × G) := Prod.fst ⁻¹' active i
  have hs : IsOpen s := (open_active i).preimage continuous_fst
  have hc : Continuous (fun z : s => z.val.1.label i z.property * z.val.2) :=
    ((continuous_coord i).comp (continuous_subtype_val.fst.subtype_mk
      (fun z : s => z.property))).mul continuous_subtype_val.snd
  convert hs.isOpenMap_subtype_val _ (hV.preimage hc) using 1
  ext z
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨⟨z,p⟩, hp, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.property, hw⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem free (x : EG G) : Function.Injective ((action G).act x) := by
  obtain ⟨i, hi⟩ := exists_active x
  intro g k h
  have he : (⟨(action G).act x g, hi⟩ : active i) = ⟨(action G).act x k, hi⟩ :=
    Subtype.ext h
  exact mul_left_cancel (a := x.label i hi) (congrArg (coord i) he)

end EG

variable [Group G]

theorem EG.proj_act (x : EG G) (g : G) : EG.proj ((EG.action G).act x g) = EG.proj x :=
  Eq.symm (Quotient.sound (s := EG.orbit G) ⟨g, rfl⟩)

namespace BG
open EG

def patch (i : ℕ+) : Set (BG G) := {b | 0 < BG.weight i b}

theorem continuous_weight (i : ℕ+) : Continuous (BG.weight (G := G) i) :=
  (isQuotientMap_quotient_mk' (s := EG.orbit G)).continuous_iff.mpr (EG.continuous_weight i)

theorem open_patch (i : ℕ+) : IsOpen (patch (G := G) i) :=
  isOpen_lt continuous_const (continuous_weight i)

omit [TopologicalSpace G] in
theorem covers (b : BG G) : ∃ i, b ∈ patch i := by
  induction b using Quotient.inductionOn with
  | _ x => exact exists_active x

def restrictProj (i : ℕ+) : active (G := G) i → patch (G := G) i :=
  (patch i).restrictPreimage EG.proj

theorem quotient_patch (i : ℕ+) : IsQuotientMap (restrictProj (G := G) i) :=
  (isQuotientMap_quotient_mk' (s := EG.orbit G)).restrictPreimage_isOpen (open_patch i)

variable [IsTopologicalGroup G]

theorem normalized (i : ℕ+) :
    ∃ s : patch (G := G) i → EG G, Continuous s ∧
      ∀ x : active i, s (restrictProj i x) = (action G).act x.val (coord i x)⁻¹ := by
  let f := fun x : active (G := G) i => (action G).act x.val (coord i x)⁻¹
  have hf : Continuous f :=
    continuous_action.comp (continuous_subtype_val.prodMk (continuous_coord i).inv)
  have he : ∀ x y, restrictProj i x = restrictProj i y → f x = f y := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    have hr : (orbit G).r x y := Quotient.exact (congrArg Subtype.val h)
    obtain ⟨g,rfl⟩ := hr
    change (action G).act x (x.label i hx)⁻¹ =
      (action G).act ((action G).act x g) (x.label i hx * g)⁻¹
    rw [(action G).act_mul, mul_inv_rev, mul_inv_cancel_left]
  choose r hr using (quotient_patch (G := G) i).surjective
  have hs (x : active i) : (f ∘ r) (restrictProj i x) = f x := he _ _ (hr _)
  exact ⟨f ∘ r, (quotient_patch i).continuous_iff.mpr (by
    rw [show (f ∘ r) ∘ restrictProj i = f from funext hs]
    exact hf), hs⟩

theorem chart_exists (i : ℕ+) :
    ∃ c : PrincipalChart (EG.proj (G := G)) (action G),
      c.baseSet = patch i ∧ ∀ x : (EG.proj ⁻¹' c.baseSet),
        ∃ h : 0 < x.val.weight i, (c.trivialization x).2 = x.val.label i h := by
  obtain ⟨s,hs,he⟩ := normalized (G := G) i
  have hp (b : patch i) : EG.proj (s b) = b.val := by
    obtain ⟨x,rfl⟩ := (quotient_patch i).surjective b
    rw [he, proj_act]
    rfl
  let a : active (G := G) i → patch (G := G) i × G := fun x => (restrictProj i x, coord i x)
  let d : patch (G := G) i × G → active (G := G) i := fun z =>
    ⟨(action G).act (s z.1) z.2, by
      change EG.proj ((action G).act (s z.1) z.2) ∈ patch i
      rw [proj_act, hp]
      exact z.1.property⟩
  have hd : Continuous d :=
    (continuous_action.comp ((hs.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  have hl : Function.LeftInverse d a := by
    intro x
    apply Subtype.ext
    change (action G).act (s (restrictProj i x)) (coord i x) = x.val
    rw [he, (action G).act_mul, inv_mul_cancel, (action G).act_one]
  have hin : Function.Injective d := by
    rintro ⟨b,g⟩ ⟨c,k⟩ h
    have hh : (action G).act (s b) g = (action G).act (s c) k := congrArg Subtype.val h
    have hb := congrArg EG.proj hh
    rw [proj_act, proj_act, hp, hp] at hb
    obtain rfl : b = c := Subtype.ext hb
    rw [free _ hh]
  let e : active (G := G) i ≃ₜ patch (G := G) i × G :=
    ⟨⟨a, d, hl, fun z => hin (hl (d z))⟩,
      (quotient_patch i).continuous.prodMk (continuous_coord i), hd⟩
  exact ⟨⟨patch i, open_patch i, e, fun _ => rfl, fun _ _ _ => rfl⟩,
    rfl, fun x => ⟨x.property, rfl⟩⟩

theorem hausdorff [T2Space G] : T2Space (BG G) := by
  let := EG.hausdorff (G := G)
  apply t2Space_iff_disjoint_nhds.mpr
  intro b c hn
  by_contra h
  obtain ⟨i, hi⟩ := covers b
  have hj : c ∈ patch i := by
    change 0 < BG.weight i c
    rw [← EG.global_eq h (BG.continuous_weight i)]
    exact hi
  obtain ⟨s,hs,he⟩ := normalized (G := G) i
  have hp (z : patch i) : EG.proj (s z) = z.val := by
    obtain ⟨x,rfl⟩ := (quotient_patch i).surjective z
    rw [he, proj_act]
    rfl
  have hh := congrArg EG.proj (EG.local_eq (open_patch i) hs ⟨b,hi⟩ ⟨c,hj⟩ h)
  rw [hp,hp] at hh
  exact hn hh

omit [IsTopologicalGroup G] in
theorem numerable {ι : Type v} (e : ι ≃ ℕ+) :
    NumerableCover (fun i => patch (G := G) (e i)) := by
  let a := Equiv.pnatEquivNat.symm
  let t : ℕ → BG G → ℝ := fun n => BG.weight (a n)
  have hn (n : ℕ) (b : BG G) : 0 ≤ t n b := by
    induction b using Quotient.inductionOn with
    | _ x => exact x.nonneg (a n)
  have hf (b : BG G) : (Function.support fun n => t n b).Finite := by
    induction b using Quotient.inductionOn with
    | _ x =>
      refine (x.weight.support.finite_toSet.preimage a.injective.injOn).subset ?_
      exact fun n h => Finsupp.mem_support_iff.mpr h
  have ht (b : BG G) : ∑ᶠ n, t n b = 1 := by
    induction b using Quotient.inductionOn with
    | _ x =>
      change ∑ᶠ n, x.weight (a n) = 1
      rw [finsum_comp_equiv a (f := x.weight),
        finsum_eq_sum_of_support_subset _ (s := x.weight.support)
          (fun i h => Finsupp.mem_support_iff.mpr h)]
      exact x.total
  obtain ⟨ρ, _, _, hρ⟩ := weightPartition t (fun n => continuous_weight _) hn hf ht
  let d := e.trans a.symm
  have hsum (x : BG G) : ∑ᶠ i, ρ (d i) x = 1 := by
    rw [finsum_comp_equiv d (f := fun n => ρ n x)]
    exact ρ.sum_eq_one (Set.mem_univ x)
  let σ : PartitionOfUnity ι (BG G) Set.univ :=
    ⟨fun i => ρ (d i), ρ.locallyFinite.comp_injective d.injective,
      fun i x => ρ.nonneg _ _, fun x _ => hsum x, fun x => (hsum x).le⟩
  refine ⟨fun i => open_patch _, ?_, σ, ?_⟩
  · intro b
    obtain ⟨i,hi⟩ := covers b
    exact ⟨e.symm i, by simpa using hi⟩
  · intro i
    change tsupport (ρ (d i)) ⊆ patch (e i)
    have hh : tsupport (ρ (d i)) ⊆ patch (a (a.symm (e i))) := hρ (d i)
    rw [a.apply_symm_apply] at hh
    exact hh

end BG

theorem joinChart : Expected.joinChart.{u} := by
  intro G grp top tg sep
  refine ⟨EG.continuous_action, EG.free, EG.hausdorff, BG.hausdorff,
    BG.continuous_weight, BG.numerable (Equiv.refl ℕ+), BG.chart_exists, ?_⟩
  choose c hc using BG.chart_exists (G := G)
  let B : PrincipalBundle G (BG G) (EG G) := {
    group_topology := tg
    proj := EG.proj
    continuous_proj := EG.proj.continuous
    action := EG.action G
    continuous_action := EG.continuous_action
    proj_act := EG.proj_act
    charts := Set.range c
    covers := by
      intro b
      obtain ⟨i,hi⟩ := BG.covers b
      exact ⟨c i, ⟨i,rfl⟩, by rw [(hc i).1]; exact hi⟩ }
  refine ⟨B,rfl,rfl,ULift.{u} ℕ+, fun i => BG.patch i.down,
    BG.numerable Equiv.ulift, fun i => ⟨c i.down, (hc i.down).1⟩⟩

end JointTopology.Bundles
