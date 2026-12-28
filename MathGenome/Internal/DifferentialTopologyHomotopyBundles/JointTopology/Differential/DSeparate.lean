import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSeparate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMorseOpen
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFamily
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Separation
open SmoothManifolds MorseData MorseOpen Filter Topology Set
open private partialContinuous from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFamily
open private regular from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMorseOpen
noncomputable section
universe u v
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {f : Functions S} {ι : Type v} [Fintype ι]

private def perturb (f : Functions S) (b : ι → Functions S) (t : ι → ℝ) : Functions S :=
  ⟨fun x => f.val x + ∑ i, t i * (b i).val x, by
    apply scalarContDiff_add f.property
    simpa only [finsum_eq_sum_of_fintype] using
      (scalarContDiff_finsum (f := fun i x => t i * (b i).val x)
        (fun i => scalarContDiff_mul (scalarContDiff_const _ _ _) (b i).property)
        (locallyFinite_of_finite _))⟩

private lemma localJet (b : ι → Functions S) {x : M} {c : ModelChart n a M}
    {g : Euclidean n → ℝ} (hg : IsChartExtension S f.val x c g)
    (j : ℕ) {V : Set (M × (Euclidean n [×j]→L[ℝ] ℝ))} (hv : IsOpen V)
    (hx : (x, iteratedFDeriv ℝ j g (c x).val) ∈ V) :
    ∀ᶠ y : (ι → ℝ) × M in 𝓝 (0,x), ∃ G,
      IsChartExtension S (perturb f b y.1).val y.2 c G ∧
      (y.2, iteratedFDeriv ℝ j G (c y.2).val) ∈ V := by
  obtain ⟨hc,hcx,U,ho,hu,hs,he⟩ := hg
  choose A ha hxa B hb hbe using fun i =>
    ((scalarContDiffAt_iff _ _ _ _).mp ((b i).property x)).2 c hc hcx
  let D := U ∩ ⋂ i, A i
  have hd : IsOpen D := ho.inter (isOpen_iInter_of_finite ha)
  have hxd : (c x).val ∈ D := ⟨hu,mem_iInter.mpr hxa⟩
  let P := Fin (Fintype.card ι) → ℝ
  let e := Fintype.equivFin ι
  let G : P × Euclidean n → ℝ := fun z => g z.2 + ∑ i, z.1 (e i) * B i z.2
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G (Prod.snd ⁻¹' D) := by
    apply ContDiffOn.add (hs.comp contDiff_snd.contDiffOn (fun _ h => h.1))
    apply ContDiffOn.sum
    intro i _
    exact ((contDiff_apply ℝ (fun _ : Fin (Fintype.card ι) => ℝ) (e i)).comp
      contDiff_fst).contDiffOn.mul ((hb i).comp contDiff_snd.contDiffOn
        (fun _ h => mem_iInter.mp h.2 i))
  let L : (ι → ℝ) × M → P × Euclidean n := fun y => (fun k => y.1 (e.symm k), (c y.2).val)
  have hl : ContinuousAt L (0,x) :=
    (continuous_pi fun k => (continuous_apply (e.symm k)).comp continuous_fst).continuousAt.prodMk
      (continuous_subtype_val.continuousAt.comp ((c.continuousAt hcx).comp continuousAt_snd))
  have hj := (partialContinuous (z := L (0,x)) (hd.preimage continuous_snd) hG hxd j).comp
    (f := L) hl
  have h0 : (fun z => G ((L (0,x)).1,z)) = g := by funext z; simp [G,L]
  have hm := (continuousAt_snd.prodMk hj).eventually
    (hv.mem_nhds (by change (x,iteratedFDeriv ℝ j (fun z => G ((L (0,x)).1,z)) (c x).val) ∈ V
                     rwa [h0]))
  have eq : ∀ᶠ q in 𝓝 x, g (c q).val = f.val q ∧ ∀ i, B i (c q).val = (b i).val q :=
    he.and (eventually_all.mpr hbe)
  filter_upwards [hm, hl.snd (hd.mem_nhds hxd), continuousAt_snd (p := ((0 : ι → ℝ),x))
    (Filter.inter_mem (c.open_source.mem_nhds hcx) (eventually_eventually_nhds.mpr eq))] with y hy hD hq
  refine ⟨fun z => G ((L y).1,z), ⟨hc,hq.1,D,hd,hD,
    hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h), ?_⟩, hy⟩
  filter_upwards [show ∀ᶠ q in 𝓝 y.2, g (c q).val = f.val q ∧
    ∀ i, B i (c q).val = (b i).val q from hq.2] with q h
  simp [G,L,perturb,h.1,h.2]

private lemma uniform {P : Type v} [TopologicalSpace P] {p : P} {K : Set M}
    (hk : IsCompact K) (R : P → M → Prop)
    (h : ∀ x ∈ K, ∀ᶠ y : P × M in 𝓝 (p,x), R y.1 y.2) :
    ∀ᶠ t in 𝓝 p, ∀ x ∈ K, R t x := by
  have sub : ({p} : Set P) ×ˢ K ⊆ interior {y : P × M | R y.1 y.2} := by
    rintro ⟨q,x⟩ ⟨hq,hx⟩
    change q = p at hq
    subst q
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨U,V,ho,_,hu,hv,hw⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior sub
  filter_upwards [ho.mem_nhds (hu (mem_singleton p))] with t ht
  intro x hx
  have H := interior_subset (hw (show (t,x) ∈ U ×ˢ V from ⟨ht,hv hx⟩))
  exact H

private theorem tendstoPerturb (f : Functions S) (b : ι → Functions S) :
    Tendsto (perturb f b) (𝓝 0) (@nhds _ (scalarSmoothTopology S) f) := by
  unfold scalarSmoothTopology
  apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
  rintro _ ⟨c,hc,K,hk,_,j,V,hv,rfl⟩ hf
  apply uniform hk (fun t x => ∃ G, IsChartExtension S (perturb f b t).val x c G ∧
    (x, iteratedFDeriv ℝ j G (c x).val) ∈ V)
  intro x hx
  obtain ⟨g,hg,hm⟩ := hf x hx
  exact localJet b hg j hv hm

private lemma regularAway (f : Functions S) (b : ι → Functions S) {K : Set M}
    (hk : IsCompact K) (hr : ∀ x ∈ K, ¬ IsCritical S f.val x) :
    ∀ᶠ t in 𝓝 0, ∀ x ∈ K, ¬ IsCritical S (perturb f b t).val x := by
  apply uniform hk (fun t x => ¬ IsCritical S (perturb f b t).val x)
  intro x hx
  obtain ⟨c,g,hg⟩ := extension f x
  let V : Set (M × (Euclidean n [×1]→L[ℝ] ℝ)) := {z | 0 < ‖z.2‖}
  have hv : IsOpen V := isOpen_lt continuous_const continuous_snd.norm
  have hm : (x, iteratedFDeriv ℝ 1 g (c x).val) ∈ V := by
    change 0 < ‖iteratedFDeriv ℝ 1 g (c x).val‖
    rw [norm_iteratedFDeriv_one, norm_pos_iff]
    exact fun h => hr x hx ⟨c,g,hg,h⟩
  filter_upwards [localJet b hg 1 hv hm] with y hy
  obtain ⟨G,hG,hV⟩ := hy
  apply regular hG
  change 0 < ‖iteratedFDeriv ℝ 1 G (c y.2).val‖ at hV
  rwa [norm_iteratedFDeriv_one, norm_pos_iff] at hV

private lemma translate {F H : M → ℝ} {x : M} {r : ℝ}
    (he : ∀ᶠ y in 𝓝 x, H y = F y + r)
    {c : ModelChart n a M} {g : Euclidean n → ℝ}
    (hg : IsCriticalChart S F x c g) :
    IsCriticalChart S H x c (fun z => g z + r) ∧
    chartHessian (fun z => g z + r) (c x).val = chartHessian g (c x).val := by
  obtain ⟨⟨hc,hx,U,ho,hu,hs,h⟩,hd⟩ := hg
  refine ⟨⟨⟨hc,hx,U,ho,hu,hs.add contDiffOn_const,?_⟩,?_⟩,?_⟩
  · filter_upwards [he,h] with y hy hy'
    exact (congrArg (· + r) hy').trans hy.symm
  · rwa [fderiv_add_const]
  · have e : fderiv ℝ (fun z => g z + r) = fderiv ℝ g := by
      funext z; rw [fderiv_add_const]
    rw [chartHessian,e]
    rfl

private lemma indexTranslate {F H : M → ℝ} {x : M} {r : ℝ} {k : ℕ}
    (he : ∀ᶠ y in 𝓝 x, H y = F y + r) (hi : HasIndex S F x k) :
    HasIndex S H x k := by
  obtain ⟨c,g,A,⟨hg,hA⟩,ha⟩ := hi
  obtain ⟨h,e⟩ := translate he hg
  exact ⟨c,_,A,⟨h,hA.trans e.symm⟩,ha⟩

private lemma distinct (v : ι → ℝ) (R : (ι → ℝ) → Prop) (hr : ∀ᶠ t in 𝓝 0, R t) :
    ∃ t, R t ∧ Function.Injective (fun i => v i + t i) := by
  let d : ι → ℝ := fun i => ((Fintype.equivFin ι i).val : ℝ)
  have hd : Function.Injective d := fun i j h =>
    (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective (R := ℝ) h))
  have ht : Tendsto (fun a : ℝ => fun i => a * d i) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa using ((show Tendsto (fun a : ℝ => a) (𝓝[≠] 0) (𝓝 0) from
      nhdsWithin_le_nhds).mul_const (d i))
  have hi : ∀ᶠ a : ℝ in 𝓝[≠] 0, ∀ i j, i ≠ j → v i + a * d i ≠ v j + a * d j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    by_cases e : v i = v j
    · filter_upwards [self_mem_nhdsWithin] with a ha
      intro _ eq
      rw [e] at eq
      exact h (hd (mul_left_cancel₀ (show a ≠ 0 from ha) (add_left_cancel eq)))
    have hc : Continuous (fun a : ℝ => (v i + a * d i, v j + a * d j)) := by fun_prop
    have hn := hc.continuousWithinAt (x := 0) (s := ({0} : Set ℝ)ᶜ)
    filter_upwards [hn.eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds
      (by simpa using e))] with a ha
    exact fun _ => ha
  obtain ⟨a,ha,h⟩ := ((ht.eventually hr).and hi).exists
  exact ⟨_,ha,fun i j hij => by_contra fun hne => h i j hne hij⟩

private lemma cutoffs (f : Functions S) (U : Points S f → Set M)
    (hu : ∀ i, U i ∈ 𝓝 i.val) (hi : ∀ x, IsCritical S f.val x → x ∉ boundary S) :
    ∀ i : Points S f, ∃ b : Functions S, tsupport b.val ⊆ U i ∧
      ∃ V : Set M, IsOpen V ∧ i.val ∈ V ∧ V ⊆ U i ∧ ∀ x ∈ V, b.val x = 1 := by
  intro i
  let A := interior (U i) ∩ (boundary S)ᶜ
  have ha : IsOpen A := isOpen_interior.inter (isClosed_intrinsicBoundary S).isOpen_compl
  have h : i.val ∈ A := ⟨mem_interior_iff_mem_nhds.mpr (hu i),hi _ i.property⟩
  obtain ⟨b,hs,_,hb,V,hv,hx,he⟩ := Differential.fixedCutoff S {i.val} A
    isCompact_singleton ha (singleton_subset_iff.mpr h)
  exact ⟨⟨_,hs⟩,fun _ hy => interior_subset (hb hy).1,V ∩ A,hv.inter ha,
    ⟨hx (mem_singleton _),h⟩,fun _ hy => interior_subset hy.2.1,fun _ hy => he _ hy.1⟩

private lemma supportPerturb (f : Functions S) (b : ι → Functions S) (t : ι → ℝ)
    (U : ι → Set M) (hu : ∀ i, tsupport (b i).val ⊆ U i) :
    tsupport (fun x => (perturb f b t).val x - f.val x) ⊆ ⋃ i, U i := by
  apply Subset.trans _ (iUnion_mono hu)
  apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  intro x hx
  by_contra h
  have hz (i : ι) : (b i).val x = 0 := by
    by_contra hn
    exact h (mem_iUnion.mpr ⟨i,subset_closure hn⟩)
  exact hx (by simp [perturb,hz])

private lemma preserved {g : Functions S} (hf : IsMorse S f.val)
    (V : Points S f → Set M) (ho : ∀ i, IsOpen (V i)) (hv : ∀ i, i.val ∈ V i)
    (t : Points S f → ℝ) (he : ∀ i, ∀ x ∈ V i, g.val x = f.val x + t i)
    (hr : ∀ x ∈ (⋃ i, V i)ᶜ, ¬ IsCritical S g.val x) :
    IsMorse S g.val ∧ (∀ x, IsCritical S g.val x ↔ IsCritical S f.val x) ∧
    (∀ x k, HasIndex S g.val x k ↔ HasIndex S f.val x k) := by
  have back (x) (hx : IsCritical S g.val x) : IsCritical S f.val x := by
    have h : x ∈ ⋃ i, V i := by by_contra hn; exact hr x hn hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have e : ∀ᶠ y in 𝓝 x, f.val y = g.val y + -t i := by
      filter_upwards [(ho i).mem_nhds hi] with y hy
      simp [he i y hy]
    obtain ⟨c,G,hG⟩ := hx
    exact ⟨c,_,(translate e hG).1⟩
  have germ (x) (hx : IsCritical S f.val x) :
      ∀ᶠ y in 𝓝 x, g.val y = f.val y + t ⟨x,hx⟩ := by
    filter_upwards [(ho ⟨x,hx⟩).mem_nhds (hv _)] with y hy
    exact he _ y hy
  refine ⟨⟨g.property,?_⟩,fun x => ⟨back x,?_⟩,fun x k => ⟨?_,?_⟩⟩
  · intro x hx
    have h := back x hx
    obtain ⟨c,G,A,⟨hG,ha⟩,hn⟩ := hf.2 x h
    obtain ⟨hg,e⟩ := translate (germ x h) hG
    exact ⟨c,_,A,⟨hg,ha.trans e.symm⟩,hn⟩
  · intro hx
    have e := germ x hx
    obtain ⟨c,G,hG⟩ := hx
    exact ⟨c,_,(translate e hG).1⟩
  · rintro h
    obtain ⟨c,G,A,hG,_⟩ := id h
    have hx := back x ⟨c,G,hG.1⟩
    refine indexTranslate (r := -t ⟨x,hx⟩) ?_ h
    filter_upwards [germ x hx] with y hy
    simp [hy]
  · intro h
    have hx : IsCritical S f.val x := by
      obtain ⟨c,G,A,hG,_⟩ := h
      exact ⟨c,G,hG.1⟩
    exact indexTranslate (germ x hx) h

/-- Independent changes of critical values, with fixed germs modulo constants. -/
theorem separate : separateType.{u} := by
  classical
  intro n a M _ _ S f hf hi U hu hd W hw
  let : Fintype (Points S f) := (finiteCritical S f.val hf).fintype
  choose b hb V ho hv hsub hone using cutoffs f U hu hi
  have eq (t : Points S f → ℝ) (i : Points S f) (x : M) (hx : x ∈ V i) :
      (perturb f b t).val x = f.val x + t i := by
    change f.val x + ∑ j, t j * (b j).val x = _
    rw [Finset.sum_eq_single i, hone i x hx,mul_one]
    · intro j _ hji
      have hz : (b j).val x = 0 := by
        by_contra h
        exact disjoint_left.mp (hd hji) (hb j (subset_closure h)) (hsub i hx)
      rw [hz,mul_zero]
    · simp
  have hr : ∀ x ∈ (⋃ i, V i)ᶜ, ¬ IsCritical S f.val x :=
    fun x hx h => hx (mem_iUnion.mpr ⟨⟨x,h⟩,hv _⟩)
  have hk := (isOpen_iUnion ho).isClosed_compl.isCompact
  have hall : ∀ᶠ t : Points S f → ℝ in 𝓝 0, ∃ g ∈ W, Shift S f U t g := by
    filter_upwards [(tendstoPerturb f b) hw,regularAway f b hk hr] with t ht ht'
    obtain ⟨hm,hc,hk'⟩ := preserved (g := perturb f b t) hf V ho hv t (eq t) ht'
    refine ⟨_,ht,hm,supportPerturb f b t U hb,?_,hc,hk'⟩
    intro i
    filter_upwards [(ho i).mem_nhds (hv i)] with y hy
    exact eq t i y hy
  refine ⟨hall,?_⟩
  obtain ⟨t,⟨g,hg,h⟩,hinj⟩ := distinct (fun i : Points S f => f.val i.val) _ hall
  refine ⟨t,g,hg,h,?_⟩
  have e (i : Points S f) : g.val i.val = f.val i.val + t i :=
    (h.2.2.1 i).self_of_nhds
  intro x hx y hy he
  let i : Points S f := ⟨x,(h.2.2.2.1 x).mp hx⟩
  let j : Points S f := ⟨y,(h.2.2.2.1 y).mp hy⟩
  exact congrArg Subtype.val (hinj (a₁ := i) (a₂ := j) ((e i).symm.trans (he.trans (e j))))
end
end JointTopology.Separation
