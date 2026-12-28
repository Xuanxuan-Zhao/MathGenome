import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCountable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BWeight
open Set Function Filter Topology
open Specs.Geo0702.Core.Principal
namespace JointTopology.Bundles
noncomputable section
universe u v
variable {ι : Type v} {X E G : Type u} [TopologicalSpace X]
open scoped Classical
namespace Gap
variable (φ : PartitionOfUnity ι X univ)
def lo (s : Finset ι) (x : X) : ℝ :=
  if h : s.Nonempty then s.inf' h (fun i => φ i x) else 0

lemma ne (x : X) : (φ.finsupport x).Nonempty := by
  obtain ⟨i, hi⟩ := φ.exists_pos (mem_univ x)
  exact ⟨i, (φ.mem_finsupport x).2 hi.ne'⟩

def hi (s : Finset ι) (x : X) : ℝ :=
  (φ.finsupport x).sup' (ne φ x) (fun i => if i ∈ s then 0 else φ i x)

lemma hi_nn (s : Finset ι) (x : X) : 0 ≤ hi φ s x := by
  obtain ⟨i,h⟩ := ne φ x
  exact le_trans (by split <;> first | exact le_rfl | exact φ.nonneg i x)
    (Finset.le_sup' (fun j => if j ∈ s then (0:ℝ) else φ j x) h)

lemma le_hi {s : Finset ι} {i : ι} (h : i ∉ s) (x : X) : φ i x ≤ hi φ s x := by
  by_cases e : φ i x = 0
  · rw [e]; exact hi_nn φ s x
  simpa only [ite_eq_right h, hi] using Finset.le_sup' (fun j => if j ∈ s then (0:ℝ) else φ j x)
    ((φ.mem_finsupport x).2 e)

lemma hi_le {s : Finset ι} {x : X} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, i ∉ s → φ i x ≤ a) : hi φ s x ≤ a := by
  apply Finset.sup'_le
  intro i _
  split
  · exact ha
  · exact h i ‹_›

lemma lo_le {s : Finset ι} {i : ι} (h : i ∈ s) (x : X) : lo φ s x ≤ φ i x := by
  rw [lo, dite_eq_left (show s.Nonempty from ⟨i,h⟩)]
  exact Finset.inf'_le _ h

def gap (s : Finset ι) (x : X) := max 0 (lo φ s x - hi φ s x)

lemma cont (s : Finset ι) : Continuous (gap φ s) := by
  have l : Continuous (lo φ s) := by
    unfold lo
    by_cases h : s.Nonempty
    · simp only [dite_eq_left h]
      convert Continuous.finset_inf' (f := fun i => ⇑(φ i)) h (fun i _ => (φ i).continuous) using 1
      ext x; rw [Finset.inf'_apply]
    · simp [h,continuous_const]
  apply Continuous.max continuous_const
  apply l.sub
  rw [continuous_iff_continuousAt]
  intro x
  let f : ι → X → ℝ := fun i => if i ∈ s then fun _ => 0 else ⇑(φ i)
  have fc : ∀ i, Continuous (f i) := by
    intro i
    unfold f
    split
    · exact continuous_const
    · exact (φ i).continuous
  have hn := (ne φ x).mono (φ.finsupport_subset_fintsupport x)
  apply (Continuous.finset_sup' hn (fun i _ => fc i)).continuousAt.congr
  filter_upwards [φ.eventually_finsupport_subset x] with y hy
  rw [Finset.sup'_apply]
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    dsimp [f]
    split
    · exact hi_nn φ s y
    · exact le_hi φ ‹_› y
  · apply Finset.sup'_le
    intro i hi'
    simpa only [f,ite_apply] using Finset.le_sup' (fun j => f j y) (hy hi')

lemma pos {s : Finset ι} {x : X} (h : gap φ s x ≠ 0) : hi φ s x < lo φ s x := by
  by_contra! he
  exact h (max_eq_left (sub_nonpos.mpr he))

lemma sub {s : Finset ι} {x : X} (h : gap φ s x ≠ 0) : s ⊆ φ.finsupport x :=
  fun _ hi' => (φ.mem_finsupport x).2
    ((hi_nn φ s x).trans_lt ((pos φ h).trans_le (lo_le φ hi' x))).ne'


/-- Remove the lowest positive level in one step, including all its ties.
The gaps of sets containing i telescope to the weight above the outside level. -/
lemma telescope (x : X) (i : ι) (t : Finset ι) (hit : i ∈ t)
    (ht : ∀ j ∈ t, hi φ t x < φ j x) :
    ∑ s ∈ t.powerset, (if i ∈ s then gap φ s x else 0) = φ i x - hi φ t x := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    have hn : t.Nonempty := ⟨i,hit⟩
    obtain ⟨j,hj,ej⟩ := Finset.exists_mem_eq_inf' hn (fun k => φ k x)
    have e : lo φ t x = φ j x := by rw [lo,dite_eq_left hn]; exact ej
    let r := t.filter (fun k => φ j x < φ k x)
    have jr : j ∉ r := by simp [r]
    have rt : r ⊂ t := ⟨Finset.filter_subset _ _, fun h => jr (h hj)⟩
    have er : hi φ r x = φ j x := by
      refine le_antisymm (hi_le φ (φ.nonneg j x) ?_) (le_hi φ jr x)
      intro k hk
      by_cases kt : k ∈ t
      · exact le_of_not_gt fun h => hk (Finset.mem_filter.mpr ⟨kt,h⟩)
      · exact (le_hi φ kt x).trans (ht j hj).le
    let f := fun s : Finset ι => if i ∈ s then gap φ s x else 0
    have rest : ∑ s ∈ r.powerset, f s = ∑ s ∈ t.powerset.erase t, f s := by
      apply Finset.sum_subset
      · intro s hs
        have sr := Finset.mem_powerset.mp hs
        exact Finset.mem_erase.mpr ⟨fun h => rt.2 (h ▸ sr),
          Finset.mem_powerset.mpr (sr.trans rt.1)⟩
      intro s hs ns
      obtain ⟨st,hs⟩ := Finset.mem_erase.mp hs
      have sub' := Finset.mem_powerset.mp hs
      have missing : ¬ t ⊆ s := fun h => st (Finset.Subset.antisymm sub' h)
      obtain ⟨k,hk,ks⟩ := Finset.not_subset.mp missing
      unfold f
      split
      · by_contra h
        apply ns
        apply Finset.mem_powerset.mpr
        intro b hb
        refine Finset.mem_filter.mpr ⟨sub' hb, ?_⟩
        rw [← e]
        exact (lo_le φ hk x).trans_lt ((le_hi φ ks x).trans_lt
          ((pos φ h).trans_le (lo_le φ hb x)))
      · rfl
    have rs : ∑ s ∈ r.powerset, f s = φ i x - φ j x := by
      by_cases ir : i ∈ r
      · rw [← er]
        exact ih r rt ir fun k hk => er ▸ (Finset.mem_filter.mp hk).2
      · have eq : φ i x = φ j x := le_antisymm
          (le_of_not_gt fun h => ir (Finset.mem_filter.mpr ⟨hit,h⟩)) (e ▸ lo_le φ hit x)
        rw [eq, sub_self]
        exact Finset.sum_eq_zero fun s hs => ite_eq_right fun h => ir (Finset.mem_powerset.mp hs h)
    change ∑ s ∈ t.powerset, f s = _
    rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl t)),
      ← rest, rs]
    simp only [f, ite_eq_left hit, gap, e, max_eq_right (sub_nonneg.mpr (ht j hj).le)]
    exact sub_add_sub_cancel _ _ _

lemma total (x : X) :
    ∑ s ∈ (φ.finsupport x).powerset, (s.card : ℝ) * gap φ s x = 1 := by
  have hz : hi φ (φ.finsupport x) x = 0 := by
    refine le_antisymm (hi_le φ le_rfl ?_) (hi_nn φ _ _)
    intro i h
    exact (not_ne_iff.mp fun e => h ((φ.mem_finsupport x).2 e)).le
  have ht : ∀ i ∈ φ.finsupport x, hi φ (φ.finsupport x) x < φ i x := by
    rw [hz]
    exact fun i h => lt_of_le_of_ne (φ.nonneg i x) (Ne.symm ((φ.mem_finsupport x).1 h))
  calc
    _ = ∑ s ∈ (φ.finsupport x).powerset, ∑ i ∈ φ.finsupport x,
        (if i ∈ s then gap φ s x else 0) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr
            (Finset.mem_powerset.mp hs), Finset.sum_const, nsmul_eq_mul]
    _ = 1 := by
      rw [Finset.sum_comm, ← φ.sum_finsupport (mem_univ x)]
      refine Finset.sum_congr rfl fun i hi' => ?_
      rw [telescope φ x i _ hi' ht, hz, sub_zero]

def term (n : ℕ) (s : Finset ι) (x : X) : ℝ :=
  if s.card = n then s.card * gap φ s x else 0

def psi (n : ℕ) (x : X) := ∑ᶠ s, term φ n s x

lemma active {n : ℕ} {s : Finset ι} {x : X} (h : term φ n s x ≠ 0) :
    s.card = n ∧ s.Nonempty ∧ gap φ s x ≠ 0 := by
  unfold term at h
  split at h
  · exact ⟨‹_›, Finset.card_pos.mp (Nat.pos_of_ne_zero (by intro e; simp [e] at h)),
      fun e => h (by rw [e,mul_zero])⟩
  · contradiction

/-- The entire family of strict-gap weights is locally finite. -/
lemma locallyFiniteWeights : LocallyFinite fun s : Finset ι =>
    support (fun x => (s.card : ℝ) * gap φ s x) := by
  intro x
  refine ⟨_, φ.eventually_finsupport_subset x, ((φ.fintsupport x).powerset.finite_toSet).subset ?_⟩
  rintro s ⟨y,hy,hy'⟩
  have h : gap φ s y ≠ 0 := fun e => hy (by simp [e])
  exact Finset.mem_powerset.mpr ((sub φ h).trans hy')

lemma finite (n : ℕ) : LocallyFinite fun s => support (term φ n s) := by
  apply (locallyFiniteWeights φ).subset
  intro s x h
  simpa only [mem_support, term, ite_eq_left (active φ h).1] using h

lemma psi_cont (n : ℕ) : Continuous (psi φ n) := by
  refine continuous_finsum (fun s => ?_) (finite φ n)
  unfold term
  by_cases h : s.card = n
  · simp only [ite_eq_left h]
    exact continuous_const.mul (cont φ s)
  · simp [h,continuous_const]

lemma psi_eq (n : ℕ) (x : X) : psi φ n x =
    ∑ s ∈ (φ.finsupport x).powerset with s.card = n, (s.card : ℝ) * gap φ s x := by
  rw [Finset.sum_filter]
  exact finsum_eq_sum_of_support_subset _ fun _ h =>
    Finset.mem_powerset.mpr (sub φ (active φ h).2.2)

lemma witness {n : ℕ} {x : X} (h : psi φ n x ≠ 0) :
    ∃ s, term φ n s x ≠ 0 := by
  by_contra! he
  exact h (by simp [psi,he])

lemma bound (x : X) : support (fun n => psi φ n x) ⊆
    ↑((φ.finsupport x).powerset.image Finset.card) := by
  intro n h
  obtain ⟨s,hs⟩ := witness φ h
  exact Finset.mem_image.mpr ⟨s, Finset.mem_powerset.mpr (sub φ (active φ hs).2.2),
    (active φ hs).1⟩

lemma partition : ∃ ρ : PartitionOfUnity ℕ X univ,
    ρ.IsSubordinate (fun n => {x | 0 < psi φ n x}) := by
  have nn : ∀ n x, 0 ≤ psi φ n x := by
    intro n x
    rw [psi_eq]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  have tot : ∀ x, ∑ᶠ n, psi φ n x = 1 := by
    intro x
    rw [finsum_eq_sum_of_support_subset _ (bound φ x)]
    simp_rw [psi_eq]
    rw [Finset.sum_fiberwise_of_maps_to (fun s hs => Finset.mem_image_of_mem Finset.card hs)]
    exact total φ x
  obtain ⟨ρ,_,_,h⟩ := weightPartition (psi φ) (psi_cont φ) nn
    (fun x => Set.Finite.subset (Finset.finite_toSet _) (bound φ x)) tot
  exact ⟨ρ,h⟩

lemma unique {n : ℕ} {s t : Finset ι} {x : X} (h : term φ n s x ≠ 0)
    (h' : term φ n t x ≠ 0) : s = t := by
  obtain ⟨hs,_,ps⟩ := active φ h
  obtain ⟨ht,_,pt⟩ := active φ h'
  rcases le_total (lo φ s x) (lo φ t x) with e|e
  · apply Eq.symm
    apply Finset.eq_of_subset_of_card_le _ (hs.trans ht.symm).le
    intro i hi'
    by_contra he
    exact (pos φ ps).not_ge (e.trans ((lo_le φ hi' x).trans (le_hi φ he x)))
  · apply Finset.eq_of_subset_of_card_le _ (ht.trans hs.symm).le
    intro i hi'
    by_contra he
    exact (pos φ pt).not_ge (e.trans ((lo_le φ hi' x).trans (le_hi φ he x)))

def domain (n : ℕ) := {x | 0 < psi φ n x}

lemma select (n : ℕ) : ∃ a : domain φ n → ι,
    (∀ x, φ (a x) x.val ≠ 0) ∧ (∀ x, ∀ᶠ y in 𝓝 x, a y = a x) := by
  have hw (x : domain φ n) := witness φ (n := n) (x := x.val) (ne_of_gt x.property)
  choose s hs using hw
  have hn (x : domain φ n) := (active φ (hs x)).2.1
  refine ⟨fun x => (hn x).choose, fun x => (φ.mem_finsupport x.val).1
    (sub φ (active φ (hs x)).2.2 (hn x).choose_spec), ?_⟩
  intro x
  have hc : Continuous (term φ n (s x)) := by
    unfold term
    simp only [ite_eq_left (active φ (hs x)).1]
    exact continuous_const.mul (cont φ _)
  filter_upwards [(hc.comp continuous_subtype_val).continuousAt.eventually_ne (hs x)] with y hy
  have e := unique φ (hs y) hy
  exact congrArg (fun z : {t : Finset ι // t.Nonempty} => z.property.choose)
    (show (⟨s y,hn y⟩ : {t : Finset ι // t.Nonempty}) = ⟨s x,hn x⟩ from Subtype.ext e)

lemma continuous_piece {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {a : Y → ι} (ha : ∀ x, ∀ᶠ y in 𝓝 x, a y = a x)
    (V : ι → Set Y) (hv : ∀ y, y ∈ V (a y))
    (f : ∀ i, V i → Z) (hf : ∀ i, Continuous (f i)) :
    Continuous fun y => f (a y) ⟨y,hv y⟩ := by
  rw [continuous_iff_continuousAt]
  intro x
  let U := {y | a y = a x}
  have hU : U ∈ 𝓝 x := ha x
  rw [← continuousWithinAt_iff_continuousAt hU]
  suffices ContinuousOn (fun y => f (a y) ⟨y,hv y⟩) U from this x rfl
  rw [continuousOn_iff_continuous_domRestrict]
  have hh (y : U) : y.val ∈ V (a x) := (show a y.val = a x from y.property) ▸ hv y.val
  convert (hf (a x)).comp (continuous_subtype_val.subtype_mk hh) using 1
  funext y
  change f (a y.val) _ = f (a x) _
  congr 1
  · exact y.property
  · exact Subtype.heq_iff_coe_eq (by rw [show a y.val = a x from y.property]; exact fun _ => Iff.rfl) |>.2 rfl

variable [TopologicalSpace E] [Group G] [TopologicalSpace G]
  (B : PrincipalBundle G X E) (c : ι → PrincipalChart B.proj B.action)

lemma paste (U : Set X) (ho : IsOpen U) (a : U → ι)
    (ha : ∀ x, ∀ᶠ y in 𝓝 x, a y = a x)
    (mem : ∀ x : U, x.val ∈ (c (a x)).baseSet) :
    ∃ d : PrincipalChart B.proj B.action, d.baseSet = U := by
  let P := B.proj ⁻¹' U
  let b : P → U := fun p => ⟨B.proj p.val,p.property⟩
  have cb : Continuous b := (B.continuous_proj.comp continuous_subtype_val).subtype_mk _
  let label : P → G := fun p =>
    ((c (a (b p))).trivialization ⟨p.val,mem (b p)⟩).2
  have cl : Continuous label := by
    exact continuous_piece (a := a ∘ b) (fun p => cb.continuousAt.eventually (ha (b p)))
      (fun i => {p : P | B.proj p.val ∈ (c i).baseSet}) (fun p => mem (b p))
      (fun i p => ((c i).trivialization ⟨p.val.val,p.property⟩).2)
      (fun i => ((c i).trivialization.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).snd)
  let lift : U × G → E := fun z =>
    ((c (a z.1)).trivialization.symm (⟨z.1.val,mem z.1⟩,z.2)).val
  have cp : Continuous lift := by
    exact continuous_piece (a := a ∘ Prod.fst) (fun z =>
      continuous_fst.continuousAt.eventually (ha z.1))
      (fun i => {z : U × G | z.1.val ∈ (c i).baseSet}) (fun z => mem z.1)
      (fun i z => ((c i).trivialization.symm (⟨z.val.1.val,z.property⟩,z.val.2)).val)
      (fun i => continuous_subtype_val.comp ((c i).trivialization.symm.continuous.comp
        (((continuous_subtype_val.comp continuous_subtype_val.fst).subtype_mk _).prodMk
          continuous_subtype_val.snd)))
  have proj (z : U × G) : B.proj (lift z) = z.1.val := by
    simpa only [Homeomorph.apply_symm_apply] using ((c (a z.1)).over_base
      ((c (a z.1)).trivialization.symm (⟨z.1.val,mem z.1⟩,z.2))).symm
  let inv : U × G → P := fun z => ⟨lift z, show B.proj (lift z) ∈ U by
    rw [proj]; exact z.1.property⟩
  have binv (z : U × G) : b (inv z) = z.1 := Subtype.ext (proj z)
  have left (p : P) : inv (b p,label p) = p := by
    let d := c (a (b p))
    let q : B.proj ⁻¹' d.baseSet := ⟨p.val,mem (b p)⟩
    have eq : (⟨(b p).val,mem (b p)⟩,label p) = d.trivialization q :=
      Prod.ext (Subtype.ext (d.over_base q).symm) rfl
    apply Subtype.ext
    change (d.trivialization.symm (⟨(b p).val,mem (b p)⟩,label p)).val = p.val
    rw [eq,Homeomorph.symm_apply_apply]
  have coord (p : P) (i : ι) (h : a (b p) = i) (hp : B.proj p.val ∈ (c i).baseSet) :
      label p = ((c i).trivialization ⟨p.val,hp⟩).2 := by
    subst i
    rfl
  have right (z : U × G) : (b (inv z), label (inv z)) = z := by
    apply Prod.ext (binv z)
    have hm : B.proj (inv z).val ∈ (c (a z.1)).baseSet := by
      change B.proj (lift z) ∈ _
      rw [proj]; exact mem z.1
    change label (inv z) = z.2
    rw [coord _ _ (congrArg a (binv z)) hm]
    exact congrArg Prod.snd ((c (a z.1)).trivialization.apply_symm_apply
      (⟨z.1.val,mem z.1⟩,z.2))
  let e : P ≃ₜ U × G := {
    toFun := fun p => (b p,label p)
    invFun := inv
    left_inv := left
    right_inv := right
    continuous_toFun := cb.prodMk cl
    continuous_invFun := cp.subtype_mk _ }
  refine ⟨⟨U,ho,e,fun _ => rfl,?_⟩,rfl⟩
  intro p g h
  let q : P := ⟨B.action.act p.val g,h⟩
  have eq : b q = b p := Subtype.ext (B.proj_act p.val g)
  have hm : B.proj q.val ∈ (c (a (b p))).baseSet := by
    change (b q).val ∈ _
    rw [eq]; exact mem (b p)
  change label q = label p * g
  rw [coord q _ (congrArg a eq) hm]
  exact (c (a (b p))).equivariant ⟨p.val,mem (b p)⟩ g hm

end Gap
open Gap

theorem countableCharts : Expected.countableCharts.{u,v} := by
  intro G X E _ _ _ _ B ι c φ hφ
  have charts (n : ℕ) : ∃ d : PrincipalChart B.proj B.action,
      d.baseSet = domain φ n := by
    obtain ⟨a,hm,ha⟩ := Gap.select φ n
    exact paste B c _ (isOpen_lt continuous_const (psi_cont φ n)) a ha
      (fun x => hφ (a x) (subset_tsupport _ (hm x)))
  choose d hd using charts
  obtain ⟨ρ,hρ⟩ := partition φ
  refine ⟨d,ρ,fun n => ?_⟩
  change tsupport (ρ n) ⊆ (d n).baseSet
  rw [hd]
  exact hρ n

end
end JointTopology.Bundles
