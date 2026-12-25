import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Split
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_01_Dickson
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace JointGeometry.GroebnerCones.Splitting

open MvPolynomial
variable {n : ℕ} {K : Type*} [Field K]
variable {J : Ideal (MvPolynomial (Fin n) K)}

private theorem unit_le {x : Fin n} {a : Exponent n} :
    unit x ≤ a ↔ 1 ≤ a x :=
  Finsupp.single_le_iff

private theorem degree_shift (w : Exponent n) (x : Fin n) :
    (w + unit x).degree = w.degree + 1 := by
  rw [map_add, unit, Finsupp.degree_single]

private theorem support_shift (a : Exponent n) {x : Fin n} {U : Finset (Fin n)}
    (ha : a.support ⊆ U) (hx : x ∈ U) : (unit x + a).support ⊆ U := by
  rw [Finsupp.support_add_eq_union]
  exact Finset.union_subset (by simpa [unit] using hx) ha

private theorem free_empty {F : List (Exponent n)} (h : 0 ∉ F) : Free F ∅ := by
  intro g hg hs
  have hz : g = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hs)
  exact h (hz ▸ hg)

private theorem generatorDegree_drop (F : List (Exponent n)) (x : Fin n)
    (h : ∃ g ∈ F, x ∈ g.support) :
    ((divide F x).map Finsupp.degree).sum < (F.map Finsupp.degree).sum := by
  have hle (g : Exponent n) : (g - unit x).degree ≤ g.degree :=
    Finsupp.degree_mono tsub_le_self
  have hlt (g : Exponent n) (hg : x ∈ g.support) : (g - unit x).degree < g.degree := by
    have hx : unit x ≤ g := unit_le.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hg))
    have he : (g - unit x) + unit x = g := tsub_add_cancel_of_le hx
    calc
      (g - unit x).degree < (g - unit x).degree + 1 := Nat.lt_succ_self _
      _ = ((g - unit x) + unit x).degree := (degree_shift _ _).symm
      _ = g.degree := congrArg (fun a : Exponent n => a.degree) he
  have hsum (L : List (Exponent n)) :
      ((divide L x).map Finsupp.degree).sum ≤ (L.map Finsupp.degree).sum := by
    induction L with
    | nil => simp [divide]
    | cons g L ih =>
      simpa only [divide, List.map_cons, List.sum_cons] using Nat.add_le_add (hle g) ih
  induction F with
  | nil => simp at h
  | cons g L ih =>
    simp only [divide, List.map_cons, List.sum_cons]
    obtain ⟨f, hf, hfx⟩ := h
    rcases List.mem_cons.mp hf with rfl | hf
    · exact Nat.add_lt_add_of_lt_of_le (hlt _ hfx) (hsum L)
    · exact Nat.add_lt_add_of_le_of_lt (hle g) (ih ⟨f, hf, hfx⟩)

/-- Both recursive calls decrease the lexicographic pair in the source. -/
theorem existsSplit : Spec.existsSplit := by
  classical
  intro n F c
  let rank (data : List (Exponent n) × Cell n) : ℕ × ℕ :=
    ((data.1.map Finsupp.degree).sum, data.2.vars.card)
  let rel := InvImage (Prod.Lex (· < ·) (· < ·)) rank
  have hwf : WellFounded rel := InvImage.wf rank (Nat.lt_wfRel.wf.prod_lex Nat.lt_wfRel.wf)
  suffices h : ∀ data : List (Exponent n) × Cell n, ∃ Q P, Splits data.1 data.2 Q P from
    h (F, c)
  intro data
  induction data using hwf.induction with
  | h data ih =>
    obtain ⟨F, w, U⟩ := data
    by_cases h0 : 0 ∈ F
    · exact ⟨_, _, Splits.ideal h0⟩
    by_cases hU : Free F U
    · exact ⟨_, _, Splits.normal hU⟩
    let candidates := U.powerset.filter (Free F)
    have hne : candidates.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), free_empty h0⟩⟩
    obtain ⟨Z, hZ, hmax⟩ := candidates.exists_max_image Finset.card hne
    obtain ⟨hZmem, hfree⟩ := Finset.mem_filter.mp hZ
    have hsub := Finset.mem_powerset.mp hZmem
    have largest : ∀ V ⊆ U, Free F V → V.card ≤ Z.card :=
      fun V hV hv => hmax V (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hV, hv⟩)
    have hx : ∃ x ∈ U, x ∉ Z := by
      by_contra! hh
      exact hU (Finset.Subset.antisymm hsub hh ▸ hfree)
    obtain ⟨x, hxU, hxZ⟩ := hx
    have hmix : ¬ Free F (insert x Z) := by
      intro hh
      have hcard := largest _ (Finset.insert_subset hxU hsub) hh
      rw [Finset.card_insert_of_notMem hxZ] at hcard
      omega
    change ¬ (∀ g ∈ F, ¬ g.support ⊆ insert x Z) at hmix
    push Not at hmix
    obtain ⟨g, hg, hgs⟩ := hmix
    have hgx : x ∈ g.support := by
      by_contra hn
      apply hfree g hg
      intro y hy
      exact (Finset.mem_insert.mp (hgs hy)).resolve_left (fun he => hn (he ▸ hy))
    have hleft : rel (F, ⟨w, U.erase x⟩) (F, ⟨w, U⟩) :=
      Prod.Lex.right _ (Finset.card_erase_lt_of_mem hxU)
    have hright : rel (divide F x, ⟨w + unit x, U⟩) (F, ⟨w, U⟩) :=
      Prod.Lex.left _ _ (generatorDegree_drop F x ⟨g, hg, hgx⟩)
    obtain ⟨Q₀, P₀, ht₀⟩ := ih _ hleft
    obtain ⟨Q₁, P₁, ht₁⟩ := ih _ hright
    exact ⟨_, _, Splits.branch h0 hU hsub hfree largest hxU hxZ ht₀ ht₁⟩

private theorem GeneratesColon.shift {w : Exponent n} {F : List (Exponent n)}
    (h : GeneratesColon J w F) (x : Fin n) :
    GeneratesColon J (w + unit x) (divide F x) := by
  intro a
  rw [add_assoc, h]
  simp only [divide, List.mem_map]
  constructor
  · rintro ⟨g, hg, hle⟩
    exact ⟨g - unit x, ⟨g, hg, rfl⟩, tsub_le_iff_right.mpr (by simpa [add_comm] using hle)⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, hle⟩
    exact ⟨g, hg, by simpa [add_comm] using tsub_le_iff_right.mp hle⟩

private theorem GeneratesColon.base_mem {w : Exponent n} {F : List (Exponent n)}
    (h : GeneratesColon J w F) : InIdeal J w ↔ 0 ∈ F := by
  simpa using h 0

theorem splitMonomialIdeal : Spec.splitMonomialIdeal := by
  classical
  intro n K _ J hJ c
  let B : Set (Exponent n) := {a | InIdeal J (c.base + a)}
  let M : Set (Exponent n) := {a | Minimal (· ∈ B) a}
  have hf : M.Finite := JointGeometry.Dickson.finiteMinima n B
  let F := hf.toFinset.toList
  have hF (a : Exponent n) : a ∈ F ↔ a ∈ M := by simp [F]
  obtain ⟨S, hS⟩ := hJ
  have hmem (a : Exponent n) : InIdeal J a ↔ ∃ b ∈ S, b ≤ a := by
    simp [InIdeal, hS, mem_ideal_span_monomial_image, support_monomial]
  have hgen : GeneratesColon J c.base F := by
    intro a
    constructor
    · intro ha
      obtain ⟨b, hba, hb⟩ := JointGeometry.Dickson.existsMinimalLE n B a ha
      exact ⟨b, (hF b).mpr hb, hba⟩
    · rintro ⟨b, hb, hba⟩
      have hb' : Minimal (· ∈ B) b := (hF b).mp hb
      obtain ⟨s, hs, hsb⟩ := (hmem _).mp hb'.1
      exact (hmem _).mpr ⟨s, hs, hsb.trans (add_le_add_right hba _)⟩
  obtain ⟨Q, P, ht⟩ := existsSplit F c
  exact ⟨F, Q, P, hgen, ht⟩


private theorem contains_split (w : Exponent n) {U : Finset (Fin n)}
    {x : Fin n} (hx : x ∈ U) (a : Exponent n) :
    (Cell.mk w U).Contains a ↔
      (Cell.mk w (U.erase x)).Contains a ∨ (Cell.mk (w + unit x) U).Contains a := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    by_cases hbx : x ∈ b.support
    · right
      have hle : unit x ≤ b := unit_le.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hbx))
      refine ⟨b - unit x, Finsupp.support_tsub.trans hb, ?_⟩
      rw [add_assoc, add_tsub_cancel_of_le hle]
    · exact Or.inl ⟨b, fun y hy => Finset.mem_erase.mpr ⟨fun he => hbx (he ▸ hy), hb hy⟩, rfl⟩
  · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨b, hb.trans (Finset.erase_subset _ _), rfl⟩
    · exact ⟨unit x + b, support_shift b hb hx, add_assoc _ _ _⟩

private theorem children_disjoint (w : Exponent n) (U : Finset (Fin n)) (x : Fin n) :
    Disjoint {a | (Cell.mk w (U.erase x)).Contains a}
      {a | (Cell.mk (w + unit x) U).Contains a} := by
  rw [Set.disjoint_left]
  rintro a ⟨b, hb, hab⟩ ⟨d, _, had⟩
  have hb0 : b x = 0 :=
    Finsupp.notMem_support_iff.mp (fun h => Finset.notMem_erase x U (hb h))
  have he := congrArg (fun e : Exponent n => e x) (hab.symm.trans had)
  simp [unit, hb0] at he
  omega

private def CellsPartition (L : Finset (Cell n)) (A : Set (Exponent n)) : Prop :=
  (∀ a, (∃ c ∈ L, Cell.Contains c a) ↔ a ∈ A) ∧
  ∀ c ∈ L, ∀ d ∈ L, ∀ a, c.Contains a → d.Contains a → c = d

private theorem partition_union {L R : Finset (Cell n)} {A B : Set (Exponent n)}
    (hL : CellsPartition L A) (hR : CellsPartition R B) (hAB : Disjoint A B) :
    CellsPartition (L ∪ R) (A ∪ B) := by
  refine ⟨?_, ?_⟩
  · intro a
    rw [Set.mem_union, ← hL.1, ← hR.1]
    simp only [Finset.mem_union]
    aesop
  · intro c hc d hd a hca hda
    rcases Finset.mem_union.mp hc with hcl | hcr <;>
      rcases Finset.mem_union.mp hd with hdl | hdr
    · exact hL.2 c hcl d hdl a hca hda
    · exact (Set.disjoint_left.mp hAB ((hL.1 a).mp ⟨c, hcl, hca⟩)
        ((hR.1 a).mp ⟨d, hdr, hda⟩)).elim
    · exact (Set.disjoint_left.mp hAB ((hL.1 a).mp ⟨d, hdl, hda⟩)
        ((hR.1 a).mp ⟨c, hcr, hca⟩)).elim
    · exact hR.2 c hcr d hdr a hca hda

private theorem leaves_partition {F : List (Exponent n)} {c Q P}
    (ht : Splits F c Q P) (hgen : GeneratesColon J c.base F) :
    CellsPartition Q (NormalPart J c) ∧ CellsPartition P (IdealPart J c) := by
  induction ht with
  | @ideal F c h0 =>
    have hh (a) (ha : c.Contains a) : InIdeal J a := by
      obtain ⟨b, _, rfl⟩ := ha
      exact (hgen b).mpr ⟨0, h0, zero_le⟩
    constructor
    · refine ⟨?_, by simp⟩
      intro a
      simpa [NormalPart] using (fun h : c.Contains a => hh a h)
    · refine ⟨?_, by simp⟩
      intro a
      simpa [IdealPart] using (fun h : c.Contains a => hh a h)
  | @normal F c hfree =>
    have hh (a) (ha : c.Contains a) : ¬ InIdeal J a := by
      obtain ⟨b, hb, rfl⟩ := ha
      intro hi
      obtain ⟨g, hg, hle⟩ := (hgen b).mp hi
      exact hfree g hg ((Finsupp.support_mono hle).trans hb)
    constructor
    · refine ⟨?_, by simp⟩
      intro a
      simpa [NormalPart] using (fun h : c.Contains a => hh a h)
    · refine ⟨?_, by simp⟩
      intro a
      simpa [IdealPart] using (fun h : c.Contains a => hh a h)
  | @branch F w U Z x Q₀ P₀ Q₁ P₁ h0 hm hsub hfree hmax hx hxZ t₀ t₁ ih₀ ih₁ =>
    obtain ⟨hQ₀, hP₀⟩ := ih₀ hgen
    obtain ⟨hQ₁, hP₁⟩ := ih₁ (hgen.shift x)
    have hd : Disjoint {a | (Cell.mk w (U.erase x)).Contains a}
        {a | (Cell.mk (w + unit x) U).Contains a} := children_disjoint w U x
    have hn := partition_union hQ₀ hQ₁
      (hd.mono (fun _ h => h.1) (fun _ h => h.1))
    have hi := partition_union hP₀ hP₁
      (hd.mono (fun _ h => h.1) (fun _ h => h.1))
    constructor
    · convert hn using 1
      ext a
      simp only [NormalPart, Set.mem_ofPred_eq, Set.mem_union, contains_split w hx a]
      tauto
    · convert hi using 1
      ext a
      simp only [IdealPart, Set.mem_ofPred_eq, Set.mem_union, contains_split w hx a]
      tauto


/-- The initial-degree leaf preserves at least the size of every free subset. -/
private theorem normal_base {F : List (Exponent n)} {c Q P} (ht : Splits F c Q P)
    {V : Finset (Fin n)} (hV : V ⊆ c.vars) (hf : Free F V) :
    ∃ q ∈ Q, q.base = c.base ∧ V.card ≤ q.vars.card := by
  induction ht generalizing V with
  | ideal h0 => exact (hf 0 h0 (by simp)).elim
  | normal _ => exact ⟨_, Finset.mem_singleton_self _, rfl, Finset.card_le_card hV⟩
  | @branch F w U Z x Q₀ P₀ Q₁ P₁ h0 hm hsub hfree hmax hx hxZ t₀ t₁ ih₀ ih₁ =>
    have hZerase : Z ⊆ U.erase x :=
      fun y hy => Finset.mem_erase.mpr ⟨fun he => hxZ (he ▸ hy), hsub hy⟩
    obtain ⟨q, hq, hbase, hc⟩ := ih₀ hZerase hfree
    exact ⟨q, Finset.mem_union_left _ hq, hbase, (hmax V hV hf).trans hc⟩

private theorem normal_properties {F : List (Exponent n)} {c Q P} (ht : Splits F c Q P)
    {q : Cell n} (hq : q ∈ Q) :
    c.base.degree ≤ q.base.degree ∧ q.vars ⊆ c.vars ∧ Free F q.vars := by
  induction ht with
  | ideal _ => simp at hq
  | normal hf =>
    obtain rfl := Finset.mem_singleton.mp hq
    exact ⟨le_rfl, Finset.Subset.rfl, hf⟩
  | @branch F w U Z x Q₀ P₀ Q₁ P₁ h0 hm hsub hfree hmax hx hxZ t₀ t₁ ih₀ ih₁ =>
    rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨hd, hs, hf⟩ := ih₀ hq
      exact ⟨hd, hs.trans (Finset.erase_subset _ _), hf⟩
    · obtain ⟨hd, hs, hf⟩ := ih₁ hq
      change (w + unit x).degree ≤ _ at hd
      rw [degree_shift] at hd
      refine ⟨by exact (Nat.le_succ _).trans hd, hs, ?_⟩
      intro g hg hgs
      exact hf (g - unit x) (List.mem_map_of_mem hg) (Finsupp.support_tsub.trans hgs)

private theorem normal_degrees {F : List (Exponent n)} {c Q P} (ht : Splits F c Q P)
    {q : Cell n} (hq : q ∈ Q) {a : ℕ} (h₁ : c.base.degree ≤ a) (h₂ : a ≤ q.base.degree) :
    ∃ p ∈ Q, p.base.degree = a ∧ q.vars.card ≤ p.vars.card := by
  induction ht with
  | ideal _ => simp at hq
  | normal _ =>
    obtain rfl := Finset.mem_singleton.mp hq
    exact ⟨_, Finset.mem_singleton_self _, Nat.le_antisymm h₁ h₂, le_rfl⟩
  | @branch F w U Z x Q₀ P₀ Q₁ P₁ h0 hm hsub hfree hmax hx hxZ t₀ t₁ ih₀ ih₁ =>
    rcases Finset.mem_union.mp hq with hq₀ | hq₁
    · obtain ⟨p, hp, hp'⟩ := ih₀ hq₀ h₁
      exact ⟨p, Finset.mem_union_left _ hp, hp'⟩
    · change w.degree ≤ a at h₁
      by_cases he : a = w.degree
      · obtain ⟨_, hv, hf⟩ := normal_properties
          (Splits.branch h0 hm hsub hfree hmax hx hxZ t₀ t₁)
          (Finset.mem_union_right Q₀ hq₁)
        obtain ⟨p, hp, hb, hd⟩ := normal_base
          (Splits.branch h0 hm hsub hfree hmax hx hxZ t₀ t₁) hv hf
        exact ⟨p, hp, by rw [hb]; exact he.symm, hd⟩
      · have ha : (w + unit x).degree ≤ a := by rw [degree_shift]; omega
        obtain ⟨p, hp, hp'⟩ := ih₁ hq₁ ha
        exact ⟨p, Finset.mem_union_right _ hp, hp'⟩

private theorem baseDegree_toCone (c : Cell n) :
    (c.toCone K).baseDegree = c.base.degree :=
  totalDegree_monomial _ one_ne_zero

private theorem normal_standard {F : List (Exponent n)} {c Q P} (ht : Splits F c Q P) :
    IsStandard c.base.degree (fun q : Q => q.val.toCone K) := by
  intro q _
  simp only [baseDegree_toCone]
  refine ⟨(normal_properties ht q.property).1, ?_⟩
  intro a ha hb
  obtain ⟨p, hp, hd, hc⟩ := normal_degrees ht q.property ha hb
  exact ⟨⟨p, hp⟩, hd, hc⟩

private theorem minimal_witness {F : List (Exponent n)} {c Q P}
    (ht : Splits F c Q P) (hgen : GeneratesColon J c.base F)
    {m : Exponent n} (hm : Minimal (InIdeal J) m) (hmC : c.Contains m)
    (hb : ¬ InIdeal J c.base) :
    ∃ q ∈ Q, ∃ x : Fin n, m = q.base + unit x := by
  induction ht with
  | ideal h0 => exact (hb (hgen.base_mem.mpr h0)).elim
  | normal hfree =>
    obtain ⟨b, hs, rfl⟩ := hmC
    obtain ⟨g, hg, hle⟩ := (hgen b).mp hm.1
    exact (hfree g hg ((Finsupp.support_mono hle).trans hs)).elim
  | @branch F w U Z x Q₀ P₀ Q₁ P₁ h0 hmix hsub hfree hmax hx hxZ t₀ t₁ ih₀ ih₁ =>
    rcases (contains_split w hx m).mp hmC with hl | hr
    · obtain ⟨q, hq, hh⟩ := ih₀ hgen hl hb
      exact ⟨q, Finset.mem_union_left _ hq, hh⟩
    · by_cases hnext : InIdeal J (w + unit x)
      · obtain ⟨b, _, he⟩ := hr
        have hle : w + unit x ≤ m := by rw [he]; exact le_self_add
        have heq := hle.antisymm (hm.2 hnext hle)
        have hZerase : Z ⊆ U.erase x :=
          fun y hy => Finset.mem_erase.mpr ⟨fun he => hxZ (he ▸ hy), hsub hy⟩
        obtain ⟨q, hq, hbase, _⟩ := normal_base t₀ hZerase hfree
        exact ⟨q, Finset.mem_union_left _ hq, x, by simpa only [hbase] using heq.symm⟩
      · obtain ⟨q, hq, hh⟩ := ih₁ (hgen.shift x) hr hnext
        exact ⟨q, Finset.mem_union_right _ hq, hh⟩

theorem minimalGeneratorBound : Spec.minimalGeneratorBound := by
  intro n K _ J F Q P hJ hgen ht
  have hzero : ¬ InIdeal J (0 : Exponent n) := by
    rw [InIdeal, ← C_apply, C_1, ← Ideal.eq_top_iff_one]
    exact hJ
  obtain ⟨q, hq, _, _⟩ := normal_base ht (Finset.empty_subset _) (free_empty (hgen.base_mem.not.mp hzero))
  refine ⟨⟨q, hq⟩, ?_⟩
  intro m hm
  have hmC : (Cell.mk 0 Finset.univ : Cell n).Contains m :=
    ⟨m, Finset.subset_univ _, by simp⟩
  obtain ⟨p, hp, x, he⟩ := minimal_witness ht hgen hm hmC hzero
  refine ⟨⟨p, hp, x, he⟩, ?_⟩
  rw [he, degree_shift, Nat.add_comm]
  exact Nat.add_le_add_left (Finset.le_sup (f := fun q : Cell n => q.base.degree) hp) _


private theorem span_supported (A : Set (Exponent n)) :
    monomialSpan K A = (Finsupp.supported K K A).map
      (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap := by
  rw [← AddMonoidAlgebra.supported_eq_map]
  exact (AddMonoidAlgebra.supported_eq_span_single K A).symm

private theorem cone_span (c : Cell n) :
    (c.toCone K).submodule = monomialSpan K {a | c.Contains a} := by
  let m : MvPolynomial (↥c.vars) K →ₗ[K] MvPolynomial (Fin n) K :=
    (LinearMap.mulLeft K (monomial c.base 1)).comp (rename Subtype.val).toLinearMap
  have htop : (⊤ : Submodule K (MvPolynomial (↥c.vars) K)) =
      Submodule.span K ((fun b : ↥c.vars →₀ ℕ => monomial b (1 : K)) '' Set.univ) := by
    rw [← restrictSupport_eq_span]
    change _ = AddMonoidAlgebra.supported K K Set.univ
    rw [AddMonoidAlgebra.supported, Finsupp.supported_univ, Submodule.comap_top]
  have happ (b : ↥c.vars →₀ ℕ) :
      m (monomial b (1 : K)) = monomial (c.base + b.mapDomain Subtype.val) (1 : K) := by
    change monomial c.base (1 : K) * rename Subtype.val (monomial b 1) = _
    rw [rename_monomial, monomial_mul_monomial, one_mul]
  change LinearMap.range m = _
  rw [← Submodule.map_top, htop, Submodule.map_span, monomialSpan]
  congr 1
  ext p
  constructor
  · rintro ⟨_, ⟨b, -, rfl⟩, rfl⟩
    refine ⟨_, ⟨b.mapDomain Subtype.val, ?_, rfl⟩, (happ b).symm⟩
    intro y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
    exact z.property
  · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
    let e : ↥c.vars ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    have hs : (b.support : Set (Fin n)) ⊆ Set.range e := fun x hx =>
      ⟨⟨x, hb hx⟩, rfl⟩
    have he : (b.comapDomain e (e.injective.injOn)).mapDomain Subtype.val = b := by
      rw [← show (e : ↥c.vars → Fin n) = Subtype.val from rfl, ← Finsupp.embDomain_eq_mapDomain]
      exact Finsupp.embDomain_comapDomain hs
    exact ⟨_, ⟨_, Set.mem_univ _, rfl⟩, (happ _).trans (congrArg (fun d => monomial (c.base + d) 1) he)⟩

private theorem CellsPartition.mem_iff {L : Finset (Cell n)} {A : Set (Exponent n)}
    (h : CellsPartition L A) (a : Exponent n) :
    (∃ c : L, c.val.Contains a) ↔ a ∈ A := by
  rw [← h.1 a]
  exact ⟨fun ⟨c, hc⟩ => ⟨c.val, c.property, hc⟩, fun ⟨c, hm, hc⟩ => ⟨⟨c, hm⟩, hc⟩⟩

private theorem CellsPartition.decomposition {L : Finset (Cell n)} {A : Set (Exponent n)}
    (h : CellsPartition L A) :
    IsConeDecomposition (fun c : L => c.val.toCone K) (monomialSpan K A) := by
  let sets (c : L) : Set (Exponent n) := {a | c.val.Contains a}
  let e : (Exponent n →₀ K) ≃ₗ[K] MvPolynomial (Fin n) K :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm
  have hcone (c : L) : (c.val.toCone K).submodule =
      (Finsupp.supported K K (sets c)).map e.toLinearMap :=
    (cone_span c.val).trans (span_supported _)
  unfold IsConeDecomposition
  simp only [hcone, span_supported]
  constructor
  · apply LinearMap.iSupIndep_map e.toLinearMap e.injective
      (m := fun c : L => Finsupp.supported K K (sets c))
    rw [iSupIndep_def]
    intro c
    rw [← iSup_subtype (p := fun d : L => d ≠ c)
      (f := fun d => Finsupp.supported K K (sets d.val)), ← Finsupp.supported_iUnion]
    apply Finsupp.disjoint_supported_supported
    rw [Set.disjoint_left]
    intro a ha hb
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hb
    exact d.property (Subtype.ext (h.2 _ d.val.property _ c.property a hd ha))
  · rw [← Submodule.map_iSup, ← Finsupp.supported_iUnion]
    have he : (⋃ c, sets c) = A := by
      ext a
      rw [Set.mem_iUnion]
      exact h.mem_iff a
    rw [he]

theorem partition : Spec.partition := by
  intro n K _ J F c Q P hgen ht
  obtain ⟨hN, hI⟩ := leaves_partition ht hgen
  exact ⟨hN.mem_iff, hI.mem_iff, hN.decomposition, hI.decomposition, normal_standard ht⟩

end JointGeometry.GroebnerCones.Splitting
