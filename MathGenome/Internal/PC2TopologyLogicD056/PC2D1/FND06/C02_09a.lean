import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_09a
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Extinction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ClosedIntersections
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_08
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.C02_09a
open TopologicalSpace Ordinal OrdinalApprox Analytic Extinction RankBound
open scoped Classical
open private borelA imageA preA from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Extinction
open private allM andM from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_08
universe u

theorem closed_extinction : Expected.closed_extinction.{u} := Extinction.closed_extinction
theorem compact_extinction : Expected.compact_extinction.{u} := Extinction.compact_extinction

variable {X Y : Type u} [TopologicalSpace X] (e : Y → Closeds X) (d : Y → Y)
  (D : Closeds X →o Closeds X)

-- Use all possible predecessor pairs. Index 0 is the terminal pair.
-- A nonempty B j can precede B i if its derivative contains B i.
-- The A label must contain the intersection over these predecessors,
-- with F included unconditionally at the extra coordinate none.
private def edge (B : ℕ → Y) (i j : ℕ) : Prop :=
  e (B j) ≠ ⊥ ∧ e (B i) ≤ e (d (B j))

private noncomputable def term (F : Y) (A B : ℕ → Y) (i : ℕ) : Option ℕ → Y
  | none => F
  | some j => if edge e d B i j then d (A j) else F

private def valid (s : Bool) (F G : Y) (A B : ℕ → Y) : Prop :=
  e (A 0) = ⊥ ∧ (s = true → e (B 0) ≠ ⊥) ∧
  ∀ i, e (B i) ≤ e G ∧ (⨅ k, e (term e d F A B i k)) ≤ e (A i)

private def cert (s : Bool) : Set (Y × Y) :=
  {p | ∃ A B, valid e d s p.1 p.2 A B}

variable (agree : ∀ K, D (e K) = e (d K))
include agree in
private lemma sound {s : Bool} {F G : Y} (h : (F,G) ∈ cert e d s)
    {a : Ordinal.{u}} (ha : gfpApprox D (e G) a = ⊥) :
    ∃ b, gfpApprox D (e F) b = ⊥ ∧ b ≤ a ∧ (s = true → b < a) := by
  obtain ⟨A,B,hz,hs,h⟩ := h
  have step (i b) (hb : ∀ j, edge e d B i j → ∃ c < b, gfpApprox D (e F) c ≤ e (A j)) :
      gfpApprox D (e F) b ≤ e (A i) := by
    refine le_trans (le_iInf ?_) (h i).2
    rintro (_|j)
    · exact gfpApprox_le D
    · simp only [term]
      split
      next hj =>
        obtain ⟨c,hc,hl⟩ := hb j hj
        rw [← agree]
        exact (gfpApprox_le_apply_gfpApprox_of_lt D hc).trans (D.monotone hl)
      exact gfpApprox_le D
  -- Once B i fails containment at stage t, A i already contains
  -- an F iterate from a strictly earlier stage. This gives strictness
  -- at index 0 when B 0 is nonempty.
  have aux (t : Ordinal.{u}) (i : ℕ) (hn : ¬ e (B i) ≤ gfpApprox D (e G) t) :
      ∃ b < t, gfpApprox D (e F) b ≤ e (A i) := by
    induction t using WellFoundedLT.induction generalizing i with
    | ind t ih =>
      have ex : ∃ b < t, ¬ e (B i) ≤ D (gfpApprox D (e G) b) := by
        by_contra! he
        apply hn
        rw [gfpApprox]
        exact le_inf (h i).1 (le_iInf fun b => le_iInf (he b))
      obtain ⟨b,hb,hn'⟩ := ex
      refine ⟨b,hb,step i b fun j hj => ih b hb j fun hl => hn' ?_⟩
      exact hj.2.trans ((agree _).ge.trans (D.monotone hl))
  by_cases he : s = true
  · obtain ⟨b,hb,hl⟩ := aux a 0 (by rw [ha]; exact fun l => hs he (bot_unique l))
    exact ⟨b,bot_unique (hl.trans hz.le),hb.le,fun _ => hb⟩
  · refine ⟨a,bot_unique ((step 0 a ?_).trans hz.le),le_rfl,fun h => (he h).elim⟩
    intro j hj
    exact aux a j (by rw [ha]; exact fun l => hj.1 (bot_unique l))

include agree in
private lemma completeCert (rep : ∀ F a, ∃ K, e K = gfpApprox D (e F) a)
    {s : Bool} {F G : Y} {a : Ordinal.{u}} (ha : a < ω₁)
    (hf : gfpApprox D (e F) a = ⊥)
    (hg : ∀ b < a, gfpApprox D (e G) b ≠ ⊥)
    (hs : s = true → gfpApprox D (e G) a ≠ ⊥) : (F,G) ∈ cert e d s := by
  -- Enumerate the earlier stages, padding with the terminal stage.
  -- Extra edges can only shrink the required intersection.
  obtain ⟨f,hf'⟩ := Set.countable_iff_exists_subset_range.mp
    (Cardinal.countable_Iio_of_lt_omega_one ha)
  let t : ℕ → Ordinal.{u} := fun k => match k with | 0 => a | n+1 => min (f n) a
  have ht (n) : t n ≤ a := by cases n with
    | zero => exact le_rfl
    | succ n => exact min_le_right _ _
  choose A hA using fun n => rep F (t n)
  choose B hB using fun n => rep G (t n)
  refine ⟨A,B,(hA 0).trans hf,fun he => ?_,fun i => ⟨?_,?_⟩⟩
  · rw [hB]; exact hs he
  · rw [hB]; exact gfpApprox_le D
  rw [hA,gfpApprox]
  refine le_inf (iInf_le _ none) (le_iInf fun b => le_iInf fun hb => ?_)
  have hba := hb.trans_le (ht i)
  obtain ⟨n,hn⟩ := hf' hba
  have tn : t (n+1) = b := (congrArg (fun z => min z a) hn).trans (min_eq_left hba.le)
  have he : edge e d B i (n+1) := by
    unfold edge
    rw [← agree,hB,hB,tn]
    exact ⟨hg b hba,gfpApprox_le_apply_gfpApprox_of_lt D hb⟩
  refine (iInf_le _ (some (n+1))).trans ?_
  simp only [term, ite_eq_left he, ← agree, hA, tn, le_refl]

variable [PolishSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]

private lemma analyticCert (he : Measurable e) (hd : Measurable d)
    (hi : Measurable (fun L : Option ℕ → Y => ⨅ k, e (L k))) (s : Bool) :
    standardAnalytic (cert e d s) := by
  let := Effros.standard X
  let Z := (Y × Y) × (ℕ → Y) × (ℕ → Y)
  let V := {z : Z | valid e d s z.1.1 z.1.2 z.2.1 z.2.2}
  have eq : cert e d s = Prod.fst '' V := by
    ext p
    constructor
    · rintro ⟨A,B,h⟩
      exact ⟨(p,A,B),h,rfl⟩
    · rintro ⟨⟨p,A,B⟩,h,rfl⟩
      exact ⟨A,B,h⟩
  rw [eq]
  apply imageA measurable_fst
  apply borelA
  have ma (i : ℕ) : Measurable (fun z : Z => z.2.1 i) :=
    (measurable_pi_apply i).comp measurable_snd.fst
  have mb (i : ℕ) : Measurable (fun z : Z => z.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd
  have mn (i : ℕ) : MeasurableSet {z : Z | e (z.2.2 i) ≠ ⊥} :=
    (measurableSet_eq_fun (he.comp (mb i)) measurable_const).compl
  have me (i j : ℕ) : MeasurableSet {z : Z | edge e d z.2.2 i j} :=
    (mn j).inter (inclusion.preimage ((he.comp (mb i)).prodMk (he.comp (hd.comp (mb j)))))
  unfold V valid
  refine andM (measurableSet_eq_fun (he.comp (ma 0)) measurable_const) (andM ?_ (allM ?_))
  · cases s
    · simp
    · simpa using mn 0
  intro i
  refine andM (inclusion.preimage ((he.comp (mb i)).prodMk (he.comp measurable_fst.snd))) ?_
  have mt : Measurable (fun z : Z => term e d z.1.1 z.2.1 z.2.2 i) := by
    apply measurable_pi_lambda
    rintro (_|j)
    · exact measurable_fst.fst
    · exact Measurable.ite (me i j) (hd.comp (ma j)) measurable_fst.fst
  exact inclusion.preimage ((hi.comp mt).prodMk (he.comp (ma i)))

include agree in
private lemma rank_of_iteration (hD : ∀ K, D K ≤ K)
    (rep : ∀ F a, ∃ K, e K = gfpApprox D (e F) a)
    (he : Measurable e) (hd : Measurable d)
    (hi : Measurable (fun L : Option ℕ → Y => ⨅ k, e (L k)))
    (hc : conclusions e D) : ranked e D := by
  let P := e ⁻¹' dies D
  let r := fun F => sInf {a | gfpApprox D (e F) a = ⊥}
  have least (F) (h : F ∈ P) : IsLeast {a | gfpApprox D (e F) a = ⊥} (r F) :=
    isLeast_csInf h
  have small (F) (h : F ∈ P) : r F < ω₁ := by
    obtain ⟨a,ha,fix⟩ := ClosedStability.exists_fixed_stage D hD (e F)
    apply lt_of_le_of_lt _ ha
    apply (least F h).2
    exact no_survival D h (gfpApprox_le D) fix.ge
  have compare (s : Bool) (F G : Y) (hg : G ∈ P) :
      (F,G) ∈ cert e d s ↔ F ∈ P ∧ r F ≤ r G ∧ (s = true → r F < r G) := by
    constructor
    · intro h
      obtain ⟨b,hb,hl,hs⟩ := sound e d D agree h (a := r G) (least G hg).1
      have hf : F ∈ P := ⟨b,hb⟩
      have l := (least F hf).2 hb
      exact ⟨hf,l.trans hl,fun h => l.trans_lt (hs h)⟩
    · rintro ⟨hf,hl,hs⟩
      exact completeCert e d D agree rep (small F hf) (least F hf).1
        (fun b hb h => (hb.trans_le hl).not_ge ((least G hg).2 h))
        (fun h hn => (hs h).not_ge ((least G hg).2 hn))
  have outside (s : Bool) (F G : Y) (hf : F ∈ P) (hg : G ∉ P) : (F,G) ∈ cert e d s :=
    completeCert e d D agree rep (small F hf) (least F hf).1
      (fun b _ h => hg ⟨b,h⟩) (fun _ h => hg ⟨_,h⟩)
  have an := analyticCert e d he hd hi
  have co (s) : standardCoanalytic (Prod.swap ⁻¹' cert e d s)ᶜ := by
    change standardAnalytic ((Prod.swap ⁻¹' cert e d s)ᶜ)ᶜ
    rw [compl_compl]
    exact preA measurable_swap (an s)
  refine ⟨hc,r,fun F hf => ⟨small F hf,least F hf⟩,cert e d false,
    (Prod.swap ⁻¹' cert e d true)ᶜ,cert e d true,(Prod.swap ⁻¹' cert e d false)ᶜ,
    an false,co true,an true,co false,?_⟩
  intro G hg F
  change G ∈ P at hg
  change (_ ↔ F ∈ P ∧ r F ≤ r G) ∧ ( (F,G).swap ∉ cert e d true ↔ F ∈ P ∧ r F ≤ r G) ∧
    (_ ↔ F ∈ P ∧ r F < r G) ∧ ((F,G).swap ∉ cert e d false ↔ F ∈ P ∧ r F < r G)
  simp only [Prod.swap_prod_mk, compare false F G hg, compare true F G hg]
  by_cases hf : F ∈ P
  · simp [compare true G F hf,compare false G F hf,hf,hg, and_iff_right_of_imp
      (show r G < r F → r G ≤ r F from le_of_lt),
      and_iff_right_of_imp (show r F < r G → r F ≤ r G from le_of_lt)]
  · simp [hf,outside true G F hg hf,outside false G F hg hf]

theorem closed_rank : Expected.closed_rank.{u} := by
  intro X _ _ _ _ D hD hd
  have ha : standardAnalytic {p : Closeds X × Closeds X | p.1 ≤ D p.2} :=
    borelA (inclusion.preimage (measurable_fst.prodMk (hd.comp measurable_snd)))
  exact rank_of_iteration id D D (fun _ => rfl) hD (fun F a => ⟨_,rfl⟩)
    measurable_id hd (ClosedIntersections.closed_intersection X (Option ℕ))
    (closed_extinction D hD ha)

theorem compact_rank : Expected.compact_rank.{u} := by
  intro X _ _ _ _ _ d h hd
  let e := Compacts.toCloseds (α := X)
  have he : Measurable e := by
    apply measurable_generateFrom
    rintro _ ⟨U,hU,rfl⟩
    exact (Compacts.isOpen_inter_nonempty_of_isOpen hU).measurableSet
  have ha : standardAnalytic {p : Compacts X × Compacts X | p.1 ≤ d p.2} :=
    borelA (inclusion.preimage ((he.comp measurable_fst).prodMk (he.comp (hd.comp measurable_snd))))
  obtain ⟨D,hD,eq,hc⟩ := compact_extinction d h ha
  refine ⟨D,hD,eq,rank_of_iteration e d D eq hD ?_ he hd ?_ hc⟩
  · intro F a
    let K := gfpApprox D (e F) a
    exact ⟨⟨K,F.isCompact.of_isClosed_subset K.isClosed (gfpApprox_le D)⟩,rfl⟩
  · let f := fun K : Compacts X => (⟨e K,K.isCompact⟩ : {S : Closeds X // IsCompact (S : Set X)})
    have hm : Measurable f := he.subtype_mk
    have hL : Measurable (fun L : Option ℕ → Compacts X => fun k => f (L k)) :=
      measurable_pi_lambda fun k => hm.comp (measurable_pi_apply k)
    exact measurable_subtype_coe.comp
      ((ClosedIntersections.compact_intersection X (Option ℕ)).comp hL)

end PC2D1.FND06.C02_09a
