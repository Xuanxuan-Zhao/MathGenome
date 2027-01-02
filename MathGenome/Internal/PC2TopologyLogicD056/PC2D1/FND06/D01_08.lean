import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CoverGame
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PD
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

namespace PC2D1.FND06.D01_08
open FND05.SequenceTrees GameRules Set TopologicalSpace MeasureTheory Projective D01_01
open private closedBody closedLive from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_07
universe u v
variable {X : Type u} [TopologicalSpace X] [PolishSpace X]
variable {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]

private theorem borelLevel [MeasurableSpace X] [BorelSpace X] {A : Set X}
    (h : MeasurableSet A) (n : ℕ+) : sigma n A := by
  induction n with
  | one => exact C02_01.analytic_of_borel h
  | succ n ih => exact (promotion n (Or.inl ih)).1

private theorem restrictBorel [MeasurableSpace X] [BorelSpace X] {A B : Set X}
    (h : projective A) (b : MeasurableSet B) : projective (A ∩ B) ∧ projective (A ∪ B) := by
  obtain ⟨n,hn⟩ := h
  let T : Bool → Set X := fun i => if i then B else A
  have ht : ∀ i, sigma (n+1) (T i) := by
    rintro (_|_)
    · exact (promotion n hn).1
    · exact borelLevel b _
  have ei : A ∩ B = ⋂ i, T i := by ext; simp [T, Bool.forall_bool]
  have eu : A ∪ B = ⋃ i, T i := by ext; simp [T, Bool.exists_bool]
  rw [ei, eu]
  exact ⟨⟨_, Or.inl (sigma_iInter _ ht)⟩, ⟨_, Or.inl (sigma_iUnion _ ht)⟩⟩

private theorem pull [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set Y} (h : projective A) {f : X → Y} (hf : Measurable f) :
    projective (f ⁻¹' A) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨_, Or.inl (sigma_preimage _ hf (promotion n hn).1)⟩

private theorem pullCont {A : Set Y} (h : projective A) {f : X → Y} (hf : Continuous f) :
    projective (f ⁻¹' A) := by
  borelize X Y
  exact pull h hf.measurable

private theorem project {A : Set (X × Y)} (h : projective A) :
    projective (Prod.fst '' A) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨_, Or.inl (sigma_projection _ (promotion n hn).1)⟩

private theorem push {A : Set X} (h : projective A) {f : X → Y} (hf : Continuous f) :
    projective (f '' A) := by
  borelize X Y
  have e : f '' A = Prod.fst '' ((Prod.snd ⁻¹' A) ∩ {p : Y × X | f p.2 = p.1}) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(f x,x),⟨hx,rfl⟩,rfl⟩
    · rintro ⟨⟨y,x⟩,⟨hx,he⟩,rfl⟩
      exact ⟨x,hx,he⟩
  rw [e]
  exact project (restrictBorel (pullCont h continuous_snd)
    (isClosed_eq (hf.comp continuous_snd) continuous_fst).measurableSet).1

private theorem readPayoff {D P : Set X} {A : Set Y} {f : D → Y}
    (d : IsClosed D) (h : projective A) (c : Continuous f)
    (sub : P ⊆ D) (read : ∀ r : D, r.val ∈ P ↔ f r ∈ A) : projective P := by
  let := d.polishSpace
  have e : P = Subtype.val '' (f ⁻¹' A) := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x,sub hx⟩,(read _).mp hx,rfl⟩
    · rintro ⟨r,hr,rfl⟩
      exact (read r).mpr hr
  rw [e]
  exact push (pullCont h c) continuous_subtype_val

theorem determined (pd : PD) {M : Type} [Countable M] [TopologicalSpace M]
    [DiscreteTopology M] [PolishSpace M] (G : Game M) (h : projective G.payoff) :
    Determined G := by
  refine C06_01.reduction G {A | projective A} pd ?_
  intro e
  have c : Continuous (fun x : Stream M => e ∘ x) :=
    continuous_pi fun n => (continuous_of_discreteTopology (f := e)).comp (continuous_apply n)
  exact (restrictBorel (push h c) (C06_01.codingTopology G e).2.2.measurableSet).2

private theorem topological (pd : PD) {A : Set X} (ha : projective A) :
    C06_07.PerfectSetProperty A ∧ BaireMeasurableSet A := by
  cases isEmpty_or_nonempty X with
  | inl he =>
    rw [Set.eq_empty_of_isEmpty A]
    exact ⟨Or.inl countable_empty, isOpen_empty.baireMeasurableSet⟩
  | inr hn =>
    let := upgradeIsCompletelyMetrizable X
    let F : Set (X × Baire) := Prod.fst ⁻¹' A
    have proj : Prod.fst '' F = A := by ext; simp [F]
    have hF : projective F := pullCont ha continuous_fst
    obtain ⟨B,b⟩ := CategoryGame.existsBasis X
    obtain ⟨G,g⟩ := PerfectGame.exists_game B F
    obtain ⟨H,k⟩ := CategoryGame.existsGame b (CategoryGame.localized F)
    rw [← proj]
    constructor
    · apply C06_07.splitting b g
      apply determined pd
      obtain ⟨f,cf,hf⟩ := PerfectGame.reading B b g
      refine readPayoff (closedLive G) hF cf (fun r hr => ((g.2 r).mp hr).1) ?_
      intro r
      rw [g.2]
      constructor
      · rintro ⟨_,p,hp,hr⟩
        rwa [← (hf r p).mp hr]
      · intro hr
        exact ⟨r.property,f r,hr,(hf r _).mpr rfl⟩
    · apply C06_07.category b k
      apply determined pd
      have ho : IsOpen (CategoryGame.domainOpen (Spaces.dom F)) :=
        isOpen_sUnion fun _ hu => hu.1
      borelize X
      have hl : projective (CategoryGame.localized F) :=
        (restrictBorel hF (ho.isClosed_compl.prod isClosed_univ).measurableSet).1
      obtain ⟨f,cf,hf⟩ := CategoryGame.limit k
      exact readPayoff (closedBody H) hl cf H.legal fun r => (hf r).2.2.2

open CoverGame in
private theorem cover (pd : PD) (μ : Measure Cantor) (F : Set (Cantor × Cantor))
    (h : projective F) (ε : ℝ) : Determined (game μ F ε) := by
  classical
  let G := game μ F ε
  refine C06_01.reduction G {A | projective A} pd ?_
  intro e
  let d := Function.invFun e
  let D : Baire → Stream Move := fun w => d ∘ w
  let p := fun w => pair (D w)
  have cp : Continuous p := by
    apply Continuous.prodMk
    · exact continuous_pi fun i => (continuous_of_discreteTopology
        (f := fun j => ((d j).elim id (fun _ => (false,false))).1)).comp (continuous_apply (2*i))
    · exact continuous_pi fun i => (continuous_of_discreteTopology
        (f := fun j => ((d j).elim id (fun _ => (false,false))).2)).comp (continuous_apply (2*i))
  let R := {w : Baire | ∀ i, (p w).1 ∉ reply (D w) i}
  have hr : MeasurableSet R := by
    unfold R
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    let V : ℕ → Clopens Cantor := fun j => (d j).elim (fun _ => ⊥) id
    have eq : {w : Baire | (p w).1 ∉ reply (D w) i} =
        ⋃ j : ℕ, {w : Baire | w (2*i+1) = j} ∩
          ((fun w => (p w).1) ⁻¹' (V j : Set Cantor)ᶜ) := by
      ext w
      simp [V, reply, D]
    rw [eq]
    exact MeasurableSet.iUnion fun j =>
      ((isClosed_eq (continuous_apply _) continuous_const).measurableSet).inter
        ((V j).isClosed.isOpen_compl.measurableSet.preimage cp.fst.measurable)
  obtain ⟨he,hc,ho⟩ := C06_01.codingTopology G e
  have dec (x : Stream Move) : D (e ∘ x) = x :=
    funext fun n => Function.leftInverse_invFun e.injective (x n)
  have eq : (fun x => e ∘ x) '' G.payoff = p ⁻¹' F ∩ (C06_01.legalRuns G e ∩ R) := by
    rw [he]
    ext w
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨?_,⟨x,hx.1,rfl⟩,?_⟩
      · change pair (D (e ∘ x)) ∈ F
        rw [dec]
        exact hx.2.1
      · unfold R p
        simp only [mem_ofPred_eq,dec]
        exact hx.2.2
    · rintro ⟨hw,⟨x,hx,rfl⟩,hr'⟩
      change pair (D (e ∘ x)) ∈ F at hw
      unfold R p at hr'
      simp only [mem_ofPred_eq,dec] at hw hr'
      exact ⟨x,⟨hx,hw,hr'⟩,rfl⟩
  change projective (C06_01.coded G e)
  unfold C06_01.coded
  rw [eq]
  exact (restrictBorel (restrictBorel (pullCont h cp) (hc.measurableSet.inter hr)).1
    ho.measurableSet).2

private theorem cantorNullMeasurable (pd : PD) {A : Set Cantor} (h : projective A)
    (μ : Measure Cantor) [IsProbabilityMeasure μ] : NullMeasurableSet A μ := by
  let H := toMeasurable μ Aᶜ
  have hm : MeasurableSet H := measurableSet_toMeasurable _ _
  have hs : Aᶜ ⊆ H := subset_toMeasurable _ _
  let F : Set (Cantor × Cantor) := Prod.fst ⁻¹' (A ∩ H)
  have he : Prod.fst '' F = A ∩ H := by ext; simp [F]
  have hf : projective F := pullCont (restrictBorel h hm).1 continuous_fst
  have hn : μ (Prod.fst '' F) = 0 := by
    apply CoverGame.outer_null μ F _ (fun ε _ => cover pd μ F hf ε)
    rw [he]
    intro B hb sub
    have h1 : H ∩ B = B := inter_eq_self_of_subset_right (sub.trans inter_subset_right)
    have h2 : Aᶜ ∩ B = ∅ := eq_empty_of_forall_notMem fun x hx => hx.1 (sub hx.2).1
    have eq : μ (H ∩ B) = μ (Aᶜ ∩ B) :=
      Measure.measure_toMeasurable_inter hb (measure_ne_top _ _)
    rwa [h1,h2,measure_empty] at eq
  rw [he] at hn
  have e : A = (A ∩ H) ∪ Hᶜ := by
    ext x
    by_cases hx : x ∈ H
    · simp [hx]
    · have ha : x ∈ A := Classical.byContradiction fun h' => hx (hs h')
      simp [hx,ha]
  rw [e]
  exact (NullMeasurableSet.of_null hn).union hm.compl.nullMeasurableSet

theorem sets : Expected.sets.{u} := by
  intro pd X t p m b A h
  obtain ⟨ps,bp⟩ := topological pd h
  refine ⟨ps,bp,(universalMeasurabilityTests A).mp ?_⟩
  intro μ hμ
  by_cases hc : Countable X
  · exact (Set.to_countable A).measurableSet.nullMeasurableSet
  obtain ⟨e⟩ := C03_02.uncountable_equiv_cantor X hc
  have : IsProbabilityMeasure (μ.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr hμ
  have hn := cantorNullMeasurable pd (pull h e.symm.measurable) (μ.map e)
  simpa [Set.preimage_preimage] using hn.preimage (e.measurable.quasiMeasurePreserving μ)

theorem functions : Expected.functions.{u,v} := by
  intro pd X t p m b Y t' p' m' b' f h
  have test (V : Set Y) (hv : MeasurableSet V) : projective (f ⁻¹' V) := by
    have eq : f ⁻¹' V = Prod.fst '' ({p : X × Y | f p.1 = p.2} ∩ Prod.snd ⁻¹' V) := by
      ext x
      constructor
      · intro hx
        exact ⟨(x,f x),⟨rfl,hx⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨he,hy⟩,rfl⟩
        change f x = y at he
        change f x ∈ V
        rw [he]
        exact hy
    rw [eq]
    exact project (restrictBorel h (hv.preimage measurable_snd)).1
  exact ⟨fun V hv => (sets pd (test V hv)).2.1,
    fun μ hμ _ hv => (sets pd (test _ hv)).2.2 μ hμ⟩

end PC2D1.FND06.D01_08
