import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.HyperfiniteData
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D05_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.InternalMass

open Filter
namespace JointAnalysis.Loeb.Hyperfinite
universe u
variable {U : Ultrafilter ℕ} {X : Type u}

private theorem guarded [Nonempty X] (A : ℕ → Set X) (P : Star U X → Prop)
    (p : ℕ → X → Prop)
    (hp : ∀ x, P (starMk U x) ↔ ∀ᶠ i in (U : Filter ℕ), p i (x i)) :
    (∀ x ∈ realize (starMk U A), P x) ↔
      ∀ᶠ i in (U : Filter ℕ), ∀ x ∈ A i, p i x := by
  have he : {x | P x} = realize (starMk U (fun i => {x | p i x})) := by
    ext z
    obtain ⟨x, rfl⟩ := representative U X z
    exact hp x
  change realize (starMk U A) ⊆ {x | P x} ↔ _
  rw [he]
  exact inclusion U X A (fun i => {x | p i x})

private theorem witnesses [Nonempty X] (p : ℕ → X → Prop) :
    (∃ x : ℕ → X, ∀ᶠ i in (U : Filter ℕ), p i (x i)) ↔
      ∀ᶠ i in (U : Filter ℕ), ∃ x, p i x := by
  classical
  constructor
  · rintro ⟨x,h⟩
    exact h.mono fun i hi => ⟨x i, hi⟩
  · intro h
    exact ⟨fun i => if hi : ∃ x, p i x then hi.choose else Classical.arbitrary X,
      h.mono fun i hi => by simp only [hi, dite_true]; exact hi.choose_spec⟩

private theorem bijTransfer [Nonempty X] (A : ℕ → Set X) (n : ℕ → ℕ) (f : ℕ → X → ℕ) :
    Set.BijOn (evalFun (starMk U f)) (realize (starMk U A)) (Set.Icc 1 (starMk U n)) ↔
      ∀ᶠ i in (U : Filter ℕ), Set.BijOn (f i) (A i) (Set.Icc 1 (n i)) := by
  let B := fun i => Set.Icc 1 (n i)
  let F := evalFun (starMk U f)
  have seg : Set.Icc 1 (starMk U n) = realize (starMk U B) := by
    ext z
    obtain ⟨x,rfl⟩ := representative U ℕ z
    exact eventually_and.symm
  rw [seg]
  have hm : Set.MapsTo F (realize (starMk U A)) (realize (starMk U B)) ↔
      ∀ᶠ i in (U : Filter ℕ), Set.MapsTo (f i) (A i) (B i) :=
    guarded A (fun x => F x ∈ realize (starMk U B)) (fun i x => f i x ∈ B i) (fun _ => Iff.rfl)
  have hi : Set.InjOn F (realize (starMk U A)) ↔
      ∀ᶠ i in (U : Filter ℕ), Set.InjOn (f i) (A i) := by
    refine guarded A (fun x => ∀ y ∈ realize (starMk U A), F x = F y → x = y)
      (fun i x => ∀ y ∈ A i, f i x = f i y → x = y) ?_
    intro x
    refine guarded A (fun y => F (starMk U x) = F y → starMk U x = y)
      (fun i y => f i (x i) = f i y → x i = y) ?_
    intro y
    unfold F
    rw [application, application, mkEq, mkEq]
    change ((∀ᶠ i in (U : Filter ℕ), f i (x i) = f i (y i)) →
      (∀ᶠ i in (U : Filter ℕ), x i = y i)) ↔ _
    constructor
    · intro h
      by_cases e : ∀ᶠ i in (U : Filter ℕ), f i (x i) = f i (y i)
      · exact (h e).mono fun _ he _ => he
      · exact (Ultrafilter.eventually_not.mpr e).mono fun _ he h' => (he h').elim
    · exact fun h e => (h.and e).mono fun _ a => a.1 a.2
  have hs : Set.SurjOn F (realize (starMk U A)) (realize (starMk U B)) ↔
      ∀ᶠ i in (U : Filter ℕ), Set.SurjOn (f i) (A i) (B i) := by
    refine guarded B (fun y => y ∈ F '' realize (starMk U A))
      (fun i y => y ∈ f i '' A i) ?_
    intro y
    refine Iff.trans ?_ (witnesses (U := U) (fun i x => x ∈ A i ∧ f i x = y i))
    constructor
    · rintro ⟨z,hz,he⟩
      obtain ⟨x,rfl⟩ := representative U X z
      exact ⟨x, eventually_and.mpr ⟨hz, (mkEq U ℕ _ _).mp he⟩⟩
    · rintro ⟨x,h⟩
      exact ⟨starMk U x, (eventually_and.mp h).1, (mkEq U ℕ _ _).mpr (eventually_and.mp h).2⟩
  unfold Set.BijOn
  rw [eventually_and, eventually_and, ← hm, ← hi, ← hs]

theorem finite_iff : ∀ (U : Ultrafilter ℕ) {X : Type u} [Nonempty X] (A : ℕ → Set X),
  Hyperfinite (starMk U A) ↔ Large U (fun i => (A i).Finite) := by
  intro V Y _ A
  constructor
  · rintro ⟨N,F,h⟩
    obtain ⟨n,rfl⟩ := representative V ℕ N
    obtain ⟨f,rfl⟩ := representative V (Y → ℕ) F
    exact ((bijTransfer A n f).mp h).mono fun i hi =>
      hi.finite_iff_finite.mpr (Set.finite_Icc _ _)
  · intro h
    change ∀ᶠ i in (V : Filter ℕ), (A i).Finite at h
    have e : ∀ᶠ i in (V : Filter ℕ), ∃ n : ℕ, ∃ f : Y → ℕ,
        Set.BijOn f (A i) (Set.Icc 1 n) := by
      refine h.mono fun i hi => ?_
      obtain ⟨n,hn⟩ := hi.exists_encard_eq_coe
      refine ⟨n,hi.exists_bijOn_of_encard_eq ?_⟩
      rw [hn, ← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard]
      simp
    obtain ⟨n,hn⟩ := (witnesses _).mpr e
    obtain ⟨f,hf⟩ := (witnesses _).mpr hn
    exact ⟨starMk V n, starMk V f, (bijTransfer A n f).mpr hf⟩

theorem normalize : ∀ (U : Ultrafilter ℕ) {X : Type u} [Nonempty X] (A : ℕ → Set X),
  Hyperfinite (starMk U A) →
    starMk U (fun i => (↑(finitePart (A i)) : Set X)) = starMk U A ∧
    ∀ i, ¬ (A i).Finite → finitePart (A i) = ∅ := by
  intro V Y _ A h
  have he : ∀ᶠ i in (V : Filter ℕ), (A i).Finite := (finite_iff V A).mp h
  exact ⟨(mkEq V _ _ _).mpr (he.mono fun i hi => by simp [finitePart, hi]),
    fun i hi => by simp [finitePart, hi]⟩

theorem subsets : ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H A : InternalSet U X),
  A ∈ realize (subFamily H) ↔ realize A ⊆ realize H := by
  intro V Y _ H A
  obtain ⟨s,rfl⟩ := representative V _ H
  obtain ⟨t,rfl⟩ := representative V _ A
  exact (inclusion V Y t s).symm

theorem restrictSubset : ∀ (U : Ultrafilter ℕ) {X : Type u} (H A : ℕ → Set X),
  realize (starMk U (fun i => A i ∩ H i)) =
    realize (starMk U A) ∩ realize (starMk U H) := by
  intro V Y H A
  ext z
  obtain ⟨x,rfl⟩ := representative V _ z
  exact eventually_and

theorem maps : ∀ {U : Ultrafilter ℕ} {X : Type u} (H : InternalSet U X)
    (G : InternalSet U (X × ℝ)),
  G ∈ realize (mapFamily H) ↔ ∃ f : InternalFun U X ℝ, graphOn H f = G := by
  intro V Y H G
  obtain ⟨s,rfl⟩ := representative V _ H
  obtain ⟨t,rfl⟩ := representative V _ G
  refine Iff.trans (witnesses (U := V) (fun i f => restrictedGraph (s i) f = t i)).symm ?_
  constructor
  · rintro ⟨f,h⟩
    exact ⟨starMk V f, (mkEq V _ (fun i => restrictedGraph (s i) (f i)) t).mpr h⟩
  · rintro ⟨F,h⟩
    obtain ⟨f,rfl⟩ := representative V _ F
    exact ⟨f, (mkEq V _ (fun i => restrictedGraph (s i) (f i)) t).mp h⟩

theorem emptyGraph : ∀ {X : Type u},
  Set.range (restrictedGraph (∅ : Set X)) = {∅} := by
  intro Y
  ext G
  simp [restrictedGraph, eq_comm]

theorem evaluate : ∀ {U : Ultrafilter ℕ} {X : Type u} (H : InternalSet U X)
    (f : InternalFun U X ℝ) (x : Star U X) (y : StarReal U),
  Germ.map₂ Prod.mk x y ∈ realize (graphOn H f) ↔ x ∈ realize H ∧ evalFun f x = y := by
  intro V Y H F x y
  obtain ⟨s,rfl⟩ := representative V _ H
  obtain ⟨f,rfl⟩ := representative V _ F
  obtain ⟨a,rfl⟩ := representative V _ x
  obtain ⟨b,rfl⟩ := representative V _ y
  rw [application, mkEq]
  exact eventually_and

private theorem eqTransfer [Nonempty X] (A : ℕ → Set X) (f g : ℕ → X → ℝ) :
    Set.EqOn (evalFun (starMk U f)) (evalFun (starMk U g)) (realize (starMk U A)) ↔
      ∀ᶠ i in (U : Filter ℕ), ∀ x ∈ A i, f i x = g i x :=
  guarded A (fun x => evalFun (starMk U f) x = evalFun (starMk U g) x)
    (fun i x => f i x = g i x) (fun x => mkEq U ℝ (fun i => f i (x i)) (fun i => g i (x i)))

theorem graphExt : ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H : InternalSet U X) (f g : InternalFun U X ℝ),
  graphOn H f = graphOn H g ↔ Set.EqOn (evalFun f) (evalFun g) (realize H) := by
  intro V Y _ H F G
  constructor
  · intro h x hx
    have he := (evaluate H F x (evalFun F x)).mpr ⟨hx,rfl⟩
    rw [h, evaluate] at he
    exact he.2.symm
  · obtain ⟨s,rfl⟩ := representative V _ H
    obtain ⟨f,rfl⟩ := representative V _ F
    obtain ⟨g,rfl⟩ := representative V _ G
    intro h
    refine (mkEq V _ (fun i => restrictedGraph (s i) (f i))
      (fun i => restrictedGraph (s i) (g i))).mpr ?_
    refine ((eqTransfer s f g).mp h).mono fun i hi => ?_
    ext p
    exact and_congr_right fun hp => by rw [hi p.1 hp]

theorem sumMk : ∀ (U : Ultrafilter ℕ) {X : Type u} (s : ℕ → Finset X) (f : ℕ → X → ℝ),
  hfSum (starMk U (fun i => (↑(s i) : Set X))) (starMk U f) =
    starMk U (fun i => (s i).sum (f i)) := by
  intro V Y s f
  have e : (fun i => finitePart (↑(s i) : Set Y)) = s := by
    funext i
    simp [finitePart]
  change hyperSum (starMk V (fun i => finitePart (↑(s i) : Set Y))) _ = _
  rw [e, hyperSumMk]

private theorem inside (A : Set X) {x : X} (h : x ∈ finitePart A) : x ∈ A := by
  by_cases ha : A.Finite
  · simpa [finitePart, ha] using h
  · simp [finitePart, ha] at h

theorem sumCongr : ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (A B : InternalSet U X) (f g : InternalFun U X ℝ),
  realize A = realize B → Set.EqOn (evalFun f) (evalFun g) (realize A) →
    hfSum A f = hfSum B g := by
  intro V Y _ A B F G h
  obtain rfl := codeInjective V Y h
  obtain ⟨s,rfl⟩ := representative V _ A
  obtain ⟨f,rfl⟩ := representative V _ F
  obtain ⟨g,rfl⟩ := representative V _ G
  intro he
  exact (mkEq V _ (fun i => (finitePart (s i)).sum (f i))
    (fun i => (finitePart (s i)).sum (g i))).mpr
      (((eqTransfer s f g).mp he).mono fun i hi =>
        Finset.sum_congr rfl fun x hx => hi x (inside _ hx))

theorem sumLinear : ∀ {U : Ultrafilter ℕ} {X : Type u}
    (H : InternalSet U X) (f g : InternalFun U X ℝ) (a : StarReal U),
  hfSum H (f + g) = hfSum H f + hfSum H g ∧
  hfSum H (Germ.map₂ (fun c (k : X → ℝ) x => c * k x) a f) = a * hfSum H f := by
  intro V Y H F G a
  obtain ⟨s,rfl⟩ := representative V _ H
  obtain ⟨f,rfl⟩ := representative V _ F
  obtain ⟨g,rfl⟩ := representative V _ G
  obtain ⟨b,rfl⟩ := representative V _ a
  exact hyperSumLinear V (fun i => finitePart (s i)) f g b

theorem sumMono : ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H : InternalSet U X) (f g : InternalFun U X ℝ),
  (∀ x ∈ realize H, evalFun f x ≤ evalFun g x) → hfSum H f ≤ hfSum H g := by
  intro V Y _ H F G h
  obtain ⟨s,rfl⟩ := representative V _ H
  obtain ⟨f,rfl⟩ := representative V _ F
  obtain ⟨g,rfl⟩ := representative V _ G
  have e := (guarded (U := V) s
    (fun x => evalFun (starMk V f) x ≤ evalFun (starMk V g) x)
    (fun i x => f i x ≤ g i x) (fun _ => Iff.rfl)).mp h
  exact hyperSumMono V (fun i => finitePart (s i)) f g
    (e.mono fun i hi x hx => hi x (inside _ hx))

theorem sumBound : ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H : InternalSet U X) (f g : InternalFun U X ℝ),
  (∀ x ∈ realize H, evalFun (standard U (fun r : ℝ => |r|)) (evalFun f x) ≤ evalFun g x) →
  evalFun (standard U (fun r : ℝ => |r|)) (hfSum H f) ≤ hfSum H g := by
  intro V Y _ H F G h
  obtain ⟨s,rfl⟩ := representative V _ H
  obtain ⟨f,rfl⟩ := representative V _ F
  obtain ⟨g,rfl⟩ := representative V _ G
  have e := (guarded (U := V) s
    (fun x => evalFun (standard V (fun r : ℝ => |r|)) (evalFun (starMk V f) x) ≤
      evalFun (starMk V g) x)
    (fun i x => |f i x| ≤ g i x) (fun _ => Iff.rfl)).mp h
  exact hyperSumBound V (fun i => finitePart (s i)) f g
    (e.mono fun i hi x hx => hi x (inside _ hx))

theorem sumUnion : ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (A B C : InternalSet U X) (f : InternalFun U X ℝ),
  Hyperfinite C → Disjoint (realize A) (realize B) → realize C = realize A ∪ realize B →
    hfSum C f = hfSum A f + hfSum B f := by
  classical
  intro V Y _ A B C F hc hd hu
  obtain ⟨s,rfl⟩ := representative V _ A
  obtain ⟨t,rfl⟩ := representative V _ B
  obtain ⟨r,rfl⟩ := representative V _ C
  obtain ⟨f,rfl⟩ := representative V _ F
  have er : ∀ᶠ i in (V : Filter ℕ), (r i).Finite := (finite_iff V r).mp hc
  have eu : ∀ᶠ i in (V : Filter ℕ), r i = s i ∪ t i := by
    refine (setEquality V Y r (fun i => s i ∪ t i)).mp (hu.trans ?_)
    ext z
    obtain ⟨x,rfl⟩ := representative V _ z
    exact Ultrafilter.eventually_or.symm
  have ed := (guarded (U := V) s (fun x => x ∉ realize (starMk V t))
    (fun i x => x ∉ t i) (fun _ => Ultrafilter.eventually_not.symm)).mp
      (fun _ hx hy => Set.disjoint_left.mp hd hx hy)
  refine (mkEq V ℝ (fun i => (finitePart (r i)).sum (f i))
    (fun i => (finitePart (s i)).sum (f i) + (finitePart (t i)).sum (f i))).mpr ?_
  refine (er.and (eu.and ed)).mono fun i h => ?_
  obtain ⟨hr,he,hi⟩ := h
  have hs : (s i).Finite := hr.subset (he.symm ▸ Set.subset_union_left)
  have ht : (t i).Finite := hr.subset (he.symm ▸ Set.subset_union_right)
  have e : finitePart (r i) = finitePart (s i) ∪ finitePart (t i) := by
    ext x
    simp only [finitePart, hr, hs, ht, dite_true, Finset.mem_union, Set.Finite.mem_toFinset]
    rw [he, Set.mem_union]
  rw [e]
  exact Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy =>
    hi x (inside _ hx) (inside _ hy))

def isHyperfinite (H : InternalSet U X) := Hyperfinite H
noncomputable def subsetsOf (H : InternalSet U X) := subFamily H
noncomputable def mapsOn (H : InternalSet U X) := mapFamily H
noncomputable def graph (H : InternalSet U X) (f : InternalFun U X ℝ) := graphOn H f
noncomputable def sum (H : InternalSet U X) (f : InternalFun U X ℝ) := hfSum H f

private theorem allSeq [Nonempty X] (p : ℕ → X → Prop)
    (h : ∀ x : ℕ → X, ∀ᶠ i in (U : Filter ℕ), p i (x i)) :
    ∀ᶠ i in (U : Filter ℕ), ∀ x, p i x := by
  by_contra bad
  have e := Ultrafilter.eventually_not.mpr bad
  obtain ⟨x,hx⟩ := (witnesses (U := U) (fun i x => ¬p i x)).mpr
    (e.mono fun _ hi => not_forall.mp hi)
  exact Ultrafilter.eventually_not.mp hx (h x)

theorem graphCriterion : ∀ {U : Ultrafilter ℕ} {X : Type u} [Nonempty X]
    (H : InternalSet U X) (G : InternalSet U (X × ℝ)),
  G ∈ realize (mapFamily H) ↔
    ∀ x : Star U X, ∃ y : StarReal U, ∀ z : StarReal U,
      Germ.map₂ Prod.mk x z ∈ realize G ↔ x ∈ realize H ∧ y = z := by
  intro V Y _ H G
  constructor
  · intro h x
    obtain ⟨F,rfl⟩ := (maps H G).mp h
    exact ⟨evalFun F x, evaluate H F x⟩
  obtain ⟨s,rfl⟩ := representative V _ H
  obtain ⟨t,rfl⟩ := representative V _ G
  intro h
  have e : ∀ᶠ i in (V : Filter ℕ), ∀ x : Y, ∃ y : ℝ, ∀ z : ℝ,
      (x,z) ∈ t i ↔ x ∈ s i ∧ y = z := by
    apply allSeq
    intro x
    obtain ⟨b,hb⟩ := h (starMk V x)
    obtain ⟨y,rfl⟩ := representative V _ b
    apply (witnesses _).mp
    refine ⟨y, allSeq _ ?_⟩
    intro z
    have he := hb (starMk V z)
    rw [mkEq] at he
    change (∀ᶠ i in (V : Filter ℕ), (x i,z i) ∈ t i) ↔
      (∀ᶠ i in (V : Filter ℕ), x i ∈ s i) ∧ (∀ᶠ i in (V : Filter ℕ), y i = z i) at he
    rw [← eventually_and] at he
    exact eventually_and.mpr ⟨Ultrafilter.eventually_imp.mpr he.mp,
      Ultrafilter.eventually_imp.mpr he.mpr⟩ |>.mono fun _ hi => ⟨hi.1, hi.2⟩
  refine e.mono fun i hi => ?_
  choose f hf using hi
  refine ⟨f, ?_⟩
  ext p
  exact (hf p.1 p.2).symm

end JointAnalysis.Loeb.Hyperfinite
