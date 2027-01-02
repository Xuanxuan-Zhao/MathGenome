import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomRouteSelection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomAssocPresentation

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height.GeometricRoute.Selection
open Filtration ConvolutionSpec

section
variable [ModelCategory Sp.{0}]

theorem precomp {T S H L : Sp.{0}} (π : T ⟶ S) {f g : H ⟶ T} (h : Vertical π f g)
    (u : L ⟶ H) : Vertical π (u ≫ f) (u ≫ g) := by
  refine Relation.ReflTransGen.lift (p := Move π) (fun z : H ⟶ T => u ≫ z) ?_ f g h
  rintro _ _ ⟨A,B,p,hp,wp,t,v,ht,a,b,hab,rfl,rfl⟩
  exact ⟨A,B,p,hp,wp,t,v,ht,u ≫ a,u ≫ b,by rw [Category.assoc,hab,Category.assoc],
    (Category.assoc _ _ _).symm,(Category.assoc _ _ _).symm⟩

theorem postcomp {T S H : Sp.{0}} (π : T ⟶ S) {f g : H ⟶ T} (h : Vertical π f g)
    (e : T ⟶ T) (he : e ≫ π = π) : Vertical π (f ≫ e) (g ≫ e) := by
  refine Relation.ReflTransGen.lift (p := Move π) (fun z : H ⟶ T => z ≫ e) ?_ f g h
  rintro _ _ ⟨A,B,p,hp,wp,t,v,ht,a,b,hab,rfl,rfl⟩
  exact ⟨A,B,p,hp,wp,t ≫ e,v,by rw [Category.assoc,he,ht],a,b,hab,
    Category.assoc _ _ _,Category.assoc _ _ _⟩

end

/-- If every increasing sequence in a tail contains an edge, eventually
every vertex has unboundedly many outgoing neighbors. -/
private lemma threshold (i : ℕ) (R : ℕ → ℕ → Prop)
    (recurs : ∀ n : ℕ → ℕ, StrictMono n → (∀ m, i ≤ n m) →
      ∃ a b, a < b ∧ R (n a) (n b)) :
    ∃ N, ∀ a ≥ N, ∀ M, ∃ b ≥ M, R a b := by
  by_contra! bad
  choose f hf bound hbound using bad
  let arg : ℕ → ℕ := Nat.rec i (fun _ a => max (f a + 1) (bound a))
  let n (a : ℕ) := f (arg a)
  have step (a : ℕ) : max (n a + 1) (bound (arg a)) ≤ n (a+1) := hf _
  have inc : StrictMono n := strictMono_nat_of_lt_succ fun a =>
    (le_max_left _ _).trans (step a)
  obtain ⟨a,b,hab,r⟩ := recurs n inc (fun m => (hf i).trans (inc.monotone (Nat.zero_le m)))
  exact hbound (arg a) (n b) (((le_max_right _ _).trans (step a)).trans (inc.monotone hab)) r

private lemma chain {A : ℕ → Type*} (R : ∀ i, A i → A (i+1) → Prop)
    (start : A 0) (extend : ∀ i a, ∃ b, R i a b) :
    ∃ s : ∀ i, A i, ∀ i, R i (s i) (s (i+1)) := by
  choose f hf using extend
  let s : ∀ i, A i := Nat.rec (motive := A) start f
  exact ⟨s, fun i => hf i (s i)⟩

variable [ModelCategory Sp.{0}]
private abbrev stage (i : ℕ) : Index := ⟨i⟩

set_option maxHeartbeats 800000 in
theorem select {D : Index ⥤ Sp.{0}} (c : Cocone D) {T : Sp.{0}} (π : T ⟶ c.pt)
    (x : ∀ i, SectionAt c π i) (hr : Recurs c π x) :
    ∃ y : ∀ i, SectionAt c π i, ∀ i, Vertical π (y i).val
      (D.map (TelescopeSpec.step i) ≫ (y (TelescopeSpec.next i)).val) := by
  let restrict (i a : ℕ) (h : i ≤ a) :=
    D.map (homOfLE (show stage i ≤ stage a from h)) ≫ (x (stage a)).val
  let R (i a b : ℕ) : Prop :=
    ∃ (ha : i ≤ a) (hb : i ≤ b) (e : T ⟶ T), e ≫ π = π ∧
      Vertical π (restrict i a ha) (restrict i b hb ≫ e)
  have plentiful (i : ℕ) : ∃ N, ∀ a ≥ N, ∀ M, ∃ b ≥ M, R i a b := by
    apply threshold i
    intro n hn hi
    obtain ⟨a,b,hab,e,he,v⟩ := hr (stage i) (fun m => stage (n m))
      (fun _ _ h => hn h) (fun m => hi m)
    refine ⟨a,b,hab,hi a,hi b,e,he,?_⟩
    unfold restrict
    rw [Category.assoc]
    exact v
  choose N hN using plentiful
  -- Each state records a sufficiently late stage and all corrections so far.
  let A (i : ℕ) := {a : ℕ // i ≤ a ∧ N i ≤ a} × {e : T ⟶ T // e ≫ π = π}
  let y (i : ℕ) (s : A i) : SectionAt c π (stage i) :=
    ⟨restrict i s.1.val s.1.property.1 ≫ s.2.val, by
      rw [Category.assoc,s.2.property]
      unfold restrict
      rw [Category.assoc,(x _).property,c.w]⟩
  let edge (i : ℕ) (s : A i) (t : A (i+1)) : Prop :=
    Vertical π (y i s).val (D.map (TelescopeSpec.step (stage i)) ≫ (y (i+1) t).val)
  have extend (i : ℕ) (s : A i) : ∃ t, edge i s t := by
    obtain ⟨b,hb,ha,hb',e,he,v⟩ := hN i s.1.val s.1.property.2
      (max (s.1.val+1) (N (i+1)))
    have hi : i+1 ≤ b := (Nat.succ_le_succ ha).trans ((le_max_left _ _).trans hb)
    refine ⟨⟨⟨b,hi,(le_max_right _ _).trans hb⟩,
      ⟨e ≫ s.2.val,by rw [Category.assoc,s.2.property,he]⟩⟩,?_⟩
    have w := postcomp π v s.2.val s.2.property
    change Vertical π (restrict i s.1.val ha ≫ s.2.val)
      (D.map (homOfLE (show stage i ≤ stage (i+1) from Nat.le_succ i)) ≫ restrict (i+1) b hi ≫ e ≫ s.2.val)
    unfold restrict at w ⊢
    simp only [Category.assoc] at w ⊢
    rw [← Category.assoc (D.map (homOfLE (show stage i ≤ stage (i+1) from Nat.le_succ i))),← D.map_comp]
    exact w
  let start : A 0 := ⟨⟨N 0,Nat.zero_le _,le_rfl⟩,⟨𝟙 T,Category.id_comp _⟩⟩
  obtain ⟨s,hs⟩ := chain edge start extend
  exact ⟨fun i => y i.down (s i.down),fun i => hs i.down⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Height.GeometricRoute.Selection
