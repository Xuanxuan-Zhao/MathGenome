import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BNumerable
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ReductionOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.UnitSphereGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.UnitSphereHorns
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.SingularKan
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.MinimalKanRealizationLifting
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.MinimalKanFactorization
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanWhitehead
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SphereComparison
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.StableReduction
noncomputable section
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory Filter
open scoped Simplicial
namespace IndexGeometry.TOP08.Stable
open Ordered
set_option backward.isDefEq.respectTransparency false
variable {I : Type 1} [Preorder I] [IsDirectedOrder I] [Nonempty I]
  {A B : I ⥤ Base} {X : Base} [X.Finite] {i l : I}

lemma eventuallyEqual (u : X ⟶ A.obj i) (v : X ⟶ A.obj l)
    (h : u ≫ colimit.ι A i = v ≫ colimit.ι A l) :
    ∀ᶠ k in atTop, ∀ (f : i ⟶ k) (g : l ⟶ k), u ≫ A.map f = v ≫ A.map g := by
  obtain ⟨m, p, q, e⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
    (colimit.isColimit A) u v h
  filter_upwards [eventually_ge_atTop m] with k hk f g
  rw [Subsingleton.elim f (p ≫ homOfLE hk), Subsingleton.elim g (q ≫ homOfLE hk),
    Functor.map_comp, Functor.map_comp, ← Category.assoc, e, Category.assoc]

lemma factor (u : X ⟶ colimit A) :
    ∃ (m : I) (v : X ⟶ A.obj m), v ≫ colimit.ι A m = u :=
  IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit A) u

theorem descent : Descent := by
  intro I _ _ _ A B J X _ i r a
  obtain ⟨l,v,hv⟩ := factor (A := A) a.vector
  obtain ⟨m,p,hp⟩ := factor (A := B) a.path
  have h₀ := eventuallyEqual (A := B) (ι₀ ≫ p) (v ≫ J.app l) (by
    rw [Category.assoc, hp, a.start, ← hv, Category.assoc, ι_colimMap, Category.assoc])
  have h₁ := eventuallyEqual (A := B) (ι₁ ≫ p) r (by
    rw [Category.assoc, hp, a.finish])
  obtain ⟨k, e, d, hi, hl, hm⟩ := (h₀.and (h₁.and ((eventually_ge_atTop i).and
    ((eventually_ge_atTop l).and (eventually_ge_atTop m))))).exists
  refine ⟨k, homOfLE hi, ⟨v ≫ A.map (homOfLE hl), p ≫ B.map (homOfLE hm), ?_, ?_⟩, ?_, ?_⟩
  · rw [← Category.assoc, e _ (homOfLE hl), Category.assoc, ← J.naturality, Category.assoc]
  · rw [← Category.assoc, d _ (homOfLE hi)]
  · simp only [Category.assoc, colimit.w, hv]
  · simp only [Category.assoc, colimit.w, hp]

lemma descendOver (J : A ⟶ B) (r : X ⟶ B.obj i) {s : X ⟶ colimit B}
    (w : s = r ≫ colimit.ι B i) (h : Lift (colimMap J) s) :
    ∃ (k : I) (f : i ⟶ k) (b : Lift (J.app k) (r ≫ B.map f)),
      b.vector ≫ colimit.ι A k = h.vector ∧ b.path ≫ colimit.ι B k = h.path := by
  subst s
  exact descent J r h

theorem detection : Detection := by
  intro I _ _ _ A B J X _ i r a b
  constructor
  · rintro ⟨h,va,vb,pa,pb⟩
    obtain ⟨l,f,t,hv,hp⟩ := descendOver J (fst X Δ[1] ≫ r) (Category.assoc _ _ _).symm h
    have e₀ := eventuallyEqual (A := A) (ι₀ ≫ t.vector) a.vector (by
      rw [Category.assoc, hv]; exact va)
    have e₁ := eventuallyEqual (A := A) (ι₁ ≫ t.vector) b.vector (by
      rw [Category.assoc, hv]; exact vb)
    have d₀ := eventuallyEqual (A := B) ((ι₀ : X ⟶ X ⊗ Δ[1]) ▷ Δ[1] ≫ t.path) a.path (by
      rw [Category.assoc, hp]; exact pa)
    have d₁ := eventuallyEqual (A := B) ((ι₁ : X ⟶ X ⊗ Δ[1]) ▷ Δ[1] ≫ t.path) b.path (by
      rw [Category.assoc, hp]; exact pb)
    obtain ⟨k,ea,eb,da,db,hl⟩ := (e₀.and (e₁.and (d₀.and (d₁.and (eventually_ge_atTop l))))).exists
    let g := homOfLE hl
    refine ⟨k, f ≫ g, ⟨t.vector ≫ A.map g, t.path ≫ B.map g, (stage J g t).start, ?_⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [← Category.assoc, t.finish, Category.assoc, Category.assoc,
        Functor.map_comp]
    · exact (Category.assoc _ _ _).symm.trans (ea g (f ≫ g))
    · exact (Category.assoc _ _ _).symm.trans (eb g (f ≫ g))
    · exact (Category.assoc _ _ _).symm.trans (da g (f ≫ g))
    · exact (Category.assoc _ _ _).symm.trans (db g (f ≫ g))
  · rintro ⟨k,f,h,va,vb,pa,pb⟩
    refine ⟨⟨h.vector ≫ colimit.ι A k, h.path ≫ colimit.ι B k, (stabilize J h).start, ?_⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [← Category.assoc, h.finish, Category.assoc, Category.assoc, colimit.w]
    · rw [← Category.assoc, va]; simp [stage, stabilize]
    · rw [← Category.assoc, vb]; simp [stage, stabilize]
    · rw [← Category.assoc, pa]; simp [stage, stabilize]
    · rw [← Category.assoc, pb]; simp [stage, stabilize]


variable {J : A ⟶ B} {z : X ⟶ colimit B}

omit [X.Finite] in
private lemma congrConnects {V G : Base} {j : V ⟶ G} {s t : X ⟶ G}
    {a b : Lift j s} {c d : Lift j t}
    (w : s = t) (v : a.vector = c.vector) (p : a.path = c.path)
    (u : b.vector = d.vector) (q : b.path = d.path) :
    Connects a b ↔ Connects c d := by
  subst t
  cases a; cases b; cases c; cases d
  simp only at *; subst_vars; rfl

omit [X.Finite] in
@[simp] private lemma castVector {V G : Base} {j : V ⟶ G} {s t : X ⟶ G}
    (e : s = t) (a : Lift j s) : (e ▸ a : Lift j t).vector = a.vector := by
  subst t; rfl

omit [X.Finite] in
@[simp] private lemma castPath {V G : Base} {j : V ⟶ G} {s t : X ⟶ G}
    (e : s = t) (a : Lift j s) : (e ▸ a : Lift j t).path = a.path := by
  subst t; rfl

omit [X.Finite] [IsDirectedOrder I] [Nonempty I] in
private lemma common (a b : Rep J z) {k : I} (f : a.index ⟶ k) (g : b.index ⟶ k)
    (e : a.ref ≫ B.map f = b.ref ≫ B.map g) :
    Connects a.realize b.realize ↔
      Connects (stabilize J (stage J f a.data))
        (stabilize J (e.symm ▸ stage J g b.data : Lift (J.app k) (a.ref ≫ B.map f))) := by
  apply congrConnects
  · simp [a.over]
  all_goals simp [Rep.realize, stabilize, stage]

lemma together_iff (a b : Rep J z) :
    Together a b ↔ Connects a.realize b.realize := by
  constructor
  · rintro ⟨k,f,g,e,h⟩
    apply (common a b f g e).mpr
    apply (detection J _ _).mpr
    refine ⟨k, 𝟙 k, ?_⟩
    exact (congrConnects (by simp) (by simp [stage]) (by simp [stage])
      (by simp [stage]) (by simp [stage])).mp h
  · intro h
    obtain ⟨m,f,g,e⟩ := IsFinitelyPresentable.exists_eq_of_isColimit (colimit.isColimit B)
      a.ref b.ref (a.over.trans b.over.symm)
    obtain ⟨k,u,H⟩ := (detection J _ _).mp ((common a b f g e).mp h)
    have w : a.ref ≫ B.map (f ≫ u) = b.ref ≫ B.map (g ≫ u) := by
      rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, e, Category.assoc]
    refine ⟨k, f ≫ u, g ≫ u, w, ?_⟩
    refine (congrConnects (a := stage J u (stage J f a.data))
      (b := stage J u (e.symm ▸ stage J g b.data : Lift (J.app m) (a.ref ≫ B.map f)))
      ?_ ?_ ?_ ?_ ?_).mp H
    all_goals simp [stage]

lemma onto (J : A ⟶ B) (z : X ⟶ colimit B) :
    Function.Surjective (Rep.realize (J := J) (z := z)) := by
  intro h
  obtain ⟨i,r,e⟩ := factor (A := B) z
  obtain ⟨k,f,a,v,p⟩ := descendOver J r e.symm h
  refine ⟨⟨k,r ≫ B.map f, by simp [e],a⟩, ?_⟩
  cases h
  simp only [Rep.realize, stabilize, Lift.mk.injEq]
  exact ⟨v,p⟩

theorem classes : Classes := by
  intro I _ _ _ A B J X _ z
  let d := Function.surjInv (onto J z)
  have hd : ∀ x, (d x).realize = x := Function.surjInv_eq (onto J z)
  let f := Quot.map (Rep.realize (J := J) (z := z)) (fun a b => (together_iff a b).mp)
  let g := Quot.map (ra := Connects) (rb := Together) d (by
    intro a b h
    rwa [together_iff, hd, hd])
  refine ⟨⟨f,g,?_,?_⟩, fun _ => rfl⟩
  · intro q
    induction q using Quot.inductionOn with
    | h a =>
      apply Quot.sound
      rw [together_iff, hd]
      exact ⟨a.realize.res (fst _ _), by simp [Lift.res], by simp [Lift.res],
        by simp [Lift.res, ← comp_whiskerRight_assoc],
        by simp [Lift.res, ← comp_whiskerRight_assoc]⟩
  · intro q
    induction q using Quot.inductionOn with
    | h a => exact congrArg (Quot.mk _) (hd a)

open SSet.modelCategoryQuillen HomotopicalAlgebra

private lemma extendPath {U W Y : Base} (i : U ⟶ W) [Mono i] (hY : KanComplex Y)
    (s : W ⟶ Y) (p : U ⊗ Δ[1] ⟶ Y) (h : i ≫ s = ι₀ ≫ p) :
    ∃ K : W ⊗ Δ[1] ⟶ Y, ι₀ ≫ K = s ∧ i ▷ Δ[1] ≫ K = p := by
  obtain ⟨K,h₀,e,_⟩ := FamilyExtension.liftFromStart (p := terminal.from Y)
    hY s p (terminal.from _) h (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)
  exact ⟨K,h₀,e⟩

theorem strictification : Strictification := by
  intro V G D hm hg
  let T (n : ℕ) := {p : V.obj n ⊗ Δ[1] ⟶ G.obj n // ι₀ ≫ p = D.j n}
  have step (n : ℕ) (p : T n) :
      ∃ q : T (n+1), ∃ L : (V.obj n ⊗ Δ[1]) ⊗ Δ[1] ⟶ G.obj (n+1),
        ι₀ ≫ L = D.H n ∧
        (ι₁ : V.obj n ⟶ V.obj n ⊗ Δ[1]) ▷ Δ[1] ≫ L = p.val ≫ nextMap G n ∧
        diag _ ≫ L = nextMap V n ▷ Δ[1] ≫ q.val := by
    have : Mono (ι₁ : V.obj n ⟶ V.obj n ⊗ Δ[1]) := mono_of_mono_fac (ι₁_fst _)
    obtain ⟨L,h₀,h₁⟩ := extendPath ι₁ (hg (n+1)) (D.H n) (p.val ≫ nextMap G n)
      (by rw [D.finish, ← Category.assoc, p.property])
    have e : ι₀ ≫ diag (V.obj n) = ι₀ ≫ ι₀ := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro x
      rfl
    obtain ⟨q,hq,w⟩ := extendPath (nextMap V n) (hg (n+1)) (D.j (n+1)) (diag _ ≫ L)
      (by rw [← Category.assoc, e, Category.assoc, h₀, D.start])
    exact ⟨⟨q,hq⟩,L,h₀,h₁,w.symm⟩
  let P : ∀ n, T n := Nat.rec (motive := T) ⟨fst _ _ ≫ D.j 0, by simp⟩
    (fun n p => (step n p).choose)
  have tri (n : ℕ) : ∃ L : (V.obj n ⊗ Δ[1]) ⊗ Δ[1] ⟶ G.obj (n+1),
        ι₀ ≫ L = D.H n ∧
        (ι₁ : V.obj n ⟶ V.obj n ⊗ Δ[1]) ▷ Δ[1] ≫ L = (P n).val ≫ nextMap G n ∧
        diag _ ≫ L = nextMap V n ▷ Δ[1] ≫ (P (n+1)).val :=
    (step n (P n)).choose_spec
  have nat (n : ℕ) : nextMap V n ≫ ι₁ ≫ (P (n+1)).val =
      (ι₁ ≫ (P n).val) ≫ nextMap G n := by
    obtain ⟨L,_,h,w⟩ := tri n
    have e : ι₁ ≫ diag (V.obj n) = ι₁ ≫ (ι₁ : V.obj n ⟶ _) ▷ Δ[1] := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro x
      rfl
    rw [← Category.assoc, ← ι₁_comp, Category.assoc, ← w, ← Category.assoc, e,
      Category.assoc, h, Category.assoc]
  exact ⟨NatTrans.ofSequence (F := V) (G := G) (fun n => ι₁ ≫ (P n).val) nat,
    fun n => (P n).val, fun n => (P n).property, fun _ => rfl, tri⟩


theorem stageConditions : StageConditions := by
  constructor
  · intro U n
    have hm : Mono (addLine U n) := by
      constructor
      intro Y f g e
      ext y
      have h : U.step (n+3) (f y).down = U.step (n+3) (g y).down :=
        congrArg ULift.down (ConcreteCategory.congr_hom e y)
      apply (U.emb (n+3)).injective
      rw [← U.compat, h, U.compat]
    unfold nextMap vectorStages
    rw [Functor.ofSequence_map_homOfLE_succ]
    infer_instance
  · intro t n
    exact FamilyExtension.horns ⟨n+1+3, by omega⟩

theorem towerClasses : TowerClasses := by
  intro U t j X _ s
  exact classes (Functor.whiskerLeft reindex j) s
namespace Cylinder
theorem universalProperty : UniversalProperty := by
  intro E B Y p a h b e d
  refine ⟨desc p a h b e d, ?_, ?_⟩
  · simp [desc, south, north, belt]
  · rintro u ⟨hu,hv,hw⟩
    apply pushout.hom_ext
    · apply pushout.hom_ext
      · simpa [desc, south] using hu
      · simpa [desc, belt] using hv
    · simpa [desc, north] using hw
end Cylinder
namespace Cylinder
variable {E B L Y : Base}

lemma paramDesc (p : E ⟶ B) (a : B ⊗ L ⟶ Y) (h : (E ⊗ Δ[1]) ⊗ L ⟶ Y)
    (b : B ⊗ L ⟶ Y) (e : p ▷ L ≫ a = (ι₀ : E ⟶ E ⊗ Δ[1]) ▷ L ≫ h)
    (d : (ι₁ : E ⟶ E ⊗ Δ[1]) ▷ L ≫ h = p ▷ L ≫ b) :
    ∃ v : Double p ⊗ L ⟶ Y, south p ▷ L ≫ v = a ∧ belt p ▷ L ≫ v = h ∧
      north p ▷ L ≫ v = b := by
  let l := pushout.inl p (ι₀ : E ⟶ E ⊗ Δ[1])
  let r := pushout.inr p (ι₀ : E ⟶ E ⊗ Δ[1])
  have P : IsPushout (p ▷ L) ((ι₀ : E ⟶ E ⊗ Δ[1]) ▷ L) (l ▷ L) (r ▷ L) :=
    (IsPushout.of_hasPushout _ _).map (tensorRight L)
  have Q : IsPushout (attach p ▷ L) (p ▷ L) (pushout.inl (attach p) p ▷ L)
      (north p ▷ L) := (IsPushout.of_hasPushout _ _).map (tensorRight L)
  have w : attach p ▷ L ≫ P.desc a h e = p ▷ L ≫ b := by
    change (ι₁ ≫ r) ▷ L ≫ _ = _
    rw [comp_whiskerRight_assoc, P.inr_desc, d]
  refine ⟨Q.desc _ _ w, ?_, ?_, Q.inr_desc _ _ _⟩
  · unfold south
    rw [comp_whiskerRight_assoc, Q.inl_desc]
    exact P.inl_desc _ _ _
  · unfold belt
    rw [comp_whiskerRight_assoc, Q.inl_desc]
    exact P.inr_desc _ _ _

lemma paramExt (p : E ⟶ B) {v w : Double p ⊗ L ⟶ Y}
    (a : south p ▷ L ≫ v = south p ▷ L ≫ w)
    (h : belt p ▷ L ≫ v = belt p ▷ L ≫ w)
    (b : north p ▷ L ≫ v = north p ▷ L ≫ w) : v = w := by
  apply ((IsPushout.of_hasPushout (attach p) p).map (tensorRight L)).hom_ext
  · apply ((IsPushout.of_hasPushout p (ι₀ : E ⟶ E ⊗ Δ[1])).map (tensorRight L)).hom_ext
    · simp only [south, comp_whiskerRight_assoc] at a
      exact a
    · simp only [belt, comp_whiskerRight_assoc] at h
      exact h
  · exact b

theorem parameterAction : ParameterAction := by
  intro E F B C L p q u f hf
  have e : p ▷ L ≫ u ≫ south q =
      (ι₀ : E ⟶ E ⊗ Δ[1]) ▷ L ≫ withInterval f ≫ belt q := by
    have t : (ι₀ : E ⟶ E ⊗ Δ[1]) ▷ L ≫ withInterval f = f ≫ ι₀ := by
      apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [← Category.assoc, ← hf, Category.assoc, ← Category.assoc _ (withInterval f), t,
      Category.assoc]
    unfold south belt
    rw [← Category.assoc q, pushout.condition, Category.assoc]
  have d : (ι₁ : E ⟶ E ⊗ Δ[1]) ▷ L ≫ withInterval f ≫ belt q =
      p ▷ L ≫ u ≫ north q := by
    have t : (ι₁ : E ⟶ E ⊗ Δ[1]) ▷ L ≫ withInterval f = f ≫ ι₁ := by
      apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [← Category.assoc, t, Category.assoc, ← Category.assoc (p ▷ L), ← hf,
      Category.assoc, ← (IsPushout.of_hasPushout (attach q) q).w]
    unfold attach belt
    rw [Category.assoc]
  obtain ⟨v,a,h,b⟩ := paramDesc p _ _ _ e d
  refine ⟨v, ⟨a,h,b,?_⟩, ?_⟩
  · apply paramExt p
    · rw [← Category.assoc, a, ← comp_whiskerRight_assoc]
      simp [south, projection, desc]
    · rw [← Category.assoc, h, ← comp_whiskerRight_assoc]
      simp only [belt, projection, desc, Category.assoc, pushout.inl_desc, pushout.inr_desc]
      rw [← Category.assoc, comp_whiskerRight_assoc, ← hf, ← Category.assoc]
      rfl
    · rw [← Category.assoc, b, ← comp_whiskerRight_assoc]
      simp [north, projection, desc]
  · rintro w ⟨a',h',b',_⟩
    exact paramExt p (a'.trans a.symm) (h'.trans h.symm) (b'.trans b.symm)
end Cylinder

namespace Cylinder
variable {E F B D : Base} {p : E ⟶ B} {q : F ⟶ D} {u : B ⟶ D} {f : E ⟶ F}

@[reassoc (attr := simp)] lemma south_proj (p : E ⟶ B) : south p ≫ projection p = 𝟙 _ := by
  simp [south, projection, desc]
@[reassoc (attr := simp)] lemma north_proj (p : E ⟶ B) : north p ≫ projection p = 𝟙 _ := by
  simp [north, projection, desc]
@[reassoc (attr := simp)] lemma belt_proj (p : E ⟶ B) : belt p ≫ projection p = fst _ _ ≫ p := by
  simp [belt, projection, desc]
@[reassoc (attr := simp)] lemma south_map (w : p ≫ u = f ≫ q) :
    south p ≫ mapOver w = u ≫ south q := by simp [mapOver, south, desc]
@[reassoc (attr := simp)] lemma north_map (w : p ≫ u = f ≫ q) :
    north p ≫ mapOver w = u ≫ north q := by simp [mapOver, north, desc]
@[reassoc (attr := simp)] lemma belt_map (w : p ≫ u = f ≫ q) :
    belt p ≫ mapOver w = f ▷ Δ[1] ≫ belt q := by simp [mapOver, belt, desc]

lemma hom_ext {v w : Double p ⟶ D} (a : south p ≫ v = south p ≫ w)
    (h : belt p ≫ v = belt p ≫ w) (b : north p ≫ v = north p ≫ w) : v = w := by
  apply pushout.hom_ext
  · apply pushout.hom_ext
    · simpa only [south, Category.assoc] using a
    · simpa only [belt, Category.assoc] using h
  · exact b

lemma mapOver_proj (w : p ≫ u = f ≫ q) :
    projection p ≫ u = mapOver w ≫ projection q := by
  apply hom_ext
  · rw [← Category.assoc, south_proj, ← Category.assoc, south_map, Category.assoc, south_proj, Category.id_comp, Category.comp_id]
  · rw [← Category.assoc, belt_proj, ← Category.assoc (belt p), belt_map, Category.assoc (f ▷ Δ[1]), belt_proj, whiskerRight_fst_assoc, Category.assoc, w]
  · rw [← Category.assoc, north_proj, ← Category.assoc, north_map, Category.assoc, north_proj, Category.id_comp, Category.comp_id]

lemma casesAt (p : E ⟶ B) (i : Ordered.C) (x : (Double p).obj i) :
    (∃ b, (south p).app i b = x) ∨ (∃ y, (belt p).app i y = x) ∨
      ∃ b, (north p).app i b = x := by
  rcases Types.eq_or_eq_of_isPushout ((IsPushout.of_hasPushout (attach p) p).app i) x with
    ⟨z,rfl⟩ | h
  · rcases Types.eq_or_eq_of_isPushout
      ((IsPushout.of_hasPushout p (ι₀ : E ⟶ E ⊗ Δ[1])).app i) z with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · exact .inl ⟨y,rfl⟩
    · exact .inr (.inl ⟨y,rfl⟩)
  · exact .inr (.inr h)

private lemma descAt (p : E ⟶ B) (i : Ordered.C) {Y : Type 1}
    (a : B.obj i → Y) (h : (E ⊗ Δ[1]).obj i → Y) (b : B.obj i → Y)
    (e : ∀ x, a (p.app i x) = h ((ι₀ : E ⟶ E ⊗ Δ[1]).app i x))
    (d : ∀ x, h ((ι₁ : E ⟶ E ⊗ Δ[1]).app i x) = b (p.app i x)) :
    ∃ v : (Double p).obj i → Y, (∀ x, v ((south p).app i x) = a x) ∧
      (∀ x, v ((belt p).app i x) = h x) ∧ (∀ x, v ((north p).app i x) = b x) := by
  let P := (IsPushout.of_hasPushout p (ι₀ : E ⟶ E ⊗ Δ[1])).app i
  let Q := (IsPushout.of_hasPushout (attach p) p).app i
  let k := P.desc (↾a) (↾h) (ConcreteCategory.hom_ext _ _ e)
  have ka (x) : k ((pushout.inl p (ι₀ : E ⟶ E ⊗ Δ[1])).app i x) = a x :=
    ConcreteCategory.congr_hom (P.inl_desc _ _ _) x
  have kh (x) : k ((pushout.inr p (ι₀ : E ⟶ E ⊗ Δ[1])).app i x) = h x :=
    ConcreteCategory.congr_hom (P.inr_desc _ _ _) x
  let v := Q.desc k (↾b) (ConcreteCategory.hom_ext _ _ (fun x => (kh _).trans (d x)))
  have vk (x) : v ((pushout.inl (attach p) p).app i x) = k x :=
    ConcreteCategory.congr_hom (Q.inl_desc _ _ _) x
  exact ⟨v, fun x => (vk _).trans (ka x), fun x => (vk _).trans (kh x),
    fun x => ConcreteCategory.congr_hom (Q.inr_desc _ _ _) x⟩

private lemma evalEq {A Z Y : Base} {g : A ⟶ Z} {h : Z ⟶ Y} {k : A ⟶ Y}
    (w : g ≫ h = k) (i : Ordered.C) (x : A.obj i) :
    h.app i (g.app i x) = k.app i x := ConcreteCategory.congr_hom (NatTrans.congr_app w i) x

lemma low (p : E ⟶ B) : (ι₀ : E ⟶ E ⊗ Δ[1]) ≫ belt p = p ≫ south p := by
  unfold belt south
  rw [← Category.assoc p, pushout.condition, Category.assoc]

lemma high (p : E ⟶ B) : (ι₁ : E ⟶ E ⊗ Δ[1]) ≫ belt p = p ≫ north p := by
  rw [← (IsPushout.of_hasPushout (attach p) p).w]
  unfold attach belt
  rw [Category.assoc]

private lemma decode (sq : IsPullback p f u q) (i : Ordered.C) (b : B.obj i) :
    ∃ v : (Double q).obj i → (Double p).obj i, ∀ x, (projection p).app i x = b →
      v ((mapOver sq.w).app i x) = x := by
  classical
  have H := (Types.isPullback_iff _ _ _ _).mp (sq.app i)
  let pick (z : F.obj i) (e : u.app i b = q.app i z) := (H.2.2 b z e).choose
  have pk (z : F.obj i) (e : u.app i b = q.app i z) : p.app i (pick z e) = b :=
    (H.2.2 b z e).choose_spec.1
  let a := fun _ : D.obj i => (south p).app i b
  let c (y : D.obj i) := if u.app i b = y then (north p).app i b else (south p).app i b
  let h (y : (F ⊗ Δ[1]).obj i) :=
    if e : u.app i b = q.app i y.1 then (belt p).app i (pick y.1 e, y.2)
    else (south p).app i b
  have lo (x : F.obj i) : a (q.app i x) = h ((ι₀ : F ⟶ F ⊗ Δ[1]).app i x) := by
    simp only [a,h]
    split
    · next e =>
      exact ((evalEq (low p) i (pick x e)).trans (congrArg ((south p).app i) (pk x e))).symm
    · rfl
  have hi (x : F.obj i) : h ((ι₁ : F ⟶ F ⊗ Δ[1]).app i x) = c (q.app i x) := by
    simp only [c,h]
    split
    · next e =>
      rw [ite_eq_left (show u.app i b = q.app i x from e)]
      exact (evalEq (high p) i (pick x e)).trans (congrArg ((north p).app i) (pk x e))
    · next e => rw [ite_eq_right (show ¬ u.app i b = q.app i x from e)]
  obtain ⟨v,va,vh,vc⟩ := descAt q i a h c lo hi
  refine ⟨v, fun x hx => ?_⟩
  rcases casesAt p i x with ⟨z,rfl⟩ | ⟨⟨z,t⟩,rfl⟩ | ⟨z,rfl⟩
  · have ez : z = b := (evalEq (south_proj p) i z).symm.trans hx
    rw [evalEq (south_map sq.w), NatTrans.comp_app, types_comp_apply, va, ez]
  · have ez : p.app i z = b := (evalEq (belt_proj p) i (z,t)).symm.trans hx
    have e : u.app i b = q.app i (f.app i z) :=
      (congrArg (u.app i) ez.symm).trans (evalEq sq.w i z)
    have he : pick (f.app i z) e = z := H.2.1 _ _ ⟨(pk _ e).trans ez.symm,
      (H.2.2 _ _ e).choose_spec.2⟩
    rw [evalEq (belt_map sq.w), NatTrans.comp_app, types_comp_apply, vh]
    change h (f.app i z,t) = _
    simp only [h, dite_eq_left e, he]
  · have ez : z = b := (evalEq (north_proj p) i z).symm.trans hx
    rw [evalEq (north_map sq.w), NatTrans.comp_app, types_comp_apply, vc, ez]
    simp [c]

theorem baseChange : BaseChange := by
  intro E F B D p q u f sq
  apply IsPullback.of_forall_isPullback_app
  intro i
  rw [Types.isPullback_iff]
  refine ⟨NatTrans.congr_app (mapOver_proj sq.w) i, ?_, ?_⟩
  · rintro x y ⟨h,k⟩
    obtain ⟨v,hv⟩ := decode sq i ((projection p).app i y)
    exact (hv x h).symm.trans ((congrArg v k).trans (hv y rfl))
  · intro b x h
    rcases casesAt q i x with ⟨z,rfl⟩ | ⟨⟨z,t⟩,rfl⟩ | ⟨z,rfl⟩
    · have e : u.app i b = z := h.trans (evalEq (south_proj q) i z)
      exact ⟨(south p).app i b, evalEq (south_proj p) i b,
        (evalEq (south_map sq.w) i b).trans (congrArg ((south q).app i) e)⟩
    · have e : u.app i b = q.app i z := h.trans (evalEq (belt_proj q) i (z,t))
      obtain ⟨y,hy,ey⟩ := ((Types.isPullback_iff _ _ _ _).mp (sq.app i)).2.2 b z e
      refine ⟨(belt p).app i (y,t), (evalEq (belt_proj p) i (y,t)).trans hy, ?_⟩
      exact (evalEq (belt_map sq.w) i (y,t)).trans
        (congrArg (fun a => (belt q).app i (a,t)) ey)
    · have e : u.app i b = z := h.trans (evalEq (north_proj q) i z)
      exact ⟨(north p).app i b, evalEq (north_proj p) i b,
        (evalEq (north_map sq.w) i b).trans (congrArg ((north q).app i) e)⟩
end Cylinder

section BaseChange
open scoped ContinuousMap
open P202Specs.Topology (HasHomotopyInverse)
open Cylinder

private lemma conjugate {X Y X' Y' : Base} (e : X' ≅ X) (d : Y' ≅ Y)
    {a : X ⟶ Y} {b : X' ⟶ Y'} (w : b ≫ d.hom = e.hom ≫ a)
    (ha : HasHomotopyInverse (SSet.toTop.map a).hom) :
    HasHomotopyInverse (SSet.toTop.map b).hom := by
  obtain ⟨g,h,k⟩ := ha
  let v : (↥|X|) ≃ₕ (↥|Y|) := ⟨(SSet.toTop.map a).hom,g,h,k⟩
  let i := (TopCat.homeoOfIso (SSet.toTop.mapIso e)).toHomotopyEquiv
  let j := (TopCat.homeoOfIso (SSet.toTop.mapIso d.symm)).toHomotopyEquiv
  have eq : b = (e.hom ≫ a) ≫ d.inv := by rw [← w, Category.assoc, d.hom_inv_id, Category.comp_id]
  rw [eq, Functor.map_comp, Functor.map_comp]
  exact ⟨_, ((i.trans v).trans j).left_inv, ((i.trans v).trans j).right_inv⟩

variable {A B E F C T : Base} {p : E ⟶ A} {q : F ⟶ B} {u : A ⟶ B}
    {f : E ⟶ F} {r : C ⟶ A} {s : T ⟶ B} {g : C ⟶ T}

lemma realizedPullback (P : IsPullback p f u q) (Q : IsPullback r g u s)
    {a : F ⟶ T} {b : E ⟶ C} (ha : Realized q s a) (w : b ≫ r = p)
    (h : b ≫ g = f ≫ a) : Realized p r b := by
  obtain ⟨wa,ha⟩ := ha
  refine ⟨w,fun x => ?_⟩
  have H := (IsPullback.of_hasPullback x p).paste_vert P
  have K := (IsPullback.of_hasPullback x r).paste_vert Q
  refine conjugate H.isoPullback K.isoPullback ?_ (ha (x ≫ u))
  apply pullback.hom_ext
  · simp only [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.lift_fst]
  · simp only [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.lift_snd,
      pullback.lift_snd_assoc, IsPullback.isoPullback_hom_snd_assoc,h]

theorem pullReplacement : PullReplacement := by
  intro A B E F C T p q u f r s g P Q a hs ha
  have H := baseChange P
  have w : Cylinder.projection p ≫ u = (mapOver P.w ≫ a) ≫ s := by rw [Category.assoc,ha.choose,H.w]
  refine ⟨?_,Q.lift _ _ w, ⟨realizedPullback H Q ha (Q.lift_fst _ _ _) (Q.lift_snd _ _ _),
    Q.lift_snd _ _ _⟩, ?_⟩
  · rw [SSet.modelCategoryQuillen.fibration_iff] at hs ⊢
    exact SSet.modelCategoryQuillen.J.rlp.of_isPullback Q.flip hs
  · rintro b ⟨hb,e⟩
    apply Q.hom_ext
    · rw [Q.lift_fst, hb.choose]
    · rw [Q.lift_snd, e]
end BaseChange

namespace Cylinder
open scoped ContinuousMap
open P202Specs.Topology (HasHomotopyInverse)
open private thinRealizationMap_closedCofibration
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PointedSimplicialModel
open private bottomCylinder from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension

variable {E F B D : Base} {p : E ⟶ B} {q : F ⟶ D} {u : B ⟶ D} {f : E ⟶ F}

lemma attachMono (p : E ⟶ B) : Mono (attach p) := by
  classical
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨m⟩⟩
  rw [CategoryTheory.mono_iff_injective]
  let i := Opposite.op ⦋m⦌
  let a : B.obj i ⟶ Option (E.obj i) := ↾fun _ => none
  let b : (E ⊗ Δ[1]).obj i ⟶ Option (E.obj i) :=
    ↾fun z => if z.2 0 = 1 then some z.1 else none
  let P := (IsPushout.of_hasPushout p (ι₀ : E ⟶ E ⊗ Δ[1])).app i
  have h : p.app i ≫ a = (ι₀ : E ⟶ E ⊗ Δ[1]).app i ≫ b := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  have e (x : E.obj i) : P.desc a b h ((attach p).app i x) = some x :=
    ConcreteCategory.congr_hom (P.inr_desc a b h) ((ι₁ : E ⟶ E ⊗ Δ[1]).app i x)
  intro x y w
  exact Option.some.inj ((e x).symm.trans ((congrArg (P.desc a b h) w).trans (e y)))

abbrev GoodMap {X Y : Base} (v : X ⟶ Y) :=
  HasHomotopyInverse (SSet.toTop.map v).hom

lemma goodBaseChange (P : IsPullback p f u q) [Fibration q] (h : anodyneExtensions u) :
    GoodMap f :=
  KTheoryFoundations.Topology.realizationWhitehead _
    (KTheoryFoundations.Homotopy.AnodyneBaseChange.pullback_weakEquivalence h P)

lemma goodAnodyne (h : anodyneExtensions u) : GoodMap u :=
  goodBaseChange (IsPullback.of_id_fst (f := u)) h

lemma goodComp {X Y Z : Base} {a : X ⟶ Y} {b : Y ⟶ Z} (ha : GoodMap a) (hb : GoodMap b) :
    GoodMap (a ≫ b) := by
  unfold GoodMap
  rw [Functor.map_comp]
  exact SphereComparison.inverse_comp ha hb

lemma goodCancel {X Y Z : Base} {a : X ⟶ Y} {b : Y ⟶ Z} (ha : GoodMap a)
    (hab : GoodMap (a ≫ b)) : GoodMap b := by
  unfold GoodMap at hab
  rw [Functor.map_comp] at hab
  exact SphereComparison.inverse_cancel ha hab

lemma goodCancelRight {X Y Z : Base} {a : X ⟶ Y} {b : Y ⟶ Z} (hb : GoodMap b)
    (hab : GoodMap (a ≫ b)) : GoodMap a := by
  unfold GoodMap at hab
  rw [Functor.map_comp] at hab
  exact SphereComparison.inverse_cancel_left hb hab

lemma goodInterval (hf : GoodMap f) : GoodMap (f ▷ Δ[1]) := by
  apply goodCancel (goodAnodyne (bottomCylinder E))
  rw [ι₀_comp]
  exact goodComp hf (goodAnodyne (bottomCylinder F))

private lemma goodPushout {A B D P A' B' D' P' : Base}
    {s : A ⟶ D} {i : A ⟶ B} {s' : A' ⟶ D'} {i' : A' ⟶ B'}
    {l : D ⟶ P} {r : B ⟶ P} {l' : D' ⟶ P'} {r' : B' ⟶ P'}
    (hp : IsPushout s i l r) (hp' : IsPushout s' i' l' r')
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'} {v : P ⟶ P'}
    (hd : s ≫ d = a ≫ s') (hb : i ≫ b = a ≫ i')
    (hl : l ≫ v = d ≫ l') (hr : r ≫ v = b ≫ r') [Mono i] [Mono i']
    (ha : GoodMap a) (hB : GoodMap b) (hD : GoodMap d) : GoodMap v := by
  refine KTheoryFoundations.Topology.realizationPushoutComparison_of_isPushout
    (SSet.toTop.map_isPushout hp) (SSet.toTop.map_isPushout hp')
    (a := SSet.toTop.map a) (b := SSet.toTop.map b) (d := SSet.toTop.map d)
    ?_ ?_ ?_ ?_ (thinRealizationMap_closedCofibration _)
    (thinRealizationMap_closedCofibration _) ha hB hD
  all_goals simp only [← Functor.map_comp,hd,hb,hl,hr]

lemma goodMapOver (w : p ≫ u = f ≫ q) (hf : GoodMap f) (hu : GoodMap u) :
    GoodMap (mapOver w) := by
  let r := pushout.inr q (ι₀ : F ⟶ F ⊗ Δ[1])
  let l := pushout.inl q (ι₀ : F ⟶ F ⊗ Δ[1])
  have we : p ≫ u ≫ l = (ι₀ : E ⟶ E ⊗ Δ[1]) ≫ f ▷ Δ[1] ≫ r := by
    rw [← Category.assoc, w, Category.assoc, ← Category.assoc ι₀, ι₀_comp, Category.assoc,
      (IsPushout.of_hasPushout q (ι₀ : F ⟶ F ⊗ Δ[1])).w]
  let v : Half p ⟶ Half q := pushout.desc _ _ we
  have h₀ : pushout.inl p (ι₀ : E ⟶ E ⊗ Δ[1]) ≫ v = u ≫ l := pushout.inl_desc _ _ _
  have h₁ : pushout.inr p (ι₀ : E ⟶ E ⊗ Δ[1]) ≫ v = f ▷ Δ[1] ≫ r := pushout.inr_desc _ _ _
  have : Mono (ι₀ : E ⟶ E ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst _)
  have : Mono (ι₀ : F ⟶ F ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst _)
  have hv : GoodMap v := goodPushout (IsPushout.of_hasPushout _ _) (IsPushout.of_hasPushout _ _)
    w (ι₀_comp f) h₀ h₁ hf (goodInterval hf) hu
  have e : attach p ≫ v = f ≫ attach q := by
    unfold attach
    rw [Category.assoc, h₁, ← Category.assoc, ι₁_comp, Category.assoc]
  have hm : pushout.inl (attach p) p ≫ mapOver w = v ≫ pushout.inl (attach q) q := by
    apply pushout.hom_ext
    · rw [← Category.assoc _ v, h₀, Category.assoc, ← Category.assoc]
      exact south_map w
    · rw [← Category.assoc _ v, h₁, Category.assoc, ← Category.assoc]
      exact belt_map w
  have := attachMono p
  have := attachMono q
  exact goodPushout (IsPushout.of_hasPushout (attach p) p).flip
    (IsPushout.of_hasPushout (attach q) q).flip w e (north_map w) hm hf hv hu

lemma fibPull (sq : IsPullback p f u q) (hq : Fibration q) : Fibration p := by
  rw [SSet.modelCategoryQuillen.fibration_iff] at hq ⊢
  exact SSet.modelCategoryQuillen.J.rlp.of_isPullback sq.flip hq

lemma goodIso {X Y : Base} (e : X ≅ Y) : GoodMap e.hom :=
  goodAnodyne (anodyneExtensions.of_isIso _)

lemma comparison {T C : Base} {r : C ⟶ B} {s : T ⟶ D}
    {g : C ⟶ T} {a : F ⟶ T} {b : E ⟶ C}
    (P : IsPullback p f u q) (Q : IsPullback r g u s)
    (hu : Fibration u) (ha : anodyneExtensions a)
    (w : a ≫ s = q) (v : b ≫ r = p) (e : b ≫ g = f ≫ a) : GoodMap b := by
  have : Fibration g := fibPull Q.flip hu
  apply goodBaseChange (p := f) (q := g) _ ha
  apply IsPullback.flip
  exact IsPullback.of_right (by rw [w,v]; exact P) e Q

lemma factored {A B E T R : Base} (j : A ⟶ R) (l : R ⟶ B)
    (hj : anodyneExtensions j) (hl : Fibration l) (p : E ⟶ B)
    (a : Double p ⟶ T) (s : T ⟶ B) (hp : Fibration p) (ha : anodyneExtensions a)
    (hs : Fibration s) (wa : a ≫ s = projection p)
    (b : pullback (j ≫ l) (projection p) ⟶ pullback (j ≫ l) s)
    (b₁ : b ≫ pullback.fst _ _ = pullback.fst _ _)
    (b₂ : b ≫ pullback.snd _ _ = pullback.snd _ _ ≫ a) : GoodMap b := by
  let P := IsPullback.of_hasPullback l p
  let Q := IsPullback.of_hasPullback l s
  let P' := IsPullback.of_hasPullback j (pullback.fst l p)
  let Q' := IsPullback.of_hasPullback j (pullback.fst l s)
  let U := baseChange P
  let V := baseChange P'
  let M := V.paste_vert U
  let N := Q'.paste_vert Q
  let w := show projection (pullback.fst l p) ≫ l = (mapOver P.w ≫ a) ≫ s by
    rw [Category.assoc, wa, U.w]
  let c := Q.lift _ _ w
  have hc : GoodMap c := comparison U Q hl ha wa (Q.lift_fst _ _ _) (Q.lift_snd _ _ _)
  have : Fibration (pullback.fst l p) := fibPull P hp
  have : Fibration (pullback.fst l s) := fibPull Q hs
  have H := goodMapOver P'.w (goodBaseChange P' hj) (goodAnodyne hj)
  have K := goodBaseChange Q' hj
  have W : M.isoPullback.hom ≫ b ≫ N.isoPullback.inv ≫ pullback.snd j (pullback.fst l s) =
      mapOver P'.w ≫ c := by
    apply Q.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, ← Q'.w, ← Category.assoc N.isoPullback.inv,
        N.isoPullback_inv_fst, ← Category.assoc b, b₁,
        ← Category.assoc M.isoPullback.hom, M.isoPullback_hom_fst,
        Category.assoc, Q.lift_fst, V.w]
    · rw [Category.assoc, Category.assoc, Category.assoc, N.isoPullback_inv_snd,
        b₂, ← Category.assoc M.isoPullback.hom, M.isoPullback_hom_snd,
        Category.assoc, Category.assoc, Q.lift_snd]
  apply goodCancelRight (goodComp (goodIso N.isoPullback.symm) K)
  apply goodCancel (goodIso M.isoPullback)
  exact (congrArg GoodMap W).mpr (goodComp H hc)

theorem fibreCriterion : FibreCriterion := by
  intro B E T p a s hp ha hs wa
  refine ⟨wa, fun x => ?_⟩
  let J := SSet.modelCategoryQuillen.J.{1}
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp x
  have hi : anodyneExtensions d.i := d.hi
  have hl : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).mpr d.hp
  have allMaps (y : Δ[0] ⟶ B) (hy : d.i ≫ d.p = y)
      (b : pullback y (projection p) ⟶ pullback y s)
      (h₁ : b ≫ pullback.fst _ _ = pullback.fst _ _)
      (h₂ : b ≫ pullback.snd _ _ = pullback.snd _ _ ≫ a) : GoodMap b := by
    subst y
    exact factored d.i d.p hi hl p a s hp ha hs wa b h₁ h₂
  exact allMaps x d.fac _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

theorem fibrantCylinder : FibrantCylinder := by
  intro B E p hp
  let J := SSet.modelCategoryQuillen.J.{1}
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp (projection p)
  have hi : anodyneExtensions d.i := d.hi
  have hl : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).mpr d.hp
  exact ⟨d.Z,d.p,d.i,hl,hi,fibreCriterion p d.i d.p hp hi hl d.fac⟩
end Cylinder
namespace Cylinder
open Extension
open private reverseOver transOver from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension

variable {X Y : Base}

lemma single [KanComplex Y] {f g : X ⟶ Y}
    (h : Specs.JointFoundations.FND08.SimpliciallyHomotopic f g) :
    Nonempty (SSet.Homotopy f g) := by
  have H : OverHomotopy (terminal.from X) (terminal.from Y) f g := by
    induction h with
    | rel a b h =>
      obtain ⟨k⟩ := h
      exact ⟨k.h,k.h₀,k.h₁,terminalIsTerminal.hom_ext _ _⟩
    | refl a =>
      exact ⟨fst _ _ ≫ a,by simp,by simp,terminalIsTerminal.hom_ext _ _⟩
    | symm _ _ _ ih => exact reverseOver (inferInstanceAs (KanComplex Y)) ih
    | trans _ _ _ _ _ h k => exact transOver (inferInstanceAs (KanComplex Y)) h k
  obtain ⟨k,h₀,h₁,_⟩ := H
  refine ⟨⟨k,h₀,h₁,?_⟩⟩
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  exact False.elim z.1.property

lemma equivOfGood [KanComplex X] [KanComplex Y] {f : X ⟶ Y} (h : GoodMap f) :
    Extension.Equivalence f := by
  obtain ⟨g,⟨a⟩,⟨b⟩⟩ := h
  have e := JointFoundations.FND08.topWeakOfInverse (SSet.toTop.map f) (TopCat.ofHom g) a b
  obtain ⟨d,l,r⟩ := JointFoundations.FND08.kanWhitehead f inferInstance inferInstance e
  exact ⟨d,single l,single r⟩

lemma kanAt {E B : Base} {p : E ⟶ B} (hp : Fibration p) (x : Δ[0] ⟶ B) :
    KanComplex (pullback x p) := by
  rw [KanComplex, isFibrant_iff_of_isTerminal (pullback.fst x p) stdSimplex.isTerminalObj₀]
  exact fibPull (IsPullback.of_hasPullback x p) hp


section
variable {A B D C T : Base} {p : D ⟶ B} {r : C ⟶ B} {s : T ⟶ B}
    {a : D ⟶ C} {b : D ⟶ T} {v : C ⟶ T}

def fibreMap (w : a ≫ r = p) (x : Δ[0] ⟶ B) : pullback x p ⟶ pullback x r :=
  pullback.lift (pullback.fst x p) (pullback.snd x p ≫ a)
    (by rw [Category.assoc,w,pullback.condition])

lemma cancelRealized (ha : Realized p r a) (hb : Realized p s b)
    (hv : v ≫ s = r) (h : a ≫ v = b) : Realized r s v := by
  obtain ⟨wa,ha⟩ := ha
  obtain ⟨wb,hb⟩ := hb
  refine ⟨hv,fun x => ?_⟩
  change GoodMap (fibreMap hv x)
  apply goodCancel (a := fibreMap wa x) (ha x)
  have eq : fibreMap wa x ≫ fibreMap hv x = fibreMap wb x := by
    apply pullback.hom_ext <;> simp [fibreMap,h]
  rw [eq]
  exact hb x

lemma fibrewiseOfRealized (hr : Fibration r) (hs : Fibration s) (hv : Realized r s v) :
    Fibrewise (𝟙 B) r s v := by
  obtain ⟨w,h⟩ := hv
  refine ⟨by rw [w,Category.comp_id],fun x => ?_⟩
  have : KanComplex (pullback x r) := kanAt hr x
  have : KanComplex (pullback x s) := kanAt hs x
  have aux (y : Δ[0] ⟶ B) (e : y = x) (k : pullback x r ⟶ pullback y s)
      (w₁ : k ≫ pullback.fst _ _ = pullback.fst _ _)
      (w₂ : k ≫ pullback.snd _ _ = pullback.snd _ _ ≫ v) : Extension.Equivalence k := by
    subst y
    have ek : k = fibreMap w x := by apply pullback.hom_ext <;> simp [fibreMap,w₁,w₂]
    rw [ek]
    exact equivOfGood (h x)
  exact aux _ (Category.comp_id _) _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

lemma compareAnodyne (ha : Realized p r a) (hb : Realized p s b) (hi : anodyneExtensions a)
    (hr : Fibration r) (hs : Fibration s) :
    ∃ (v : C ⟶ T) (w : T ⟶ C), a ≫ v = b ∧ v ≫ s = r ∧ w ≫ r = s ∧
      OverHomotopy r r (v ≫ w) (𝟙 C) ∧ OverHomotopy s s (w ≫ v) (𝟙 T) := by
  have sq : CommSq b a s r := ⟨hb.choose.trans ha.choose.symm⟩
  have := hi s ((HomotopicalAlgebra.fibration_iff s).mp hs)
  have H := fibrewiseOfRealized hr hs (cancelRealized ha hb sq.fac_right sq.fac_left)
  obtain ⟨w,hw,h,k⟩ := FamilyExtension.inverse _ _ _ _ _ _ hr hs H
  exact ⟨sq.lift,w,sq.fac_left,sq.fac_right,hw,h,k⟩

lemma sandwich {l : A ⟶ B} {d e : C ⟶ T} {g : A ⟶ C} {k : T ⟶ D}
    (h : OverHomotopy r s d e) (hg : g ≫ r = l) (hk : k ≫ p = s) :
    OverHomotopy l p (g ≫ d ≫ k) (g ≫ e ≫ k) := by
  obtain ⟨H,h₀,h₁,w⟩ := h
  refine ⟨g ▷ Δ[1] ≫ H ≫ k,?_,?_,?_⟩
  · rw [ι₀_comp_assoc, ← Category.assoc ι₀, h₀]
  · rw [ι₁_comp_assoc, ← Category.assoc ι₁, h₁]
  · rw [Category.assoc,Category.assoc,hk,w,whiskerRight_fst_assoc,hg]

lemma retractComposite {l : A ⟶ B} {d : C ⟶ T} {e : T ⟶ C} {g : A ⟶ C} {k : C ⟶ A}
    (hl : Fibration l) (hg : g ≫ r = l) (hk : k ≫ l = r)
    (h : OverHomotopy r r (d ≫ e) (𝟙 C))
    (t : OverHomotopy l l (g ≫ k) (𝟙 A)) :
    OverHomotopy l l ((g ≫ d) ≫ e ≫ k) (𝟙 A) := by
  have w := sandwich h hg hk
  rw [Category.id_comp,Category.assoc] at w
  rw [Category.assoc]
  exact transOver hl w t
end

theorem choices : Choices := by
  intro E B C T p r s a b hp hr hs ha hb
  obtain ⟨Z,z,j,hz,hj,H⟩ := fibrantCylinder p hp
  obtain ⟨d,e,jd,dr,ez,de,ed⟩ := compareAnodyne H ha hj hz hr
  obtain ⟨f,g,jf,fs,gz,fg,gf⟩ := compareAnodyne H hb hj hz hs
  refine ⟨e ≫ f,g ≫ d,by rw [Category.assoc,fs,ez],by rw [Category.assoc,dr,gz],
    retractComposite hr ez dr fg ed, retractComposite hs gz fs de gf,?_⟩
  have w := sandwich de H.choose fs
  rwa [← Category.assoc j, ← Category.assoc j, jd, Category.id_comp, jf] at w

section
variable {A B D C T : Base} {p : D ⟶ B} {r : C ⟶ B} {s : T ⟶ B}
    {a b : D ⟶ C} {v : C ⟶ T}

lemma goodHomotopy {f g : D ⟶ C} (h : Nonempty (SSet.Homotopy f g)) (hf : GoodMap f) :
    GoodMap g := by
  have H : Specs.JointFoundations.FND08.SimpliciallyHomotopic f g := .rel _ _ h
  have K : (SSet.toTop.map f).hom.Homotopic (SSet.toTop.map g).hom :=
    JointFoundations.FND08.realizationHomotopy H
  obtain ⟨d,l,t⟩ := hf
  exact ⟨d,((ContinuousMap.Homotopic.refl d).comp K.symm).trans l,
    (K.symm.comp (ContinuousMap.Homotopic.refl d)).trans t⟩

lemma goodEquiv {f : D ⟶ C} (h : Extension.Equivalence f) : GoodMap f := by
  obtain ⟨g,H,K⟩ := h
  have e₁ : Specs.JointFoundations.FND08.SimpliciallyHomotopic (f ≫ g) (𝟙 D) := .rel _ _ H
  have e₂ : Specs.JointFoundations.FND08.SimpliciallyHomotopic (g ≫ f) (𝟙 C) := .rel _ _ K
  have eq {X Y : Base} {u : X ⟶ Y} {t : Y ⟶ X}
      (e : Specs.JointFoundations.FND08.SimpliciallyHomotopic (u ≫ t) (𝟙 X)) :
      Nonempty (TopCat.Homotopy (SSet.toTop.map u ≫ SSet.toTop.map t) (𝟙 _)) := by
    rw [← Functor.map_comp, ← SSet.toTop.map_id X]
    exact JointFoundations.FND08.realizationHomotopy e
  exact ⟨(SSet.toTop.map g).hom,eq e₁,eq e₂⟩

lemma realizedHomotopy (ha : Realized p r a) (h : OverHomotopy p r a b) :
    Realized p r b := by
  obtain ⟨w,ha⟩ := ha
  obtain ⟨H,h₀,h₁,e⟩ := h
  have wb : b ≫ r = p := by rw [← h₁,Category.assoc,e,← Category.assoc,ι₁_fst,Category.id_comp]
  refine ⟨wb,fun x => ?_⟩
  change GoodMap (fibreMap wb x)
  apply goodHomotopy (f := fibreMap w x) _ (ha x)
  let L := pullback.lift (f := x) (g := r) (fst _ _ ≫ pullback.fst x p)
    (pullback.snd x p ▷ Δ[1] ≫ H)
    (by rw [Category.assoc, Category.assoc, e, whiskerRight_fst_assoc,pullback.condition])
  refine ⟨⟨L,?_,?_,?_⟩⟩
  · change ι₀ ≫ L = fibreMap w x
    apply pullback.hom_ext <;> simp [L,fibreMap,h₀,ι₀_comp_assoc]
  · change ι₁ ≫ L = fibreMap wb x
    apply pullback.hom_ext <;> simp [L,fibreMap,h₁,ι₁_comp_assoc]
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    exact False.elim z.1.property

lemma realizedOfComposite (h : Realized p s (a ≫ v)) (wa : a ≫ r = p)
    (hv : Fibrewise (𝟙 B) r s v) : Realized p r a := by
  obtain ⟨w,h⟩ := h
  have wv : v ≫ s = r := hv.choose.trans (Category.comp_id _)
  refine ⟨wa,fun x => ?_⟩
  have aux (y : Δ[0] ⟶ B) (e : y = x) (k : pullback x r ⟶ pullback y s)
      (w₁ : k ≫ pullback.fst _ _ = pullback.fst _ _)
      (w₂ : k ≫ pullback.snd _ _ = pullback.snd _ _ ≫ v) (hk : Extension.Equivalence k) :
      GoodMap (fibreMap wv x) := by
    subst y
    have ek : k = fibreMap wv x := by apply pullback.hom_ext <;> simp [fibreMap,w₁,w₂]
    rw [← ek]
    exact goodEquiv hk
  have hvx := aux _ (Category.comp_id x) _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (hv.choose_spec x)
  change GoodMap (fibreMap wa x)
  apply goodCancelRight hvx
  have eq : fibreMap wa x ≫ fibreMap wv x = fibreMap w x := by
    apply pullback.hom_ext <;> simp [fibreMap]
  rw [eq]
  exact h x
end

theorem relativeReplacement : RelativeReplacement := by
  intro A B E F C T p q u hu f r s P a b hq hr hs ha hb
  let Q := IsPullback.of_hasPullback u s
  let t := pullback.fst u s
  let l := pullback.snd u s
  let m := mapOver P.w
  have M : IsPullback (projection p) m u (projection q) := baseChange P
  have : Mono m := M.mono_snd_of_mono
  obtain ⟨ht,⟨y,⟨hy,ey⟩,_⟩⟩ := pullReplacement P Q b hs hb
  obtain ⟨d,e,dt,er,de,ed,K⟩ := choices p r t a y (fibPull P hq) hr ht ha hy
  have dl : (d ≫ l) ≫ s = r ≫ u := by
    rw [Category.assoc, ← Q.w, ← Category.assoc, dt]
  have he : Fibrewise u r s (d ≫ l) := by
    apply FamilyExtension.fibrewiseOfInverse dl e er
    · have eq : pullback.lift r (d ≫ l) dl.symm = d := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst,dt]
        · rw [pullback.lift_snd]
      rw [eq]
      exact de
    · obtain ⟨H,h₀,h₁,hw⟩ := ed
      refine ⟨H ≫ l,?_,?_,?_⟩
      · rw [← Category.assoc,h₀,Category.assoc]
      · rw [← Category.assoc,h₁,Category.id_comp]
      · rw [Category.assoc,← Q.w,← Category.assoc,hw,Category.assoc]
  obtain ⟨Z,z,i,v,R,iv,hz,hv,sm,ord⟩ := FamilyExtension.extend A B C T u r s (d ≫ l) hr hs he
  obtain ⟨H,h₀,h₁,hw⟩ := K
  have e₁ : m ≫ b = ι₁ ≫ H ≫ l := by
    rw [← Category.assoc,h₁]
    exact ey.symm
  have ew : (H ≫ l) ≫ s = m ▷ Δ[1] ≫ fst _ _ ≫ projection q := by
    rw [Category.assoc,← Q.w,← Category.assoc,hw,Category.assoc,whiskerRight_fst_assoc,M.w]
  obtain ⟨L,l₁,ml,ls⟩ := FamilyExtension.liftFromFinish (i := m) hs b (H ≫ l)
    (fst _ _ ≫ projection q) e₁
    (by rw [hb.choose,← Category.assoc,ι₁_fst,Category.id_comp]) ew
  let b' := ι₀ ≫ L
  have wb : b' ≫ s = projection q := by
    unfold b'
    rw [Category.assoc,ls,← Category.assoc,ι₀_fst,Category.id_comp]
  have rel : OverHomotopy (projection q) s b b' := reverseOver hs ⟨L,rfl,l₁,ls⟩
  have eq : (a ≫ i) ≫ v = m ≫ b' := by
    unfold b'
    rw [Category.assoc,iv,← Category.assoc m,← ι₀_comp,Category.assoc,ml,← Category.assoc ι₀,
      h₀, Category.assoc]
  obtain ⟨c,W,mc,cz,w₀,w₁,ws,_⟩ := FamilyExtension.ExtensionObject.flexibleLift hz hs hv
    m (a ≫ i) b' (projection q) eq (by rw [Category.assoc,← R.w,← Category.assoc,
      ha.choose,M.w]) (by rw [Category.comp_id,wb])
  have tr : OverHomotopy (projection q) s b (c ≫ v) :=
    transOver hs rel ⟨W,w₀,w₁,by rw [ws,wb]⟩
  exact ⟨Z,z,i,v,c,R,hz,realizedOfComposite (realizedHomotopy hb tr) cz hv,mc,hv,tr,sm,ord⟩

end Cylinder

namespace Reduction
open Extension Cylinder
open KTheoryFoundations.MinimalKanFactorizationSpec (fiberwiseMinimal)
open private prism_end_unique minimal_pullback minimalTransport simplexContraction
  simplexContraction_zero simplexContraction_one initialVertex
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.MinimalKanRealizationLifting

lemma sphereSmall (r : Rank) (n : ℕ) : Small.{0} ((Sphere r) _⦋n⦌) := by
  let X := TopCat.of (SphereSpec.BallBoundary r)
  let j := fun x : (Sphere r) _⦋n⦌ => fun t => (X.toSSetObjEquiv _ x t).down
  apply small_of_injective (f := j)
  intro x y e
  apply (X.toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro t
  exact ULift.ext (congrFun e t)

lemma minimalSmall {V : Base} (p : V ⟶ Δ[0]) [Fibration p]
    (hm : fiberwiseMinimal p) (r : Rank) (hs : SameType V (Sphere r)) (n : ℕ) :
    Small.{0} ((Δ[n] : Base) ⟶ V) := by
  obtain ⟨f,g,⟨H⟩,_⟩ := hs
  have inj (m : ℕ) : Function.Injective (fun x : (Δ[m] : Base) ⟶ V => x ≫ f) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x y h
      change x ≫ f = y ≫ f at h
      have bd : (∂Δ[m]).ι ≫ x = (∂Δ[m]).ι ≫ y := by
        cases m with
        | zero => exact boundary.hom_ext₀
        | succ k =>
          apply boundary.hom_ext
          intro i
          simp only [boundary.ι_ι_assoc]
          apply ih k (Nat.lt_succ_self _)
          change (_ ≫ x) ≫ f = (_ ≫ y) ≫ f
          rw [Category.assoc,h,Category.assoc]
      have eq := prism_end_unique p hm m (stdSimplex.isTerminalObj₀.from _)
        (x ▷ Δ[1] ≫ H.h) (y ▷ Δ[1] ≫ H.h) stdSimplex.ext₀ stdSimplex.ext₀
        (by rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,bd])
        (by rw [ι₀_comp_assoc,ι₀_comp_assoc,H.h₀,← Category.assoc,h,Category.assoc])
      simpa only [ι₁_comp_assoc,H.h₁,Category.comp_id] using eq
  have := sphereSmall r n
  exact small_of_injective (SSet.yonedaEquiv.injective.comp (inj n))

lemma smallOver {M B : Base} (q : M ⟶ B) [Fibration q] (hm : fiberwiseMinimal q)
    (r : Rank) (hs : ∀ v : Δ[0] ⟶ B, SameType (pullback v q) (Sphere r))
    (n : ℕ) (a : Δ[n] ⟶ B) : Small.{0} {x : Δ[n] ⟶ M // x ≫ q = a} := by
  let v := initialVertex n ≫ a
  let c := stdSimplex.isTerminalObj₀.from (Δ[n] : Base) ≫ v
  have h₀ : ι₀ ≫ simplexContraction n ≫ a = c := by
    rw [← Category.assoc, simplexContraction_zero, Category.assoc]
  have h₁ : ι₁ ≫ simplexContraction n ≫ a = a := by
    rw [← Category.assoc, simplexContraction_one, Category.id_comp]
  obtain ⟨e,he⟩ := minimalTransport q hm (simplexContraction n ≫ a)
  let d : pullback a q ≅ pullback c q :=
    pullback.congrHom h₁.symm (rfl : q = q) ≪≫ e.symm ≪≫ pullback.congrHom h₀ (rfl : q = q)
  have hd : d.hom ≫ pullback.fst c q = pullback.fst a q := by
    have ee := (Iso.inv_comp_eq e).mpr he.symm
    simp [d,ee]
  have : Fibration (pullback.fst v q) := fibPull (IsPullback.of_hasPullback v q) inferInstance
  have := minimalSmall _ (minimal_pullback v q hm) r (hs v) n
  let k (x : {x : Δ[n] ⟶ M // x ≫ q = a}) : Δ[n] ⟶ pullback a q :=
    pullback.lift (𝟙 _) x.val (by rw [Category.id_comp,x.property])
  let j (x : {x : Δ[n] ⟶ M // x ≫ q = a}) : Δ[n] ⟶ pullback v q :=
    pullback.lift (stdSimplex.isTerminalObj₀.from _) (k x ≫ d.hom ≫ pullback.snd c q)
      (by rw [Category.assoc,Category.assoc,← pullback.condition,← Category.assoc d.hom,
        hd,← Category.assoc]; simp [k,c,v])
  apply small_of_injective (f := j)
  intro x y w
  have t : k x = k y := by
    apply (cancel_mono d.hom).mp
    apply pullback.hom_ext
    · simp [hd,k]
    · simpa only [j, pullback.lift_snd,Category.assoc] using
        congrArg (· ≫ pullback.snd v q) w
  apply Subtype.ext
  simpa [k] using congrArg (· ≫ pullback.snd a q) t

lemma smallLifts {M B : Base} (q : M ⟶ B) [Fibration q] (hm : fiberwiseMinimal q)
    (r : Rank) (hs : ∀ v : Δ[0] ⟶ B, SameType (pullback v q) (Sphere r)) :
    SmallLifts q := by
  rintro ⟨⟨n⟩⟩ a
  let u : Δ[n] ⟶ B := SSet.yonedaEquiv.symm a
  have := smallOver q hm r hs n u
  let j (x : {x : M _⦋n⦌ // q.app _ x = a}) : {z : Δ[n] ⟶ M // z ≫ q = u} :=
    ⟨SSet.yonedaEquiv.symm x.val, by
      apply SSet.yonedaEquiv.injective
      simp [u, SSet.yonedaEquiv_comp,x.property]⟩
  apply small_of_injective (f := j)
  intro x y h
  exact Subtype.ext (SSet.yonedaEquiv.symm.injective (congrArg Subtype.val h))

lemma classify {M B E : Base} (q : M ⟶ B) [Fibration q] {r : Rank}
    {π : E ⟶ Ordered.BG r} (hπ : Universal π) (sm : SmallLifts q)
    (hs : ∀ v : Δ[0] ⟶ B, SameType (pullback v q) (Sphere r)) :
    ∃ (t : B ⟶ Ordered.BG r) (j : M ⟶ E), IsPullback q j t π := by
  let Z : Base := (⊥ : B.Subcomplex).toSSet
  let empty (Y : Base) : Z ⟶ Y := Subcomplex.isInitialBot.to _
  have pb {X Y : Base} (g : X ⟶ Y) : IsPullback (𝟙 Z) (empty X) (empty Y) g := by
    apply IsPullback.of_forall_isPullback_app
    intro i
    rw [Types.isPullback_iff]
    exact ⟨ConcreteCategory.hom_ext _ _ (fun x => False.elim x.property),
      fun x => False.elim x.property,fun x => False.elim x.property⟩
  have : Mono (empty B) := ⟨fun {X} f g _ => by
    apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro x
    exact False.elim (f.app i x).property⟩
  obtain ⟨t,j,h,_,_⟩ := FamilyExtension.Coding.classifyRelative hπ (pb q) (pb π)
    inferInstance sm hs
  exact ⟨t,j,h⟩

lemma unOver {X Y B : Base} {p : X ⟶ B} {q : Y ⟶ B} {a b : X ⟶ Y}
    (h : OverHomotopy p q a b) : Nonempty (SSet.Homotopy a b) := by
  obtain ⟨H,h₀,h₁,_⟩ := h
  refine ⟨⟨H,h₀,h₁,?_⟩⟩
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  exact False.elim z.1.property

lemma goodRlp {X Y : Base} (v : X ⟶ Y) (hv : (MorphismProperty.monomorphisms Base).rlp v) :
    GoodMap v := by
  rw [SSet.rlp_monomorphisms] at hv
  obtain ⟨d,_,h,k⟩ := FamilyExtension.inverseOfFactorization v (𝟙 _) v (𝟙 _) (𝟙 _) v
    (Category.id_comp _) (Category.id_comp _) (by simp)
    ⟨fst _ _ ≫ v,by simp,by simp,by simp⟩ hv
  exact goodEquiv ⟨d,unOver h,unOver k⟩

lemma minimize {D B C : Base} {p : D ⟶ B} {q : C ⟶ B} {a : D ⟶ C}
    [Fibration q] (h : Realized p q a) :
    ∃ (M : Base) (s : M ⟶ B) (b : D ⟶ M), Fibration s ∧ fiberwiseMinimal s ∧ Realized p s b := by
  obtain ⟨M,v,s,w,hs,hm,hv⟩ :=
    KTheoryFoundations.MinimalKanFactorization.minimalKanFactorization q
  obtain ⟨wa,h⟩ := h
  have wb : (a ≫ v) ≫ s = p := by rw [Category.assoc,w,wa]
  refine ⟨M,s,a ≫ v,hs,hm,wb,fun x => ?_⟩
  have P : IsPullback (fibreMap w x) (pullback.snd x q) (pullback.snd x s) v := by
    apply IsPullback.of_right _ (by simp [fibreMap]) (IsPullback.of_hasPullback x s)
    rw [w]
    simp only [fibreMap,pullback.lift_fst]
    exact IsPullback.of_hasPullback x q
  have H := goodRlp (fibreMap w x)
    ((MorphismProperty.monomorphisms Base).rlp.of_isPullback P.flip hv)
  have e : fibreMap wa x ≫ fibreMap w x = fibreMap wb x := by
    apply pullback.hom_ext <;> simp [fibreMap]
  change GoodMap (fibreMap wb x)
  rw [← e]
  exact goodComp (h x) H
open scoped ContinuousMap

def goodEquivalence {X Y : Base} {f : X ⟶ Y} (h : GoodMap f) : (↥|X|) ≃ₕ (↥|Y|) :=
  ⟨(SSet.toTop.map f).hom,h.choose,h.choose_spec.1,h.choose_spec.2⟩

lemma transferSphere {B E M : Base} {r : Rank} {p : E ⟶ B} {q : M ⟶ B}
    {a : E ⟶ M} (h : Realized p q a) (hp : HasSphereFibres r p) : HasSphereFibres r q := by
  intro x
  exact ⟨(goodEquivalence (h.choose_spec x)).symm.trans (hp x).some⟩

lemma sameSphere {X : Base} [KanComplex X] {r : Rank}
    (e : (↥|X|) ≃ₕ SphereSpec.BallBoundary r) : SameType X (Sphere r) := by
  let S := TopCat.of (SphereSpec.BallBoundary r)
  let f : X ⟶ TopCat.toSSet.obj S := sSetTopAdj.homEquiv X S (TopCat.ofHom e.toFun)
  have w : SSet.toTop.map f ≫ sSetTopAdj.counit.app S = TopCat.ofHom e.toFun := by
    have ew := (sSetTopAdj.homEquiv X S).symm_apply_apply (TopCat.ofHom e.toFun)
    rw [Adjunction.homEquiv_counit] at ew
    exact ew
  have hf : GoodMap f := by
    apply SphereComparison.inverse_cancel_left (SphereComparison.evaluation r)
    change P202Specs.Topology.HasHomotopyInverse
      (SSet.toTop.map f ≫ sSetTopAdj.counit.app S).hom
    rw [w]
    exact ⟨e.invFun,e.left_inv,e.right_inv⟩
  have : KanComplex (Sphere r) := JointFoundations.FND08.singularKan S
  exact ⟨f,equivOfGood hf⟩

theorem classifyRealized : ClassifyRealized := by
  intro E B F r π hπ p hp hs
  have he : Realized p p (𝟙 E) := by
    refine ⟨Category.id_comp _, fun x => ?_⟩
    have w : fibreMap (p := p) (a := 𝟙 E) (Category.id_comp p) x = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [fibreMap]
    change GoodMap (fibreMap (p := p) (a := 𝟙 E) (Category.id_comp p) x)
    rw [w]
    exact goodIso (Iso.refl _)
  obtain ⟨M,q,a,hq,hm,h⟩ := minimize he
  have ht := transferSphere h hs
  have hv (x : Δ[0] ⟶ B) : SameType (pullback x q) (Sphere r) := by
    have := kanAt hq x
    exact sameSphere (ht x).some
  have sm := smallLifts q hm r hv
  obtain ⟨t,j,P⟩ := classify q hπ sm hv
  exact ⟨M,q,a,t,j,hq,sm,h,P⟩

theorem replaceAt (susp : VertexSuspension) (n : ℕ) {E F : Base}
    {π : E ⟶ sphereStage n} {ρ : F ⟶ sphereStage (n+1)}
    (hπ : Universal π) (hρ : Universal ρ) :
    ∃ (t : sphereStage n ⟶ sphereStage (n+1)) (a : Double π ⟶ pullback t ρ),
      Realized (Cylinder.projection π) (pullback.fst _ _) a := by
  let r : Rank := ⟨n+1+3,by omega⟩
  have H : HasSphereFibres r (Cylinder.projection π) := by
    intro x
    let P := IsPullback.of_hasPullback x π
    have e := (baseChange P).isoPullback
    exact ⟨(goodEquivalence (goodIso e.symm)).trans
      (susp n (pullback.fst x π) (FamilyExtension.Coding.sphereFibre hπ x)).some⟩
  obtain ⟨C,q,a,hq,_,ha⟩ := fibrantCylinder π hπ.1
  obtain ⟨M,s,b,t,j,_,_,hb,P⟩ := classifyRealized ρ hρ q hq (transferSphere ha H)
  obtain ⟨wa,ha⟩ := ha
  obtain ⟨wb,hb⟩ := hb
  have w : (a ≫ b) ≫ s = Cylinder.projection π := by rw [Category.assoc,wb,wa]
  let Q : IsPullback (Cylinder.projection π) (𝟙 _) (𝟙 _) (Cylinder.projection π) :=
    IsPullback.of_id_snd
  have R : IsPullback (pullback.fst t ρ) P.isoPullback.inv (𝟙 _) s :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id,P.isoPullback_inv_fst]⟩
  refine ⟨t,(a ≫ b) ≫ P.isoPullback.hom,realizedPullback Q R (a := a ≫ b) ?_ ?_ ?_⟩
  swap
  · rw [Category.assoc,P.isoPullback_hom_fst,w]
  swap
  · rw [Category.assoc, Iso.hom_inv_id,Category.comp_id,Category.id_comp]
  refine ⟨w,fun x => ?_⟩
  change GoodMap (fibreMap w x)
  have e : fibreMap w x = fibreMap wa x ≫ fibreMap wb x := by
    apply pullback.hom_ext <;> simp [fibreMap]
  rw [e]
  exact goodComp (ha x) (hb x)
end Reduction

namespace Suspension
open scoped ContinuousMap unitInterval
open Cylinder
open Specs.JointFoundations.FND08 (prismMap)
open JointFoundations.FND08 (prismHomeomorphism prism_end₀ prism_end₁)

variable {X Y Z W : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W]

def Covers (M : Model X Y) (N : Model Z W) (f : C(X,Z)) (g : C(Y,W)) : Prop :=
  g M.lo = N.lo ∧ g M.hi = N.hi ∧ ∀ x t, g (M.band (x,t)) = N.band (f x,t)

lemma lift (M : Model X Y) (N : Model Z W) (f : C(X,Z)) :
    ∃ g, Covers M N f g := by
  obtain ⟨g,⟨h,k,l⟩,_⟩ := M.descend N.lo N.hi
    (N.band.comp (f.prodMap (ContinuousMap.id _))) (fun x => N.start _) (fun x => N.finish _)
  exact ⟨g,h,k,fun x t => l (x,t)⟩

lemma hom (M : Model X Y) (f : C(X,X)) (g : C(Y,Y)) (h : Covers M M f g)
    (e : f.Homotopic (ContinuousMap.id X)) : g.Homotopic (ContinuousMap.id Y) := by
  obtain ⟨H⟩ := e
  let F : C((X × unitInterval) × unitInterval,Y) :=
    ⟨fun z => M.band (H (z.2,z.1.1),z.1.2),by fun_prop⟩
  obtain ⟨G,⟨a,b,k⟩,_⟩ := M.descend (ContinuousMap.const unitInterval M.lo)
    (ContinuousMap.const unitInterval M.hi) F.curry
    (fun x => ContinuousMap.ext fun t => M.start _) (fun x => ContinuousMap.ext fun t => M.finish _)
  let K : C(unitInterval × Y,Y) := G.uncurry.comp ⟨Prod.swap,continuous_swap⟩
  have w (x t s) : K (s,M.band (x,t)) = M.band (H (s,x),t) :=
    DFunLike.congr_fun (k (x,t)) s
  have a' (s) : K (s,M.lo) = M.lo := DFunLike.congr_fun a s
  have b' (s) : K (s,M.hi) = M.hi := DFunLike.congr_fun b s
  let atTime (s : unitInterval) : C(Y,Y) := ⟨fun y => K (s,y), by fun_prop⟩
  have low : atTime 0 = g := by
    apply (M.descend (g M.lo) (g M.hi) (g.comp M.band) (fun x => by simp [M.start]) (fun x => by simp [M.finish])).unique
    · refine ⟨(a' 0).trans h.1.symm,(b' 0).trans h.2.1.symm,?_⟩
      rintro ⟨x,t⟩
      change K (0,M.band (x,t)) = g (M.band (x,t))
      rw [w,H.apply_zero,h.2.2]
    · exact ⟨rfl,rfl,fun _ => rfl⟩
  have high : atTime 1 = ContinuousMap.id Y := by
    apply (M.descend _ _ M.band M.start M.finish).unique
    · refine ⟨a' 1,b' 1,?_⟩
      rintro ⟨x,t⟩
      change K (1,M.band (x,t)) = _
      rw [w,H.apply_one]; rfl
    · exact ⟨rfl,rfl,fun _ => rfl⟩
  exact ⟨⟨K,fun y => DFunLike.congr_fun low y,fun y => DFunLike.congr_fun high y⟩⟩

lemma equiv (M : Model X Y) (N : Model Z W) (e : X ≃ₕ Z) : Nonempty (Y ≃ₕ W) := by
  obtain ⟨f,a,b,h⟩ := lift M N e.toFun
  obtain ⟨g,c,d,k⟩ := lift N M e.invFun
  refine ⟨⟨f,g,hom M _ _ ?_ e.left_inv,hom N _ _ ?_ e.right_inv⟩⟩
  · exact ⟨by simp [a,c],by simp [b,d],fun x t => by simp [h,k]⟩
  · exact ⟨by simp [a,c],by simp [b,d],fun x t => by simp [h,k]⟩

variable {E : Base}

def prism (E : Base) : (↥|E ⊗ Δ[1]|) ≃ₜ (↥|E| × unitInterval) := by
  have := prismHomeomorphism.1 E
  exact (TopCat.homeoOfIso (asIso (prismMap E))).trans
    ((Homeomorph.refl _).prodCongr Homeomorph.ulift)

lemma prism_lo (x : |E|) : prism E (SSet.toTop.map ι₀ x) = (x,0) :=
  congrArg (fun y : (↥|E| × ULift.{1} unitInterval) => (y.1,y.2.down))
    (ConcreteCategory.congr_hom (prism_end₀ E) x)

lemma prism_hi (x : |E|) : prism E (SSet.toTop.map ι₁ x) = (x,1) :=
  congrArg (fun y : (↥|E| × ULift.{1} unitInterval) => (y.1,y.2.down))
    (ConcreteCategory.congr_hom (prism_end₁ E) x)

lemma topDesc (p : E ⟶ Δ[0]) {T : TopCat.{1}}
    (a b : |(Δ[0] : Base)| ⟶ T) (h : |E ⊗ Δ[1]| ⟶ T)
    (e : SSet.toTop.map p ≫ a = SSet.toTop.map ι₀ ≫ h)
    (d : SSet.toTop.map ι₁ ≫ h = SSet.toTop.map p ≫ b) :
    ∃! v : |Double p| ⟶ T, SSet.toTop.map (south p) ≫ v = a ∧
      SSet.toTop.map (north p) ≫ v = b ∧ SSet.toTop.map (belt p) ≫ v = h := by
  let P := SSet.toTop.map_isPushout (IsPushout.of_hasPushout p (ι₀ : E ⟶ E ⊗ Δ[1]))
  let Q := SSet.toTop.map_isPushout (IsPushout.of_hasPushout (attach p) p)
  have w : SSet.toTop.map (attach p) ≫ P.desc a h e = SSet.toTop.map p ≫ b := by
    unfold attach
    rw [Functor.map_comp,Category.assoc,P.inr_desc,d]
  refine ⟨Q.desc _ _ w, ⟨?_,Q.inr_desc _ _ _,?_⟩,?_⟩
  · unfold south
    rw [Functor.map_comp,Category.assoc,Q.inl_desc,P.inl_desc]
  · unfold belt
    rw [Functor.map_comp,Category.assoc,Q.inl_desc,P.inr_desc]
  · rintro v ⟨va,vb,vh⟩
    apply Q.hom_ext
    · rw [Q.inl_desc]
      apply P.hom_ext
      · rw [P.inl_desc,← Category.assoc,← Functor.map_comp]
        exact va
      · rw [P.inr_desc,← Category.assoc,← Functor.map_comp]
        exact vh
    · rw [Q.inr_desc]
      exact vb

def model (p : E ⟶ Δ[0]) : Model (↥|E|) (↥|Double p|) where
  lo := SSet.toTop.map (south p) default
  hi := SSet.toTop.map (north p) default
  band := (SSet.toTop.map (belt p)).hom.comp ⟨(prism E).symm,(prism E).symm.continuous⟩
  start x := by
    change SSet.toTop.map (belt p) ((prism E).symm (x,0)) = _
    rw [← prism_lo, Homeomorph.symm_apply_apply, ← TopCat.comp_app, ← Functor.map_comp,
      low, Functor.map_comp, TopCat.comp_app, Subsingleton.elim (SSet.toTop.map p x) default]
  finish x := by
    change SSet.toTop.map (belt p) ((prism E).symm (x,1)) = _
    rw [← prism_hi, Homeomorph.symm_apply_apply, ← TopCat.comp_app, ← Functor.map_comp,
      high, Functor.map_comp, TopCat.comp_app, Subsingleton.elim (SSet.toTop.map p x) default]
  descend := by
    intro T _ a b f e d
    let k := TopCat.ofHom (f.comp ⟨prism E,(prism E).continuous⟩)
    have H := topDesc p (T := TopCat.of T) (TopCat.const a) (TopCat.const b) k
      (by
        apply ConcreteCategory.hom_ext
        intro x
        change a = f (prism E (SSet.toTop.map ι₀ x))
        rw [prism_lo,e])
      (by
        apply ConcreteCategory.hom_ext
        intro x
        change f (prism E (SSet.toTop.map ι₁ x)) = b
        rw [prism_hi,d])
    obtain ⟨v,⟨va,vb,vk⟩,uniq⟩ := H
    refine ⟨v.hom,⟨ConcreteCategory.congr_hom va default,ConcreteCategory.congr_hom vb default,?_⟩,?_⟩
    · intro z
      exact (ConcreteCategory.congr_hom vk ((prism E).symm z)).trans
        (congrArg f ((prism E).apply_symm_apply z))
    · rintro g ⟨ga,gb,gk⟩
      suffices TopCat.ofHom g = v from congrArg TopCat.Hom.hom this
      apply uniq
      refine ⟨?_,?_,?_⟩ <;> apply ConcreteCategory.hom_ext <;> intro z
      · rw [Subsingleton.elim z default]; exact ga
      · rw [Subsingleton.elim z default]; exact gb
      · have t := gk (prism E z)
        change g (SSet.toTop.map (belt p) ((prism E).symm (prism E z))) = _ at t
        rw [Homeomorph.symm_apply_apply] at t
        exact t


namespace Round
open Topology
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := ULift.{1} (↥(Metric.sphere (0 : V n) 1))
variable {n : ℕ}

def insert (a : ℝ) (x : V n) : V (n+1) := WithLp.toLp 2 (Fin.cons a (fun i => x i))
def rest (x : V (n+1)) : V n := WithLp.toLp 2 (fun i => x i.succ)

@[simp] lemma insert_zero (a : ℝ) (x : V n) : insert a x 0 = a := by
  change (Fin.cons a (fun i => x i) : Fin (n+1) → ℝ) 0 = _
  simp
@[simp] lemma insert_succ (a : ℝ) (x : V n) (i : Fin n) : insert a x i.succ = x i := by
  change (Fin.cons a (fun i => x i) : Fin (n+1) → ℝ) i.succ = _
  simp

lemma norm_insert (a : ℝ) (x : V n) : ‖insert a x‖ ^ 2 = a^2 + ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, PiLp.norm_sq_eq_of_L2]
  simp

lemma rebuild (x : V (n+1)) : insert (x 0) (rest x) = x := by
  ext i
  cases i using Fin.cases with
  | zero => exact insert_zero _ _
  | succ j => exact insert_succ _ _ j

lemma norm_one (x : S n) : ‖x.down.val‖ = 1 := by
  simp

def height (t : unitInterval) := 2 * (t : ℝ) - 1
def radius (t : unitInterval) := Real.sqrt (1 - height t ^ 2)
lemma rad_sq (t : unitInterval) : radius t ^ 2 = 1 - height t ^ 2 := by
  apply Real.sq_sqrt
  unfold height
  nlinarith [t.property.1,t.property.2]
lemma rad_nonneg (t : unitInterval) : 0 ≤ radius t := Real.sqrt_nonneg _

def band (n : ℕ) : C(S n × unitInterval,S (n+1)) where
  toFun z := ULift.up ⟨insert (height z.2) (radius z.2 • z.1.down.val),by
    rw [Metric.mem_sphere,dist_zero_right]
    have h := norm_insert (height z.2) (radius z.2 • z.1.down.val)
    rw [norm_smul,norm_one, mul_one, Real.norm_eq_abs, sq_abs,rad_sq] at h
    nlinarith [norm_nonneg (insert (height z.2) (radius z.2 • z.1.down.val))]⟩
  continuous_toFun := by
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    unfold insert
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero =>
      change Continuous fun z : S n × unitInterval => height z.2
      unfold height; fun_prop
    | succ j =>
      change Continuous fun z : S n × unitInterval => radius z.2 * z.1.down.val j
      apply Continuous.mul
      · unfold radius height; fun_prop
      · exact (PiLp.continuous_apply _ _ j).comp (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_fst))

lemma surj [NeZero n] : Function.Surjective (band n) := by
  intro z
  let y := z.down.val
  have eq : (y 0)^2 + ‖rest y‖^2 = 1 := by
    rw [← norm_insert,rebuild,norm_one z,one_pow]
  let t : unitInterval := ⟨(y 0 + 1)/2, by
    constructor <;> nlinarith [sq_nonneg (‖rest y‖)]⟩
  have ht : height t = y 0 := by unfold height; dsimp [t]; ring
  have hr : radius t = ‖rest y‖ := by
    have h := rad_sq t
    rw [ht] at h
    nlinarith [rad_nonneg t,norm_nonneg (rest y)]
  have ex : ∃ x : S n, radius t • x.down.val = rest y := by
    by_cases h : rest y = 0
    · refine ⟨ULift.up ⟨EuclideanSpace.single 0 1, by simp [EuclideanSpace.single]⟩,?_⟩
      rw [hr,h,norm_zero,zero_smul]
    · have he : ‖rest y‖ ≠ 0 := norm_ne_zero_iff.mpr h
      refine ⟨ULift.up ⟨‖rest y‖⁻¹ • rest y,?_⟩,?_⟩
      · rw [Metric.mem_sphere,dist_zero_right,norm_smul, norm_inv, Real.norm_eq_abs,
          abs_norm, inv_mul_cancel₀ he]
      · rw [hr]; exact smul_inv_smul₀ he _
  obtain ⟨x,hx⟩ := ex
  refine ⟨(x,t),ULift.ext (Subtype.ext ?_)⟩
  change insert (height t) (radius t • x.down.val) = y
  rw [ht,hx,rebuild]

lemma factors {T : Type 1} [TopologicalSpace T] (a b : T) (f : C(S n × unitInterval,T))
    (h₀ : ∀ x, f (x,0) = a) (h₁ : ∀ x, f (x,1) = b) :
    Function.FactorsThrough f (band n) := by
  rintro ⟨x,t⟩ ⟨y,s⟩ e
  have h : insert (height t) (radius t • x.down.val) =
      insert (height s) (radius s • y.down.val) := congrArg (fun z => z.down.val) e
  have he := congrArg (fun z : V (n+1) => z 0) h
  simp only [insert_zero,height] at he
  have w : t = s := Subtype.ext (by linarith)
  subst s
  by_cases ht : t = 0
  · subst t; rw [h₀,h₀]
  by_cases ht' : t = 1
  · subst t; rw [h₁,h₁]
  have hr : radius t ≠ 0 := by
    intro h
    have H := rad_sq t
    rw [h] at H
    unfold height at H
    have u : (t : ℝ) ≠ 0 := fun e => ht (Subtype.ext e)
    have v : (t : ℝ) ≠ 1 := fun e => ht' (Subtype.ext e)
    exact (mul_ne_zero u (sub_ne_zero.mpr v)) (by nlinarith)
  have eq : radius t • x.down.val = radius t • y.down.val := by
    ext i
    simpa only [insert_succ] using congrArg (fun z : V (n+1) => z i.succ) h
  have xy : x = y := ULift.ext (Subtype.ext (smul_right_injective _ hr eq))
  rw [xy]

def model (n : ℕ) [NeZero n] : Model (S n) (S (n+1)) := by
  let x : S n := ULift.up ⟨EuclideanSpace.single 0 1, by simp [EuclideanSpace.single]⟩
  refine ⟨band n (x,0),band n (x,1),band n,?_,?_,?_⟩
  · intro y
    apply ULift.ext
    apply Subtype.ext
    change insert (height 0) (radius 0 • y.down.val) =
      insert (height 0) (radius 0 • x.down.val)
    have h : radius 0 = 0 := by norm_num [radius,height]
    rw [h,zero_smul,zero_smul]
  · intro y
    apply ULift.ext
    apply Subtype.ext
    change insert (height 1) (radius 1 • y.down.val) =
      insert (height 1) (radius 1 • x.down.val)
    have h : radius 1 = 0 := by norm_num [radius,height]
    rw [h,zero_smul,zero_smul]
  · intro T _ a b f h₀ h₁
    have Q := IsQuotientMap.of_surjective_continuous (surj (n := n)) (band n).continuous
    let g := Q.lift f (factors a b f h₀ h₁)
    have hg (z) : g (band n z) = f z := DFunLike.congr_fun (Q.lift_comp f (factors a b f h₀ h₁)) z
    refine ⟨g,⟨(hg _).trans (h₀ x),(hg _).trans (h₁ x),hg⟩,?_⟩
    rintro k ⟨_,_,hk⟩
    apply ContinuousMap.ext
    intro z
    obtain ⟨w,rfl⟩ := surj z
    rw [hk,hg]
end Round

theorem vertexSuspension : VertexSuspension := by
  intro n E p h
  obtain ⟨f,g,H,K⟩ := h
  let r : Rank := ⟨n+3,by omega⟩
  have a : GoodMap f := goodEquiv ⟨g,H,K⟩
  obtain ⟨k,hk,hk'⟩ := SphereComparison.evaluation r
  let e : (↥|Sphere r|) ≃ₕ SphereSpec.BallBoundary r :=
    ⟨(sSetTopAdj.counit.app (TopCat.of (SphereSpec.BallBoundary r))).hom,k,hk,hk'⟩
  exact equiv (model p) (Round.model (n+3)) ((Reduction.goodEquivalence a).trans e)
end Suspension

theorem replacement : Replacement := by
  intro n E π hπ
  obtain ⟨F,ρ,hρ⟩ := FamilyExtension.realization ⟨n+1+3,by omega⟩
  obtain ⟨t,a,h⟩ := Reduction.replaceAt Suspension.vertexSuspension n hπ hρ
  exact ⟨_,_,a,t,F,ρ,_,hρ,IsPullback.of_hasPullback t ρ,h⟩

theorem stabilization : Stabilization := by
  intro E π hπ
  choose t a h using fun n => Reduction.replaceAt Suspension.vertexSuspension n (hπ n) (hπ (n+1))
  exact ⟨t,hπ,fun n => ⟨a n,h n⟩⟩

theorem stableSpace : StableSpace := by
  choose E π hπ using fun n : ℕ => FamilyExtension.realization ⟨n+3,by omega⟩
  obtain ⟨t,h⟩ := stabilization E π hπ
  exact ⟨E,π,t,h⟩

open Extension Cylinder

theorem choicePath : ChoicePath := by
  intro r B E F π p f g a b hπ hp ha hb
  obtain ⟨v,w,hv,hw,vw,wv,K⟩ := choices p _ _ a b hp
    (fibPull (IsPullback.of_hasPullback f π) hπ.1)
    (fibPull (IsPullback.of_hasPullback g π) hπ.1) ha hb
  let e := v ≫ pullback.snd g π
  have c : IsComparison e g := by
    have he : e ≫ π = pullback.fst f π ≫ g := by
      unfold e
      rw [Category.assoc,← pullback.condition,← Category.assoc,hv]
    apply FamilyExtension.fibrewiseOfInverse he w hw
    · have d : pullback.lift (pullback.fst f π) e he.symm = v := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst,hv]
        · rw [pullback.lift_snd]
      rw [d]
      exact vw
    · obtain ⟨H,h₀,h₁,k⟩ := wv
      refine ⟨H ≫ pullback.snd g π,?_,?_,?_⟩
      · rw [← Category.assoc,h₀,Category.assoc]
      · rw [← Category.assoc,h₁,Category.id_comp]
      · rw [Category.assoc,← pullback.condition,← Category.assoc,k,Category.assoc]
  obtain ⟨P,t,h,eq⟩ := (FamilyExtension.paths r F π hπ B f g e c).1
  refine ⟨P,t,h,?_⟩
  rw [eq]
  obtain ⟨H,h₀,h₁,k⟩ := K
  refine ⟨H ≫ pullback.snd g π,?_,?_,?_⟩
  · rw [← Category.assoc,h₀,Category.assoc]
  · rw [← Category.assoc,h₁]
  · rw [Category.assoc,← pullback.condition,← Category.assoc,k,Category.assoc]

theorem transitionPull : TransitionPull := by
  intro t E π h n B X p j f P
  obtain ⟨a,ha⟩ := h.2 n
  have Q := FamilyExtension.inclPullback (π := π (n+1)) (f := t n) f rfl
  obtain ⟨_,⟨b,⟨hb,_⟩,_⟩⟩ := pullReplacement P Q a
    (fibPull (IsPullback.of_hasPullback (t n) (π (n+1))) (h.1 _).1) ha
  exact ⟨b,hb⟩

theorem assembly : Assembly := by
  intro t E π h U X p hp
  choose f i H using fun n => @Reduction.classify _ _ _ (p n) (hp n).1 _ _ (h.1 n)
    (hp n).2.1 (hp n).2.2.1
  have tracks (n : ℕ) :
      ∃ P : Track (nextMap (vectorStages U) n ≫ f (n+1)) (f n ≫ t n),
        ∃ a b, Realized (Cylinder.projection (p n)) (pullback.fst _ _) a ∧
          Realized (Cylinder.projection (p n)) (pullback.fst _ _) b ∧ Matched (π (n+1)) (p n) a b P := by
    obtain ⟨b,hb⟩ := transitionPull h n (H n)
    obtain ⟨a,ha⟩ := (hp n).2.2.2
    let R := (IsPullback.of_hasPullback (nextMap (vectorStages U) n) (p (n+1))).paste_vert (H (n+1))
    have Q : IsPullback (pullback.fst _ _) R.isoPullback.inv (𝟙 _)
        (pullback.fst (nextMap (vectorStages U) n) (p (n+1))) :=
      IsPullback.of_vert_isIso ⟨by rw [Category.comp_id,R.isoPullback_inv_fst]⟩
    have A : IsPullback (Cylinder.projection (p n)) (𝟙 _) (𝟙 _) (Cylinder.projection (p n)) :=
      IsPullback.of_id_snd
    have hc := realizedPullback A Q (b := a ≫ R.isoPullback.hom) ha
      (by rw [Category.assoc,R.isoPullback_hom_fst,ha.1])
      (by rw [Category.assoc,Iso.hom_inv_id,Category.comp_id,Category.id_comp])
    obtain ⟨P,hP⟩ := choicePath (h.1 _) (hp n).1 hc hb
    exact ⟨P,_,_,hc,hb,hP⟩
  choose P hP using tracks
  have step (n : ℕ) : nextMap (compactStages t) n = t (n+1) := by
    unfold nextMap compactStages
    rw [Functor.ofSequence_map_homOfLE_succ]
  let D : SquareData (vectorStages U) (compactStages t) :=
    ⟨fun n => f n ≫ t n,fun n => (P n).map ≫ t (n+1),
      fun n => by rw [← Category.assoc,(P n).start,Category.assoc],
      fun n => by rw [← Category.assoc,(P n).finish,step]⟩
  obtain ⟨J,K,k₀,k₁,L⟩ := strictification _ _ D (stageConditions.1 U) (stageConditions.2 t)
  refine ⟨f,P,J,K,fun n => ⟨_,H n⟩,hP,k₀,k₁,fun n => ?_⟩
  obtain ⟨l,a,b,c⟩ := L n
  rw [step] at b
  exact ⟨l,a,b,c⟩

namespace Cylinder
theorem parameterExtension : ParameterExtension := by
  intro E F B D L C T p q r s a b ha ar hs bs u f hf
  obtain ⟨v,⟨l,m,n,h⟩,_⟩ := parameterAction E F B D L p q u f hf
  have sq : CommSq (v ≫ b) (a ▷ L) s (r ▷ L ≫ u) :=
    ⟨by rw [Category.assoc,bs,h,← Category.assoc,← comp_whiskerRight,ar]⟩
  have := ha.whiskerRight L s ((HomotopicalAlgebra.fibration_iff s).mp hs)
  refine ⟨v,sq.lift,l,m,n,h,sq.fac_left,sq.fac_right,?_⟩
  intro w hw ws
  obtain ⟨H,H₀,H₁,d,k⟩ := FamilyExtension.relativeLift (ha.whiskerRight L) hs
    sq.fac_right ws (sq.fac_left.trans hw.symm)
  rw [sq.fac_left] at k
  exact ⟨H,H₀,H₁,d,k⟩
end Cylinder
end IndexGeometry.TOP08.Stable
noncomputable section
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open scoped Simplicial
namespace IndexGeometry.TOP08.Stable
open Ordered Cylinder
set_option backward.isDefEq.respectTransparency false
namespace Suspension
open scoped ContinuousMap unitInterval
open JointFoundations.FND08 (prismHomeomorphism)
open P202Specs.Topology (HasHomotopyInverse)
variable {X Y A D : TopCat.{1}} {E F : Base}

lemma pre (i : F ⟶ E) (f : E ⟶ TopCat.toSSet.obj X) :
    adj (i ≫ f) = SSet.toTop.map i ≫ adj f := sSetTopAdj.homEquiv_naturality_left_symm _ _
lemma post (f : E ⟶ TopCat.toSSet.obj X) (i : X ⟶ Y) :
    adj (f ≫ TopCat.toSSet.map i) = adj f ≫ i := sSetTopAdj.homEquiv_naturality_right_symm _ _
lemma evalMap (i : X ⟶ Y) :
    adj (TopCat.toSSet.map i) = sSetTopAdj.counit.app X ≫ i := by
  have e := post (𝟙 (TopCat.toSSet.obj X)) i
  rw [Category.id_comp] at e
  rw [e]
  unfold adj
  rw [Adjunction.homEquiv_counit,SSet.toTop.map_id,Category.id_comp]

lemma adj_inj : Function.Injective (adj (E := E) (X := X)) := (sSetTopAdj.homEquiv _ _).symm.injective
abbrev pt (E : Base) := stdSimplex.isTerminalObj₀.from E
lemma vertex (p : X ⟶ A) (x : Δ[0] ⟶ TopCat.toSSet.obj A) {z : A} (hz : adj x default = z) :
    IsPullback (pt (TopCat.toSSet.obj (Fi p z))) (TopCat.toSSet.map (inclFi p z)) x (TopCat.toSSet.map p) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply adj_inj
    rw [pre,post]
    apply ConcreteCategory.hom_ext
    intro t
    rw [TopCat.comp_app,Subsingleton.elim (SSet.toTop.map _ t) default,hz]
    rw [evalMap]
    exact (sSetTopAdj.counit.app (Fi p z) t).property.symm
  · intro T f g _ w
    apply adj_inj
    have h := congrArg (adj (X := X) (E := T)) w
    rw [post,post] at h
    apply ConcreteCategory.hom_ext
    intro t
    exact Subtype.ext (ConcreteCategory.congr_hom h t)
  · intro T f g w
    have h := congrArg (adj (X := A) (E := T)) w
    rw [pre,post] at h
    have hw (t : |T|) : p (adj g t) = z :=
      (ConcreteCategory.congr_hom h t).symm.trans
        ((congrArg (adj x) (Subsingleton.elim _ default)).trans hz)
    let k : |T| ⟶ Fi p z :=
      TopCat.ofHom ⟨fun t => ⟨adj g t,hw t⟩,(adj g).hom.continuous.subtype_mk _⟩
    refine ⟨sSetTopAdj.homEquiv _ _ k,stdSimplex.isTerminalObj₀.hom_ext _ _,?_⟩
    rw [← Adjunction.homEquiv_naturality_right]
    exact (sSetTopAdj.homEquiv _ _).apply_symm_apply g

variable {p : X ⟶ A} {q : Y ⟶ D} {u : A ⟶ D}
def evaluate (S : Ordinary p q u) : |TopCat.toSSet.obj X ⊗ Δ[1]| ⟶ Y :=
  TopCat.ofHom ⟨fun z => S.band (sSetTopAdj.counit.app X (prism _ z).1,(prism _ z).2),
    S.band.continuous.comp
      (((sSetTopAdj.counit.app X).hom.continuous.comp (prism _).continuous.fst).prodMk
        (prism _).continuous.snd)⟩

lemma sample (S : Ordinary p q u) :
    ∃ w : Double (TopCat.toSSet.map p) ⟶ TopCat.toSSet.obj Y, south _ ≫ w = TopCat.toSSet.map S.lo ∧
      north _ ≫ w = TopCat.toSSet.map S.hi ∧ adj (belt _ ≫ w) = evaluate S ∧
      w ≫ TopCat.toSSet.map q = Cylinder.projection (TopCat.toSSet.map p) ≫ TopCat.toSSet.map u := by
  let h := sSetTopAdj.homEquiv _ _ (evaluate S)
  have e : adj h = evaluate S := (sSetTopAdj.homEquiv _ _).symm_apply_apply _
  have a : TopCat.toSSet.map p ≫ TopCat.toSSet.map S.lo = ι₀ ≫ h := by
    apply adj_inj
    rw [← Functor.map_comp,evalMap,pre,e]
    apply ConcreteCategory.hom_ext
    intro x
    change S.lo (p _) = S.band (sSetTopAdj.counit.app X (prism _ (SSet.toTop.map ι₀ x)).1, (prism _ (SSet.toTop.map ι₀ x)).2)
    rw [prism_lo,S.start]
    rfl
  have b : ι₁ ≫ h = TopCat.toSSet.map p ≫ TopCat.toSSet.map S.hi := by
    apply adj_inj
    rw [← Functor.map_comp,evalMap,pre,e]
    apply ConcreteCategory.hom_ext
    intro x
    change S.band (sSetTopAdj.counit.app X (prism _ (SSet.toTop.map ι₁ x)).1, (prism _ (SSet.toTop.map ι₁ x)).2) = S.hi (p _)
    rw [prism_hi,S.finish]
    rfl
  obtain ⟨w,⟨l,m,k⟩,_⟩ := universalProperty _ _ _ _ _ _ _ a b
  refine ⟨w,l,k,by rw [m,e],?_⟩
  apply Cylinder.hom_ext
  · rw [← Category.assoc,l,← Functor.map_comp,S.lowOver,← Category.assoc,south_proj,Category.id_comp]
  · rw [← Category.assoc,m,← Category.assoc (belt _),belt_proj,Category.assoc,← Functor.map_comp]
    apply adj_inj
    rw [post,e,pre,evalMap]
    apply ConcreteCategory.hom_ext
    intro x
    exact S.over _ _
  · rw [← Category.assoc,k,← Functor.map_comp,S.highOver,north_proj_assoc]

lemma prism_nat (i : E ⟶ F) (x : |E|) (t : unitInterval) :
    prism F (SSet.toTop.map (i ▷ Δ[1]) ((prism E).symm (x,t))) = (SSet.toTop.map i x,t) := by
  have e : ∀ z, prism F (SSet.toTop.map (i ▷ Δ[1]) z) =
      (SSet.toTop.map i (prism E z).1,(prism E z).2) := fun z =>
    congrArg (fun y : (↥|F| × ULift.{1} unitInterval) => (y.1,y.2.down))
      (ConcreteCategory.congr_hom (prismHomeomorphism.2 i) z)
  rw [e,Homeomorph.apply_symm_apply]

lemma covered {M : Model (↥|TopCat.toSSet.obj X|) (↥|E|)} {N : Model X Y} {d : E ⟶ TopCat.toSSet.obj Y}
    {r s : Rank} (hx : X ≃ₕ SphereSpec.BallBoundary r) (hy : Y ≃ₕ SphereSpec.BallBoundary s)
    (H : Covers M N (sSetTopAdj.counit.app X).hom (adj d).hom) : GoodMap d := by
  apply SphereComparison.inverse_cancel_left (SphereComparison.evaluation_of_model hy)
  change HasHomotopyInverse (SSet.toTop.map d ≫ sSetTopAdj.counit.app Y).hom
  have ae : adj d = SSet.toTop.map d ≫ sSetTopAdj.counit.app Y := by unfold adj; rw [Adjunction.homEquiv_counit]
  rw [← ae]
  obtain ⟨i,h,k⟩ := SphereComparison.evaluation_of_model hx
  obtain ⟨g,c,b,t⟩ := lift N M i
  obtain ⟨a,l,j⟩ := H
  change HasHomotopyInverse (adj d).hom
  refine ⟨g,hom M _ _ ?_ h,hom N _ _ ?_ k⟩
  · exact ⟨by simp [a,c],by simp [l,b],fun x u => by simp [j,t]⟩
  · exact ⟨by simp [a,c],by simp [l,b],fun x u => by simp [j,t]⟩

lemma coveredAt (S : Ordinary p q u) (x : Δ[0] ⟶ TopCat.toSSet.obj A) {z : A} (hz : adj x default = z)
    {w : Double (TopCat.toSSet.map p) ⟶ TopCat.toSSet.obj Y} (l : south _ ≫ w = TopCat.toSSet.map S.lo)
    (h : north _ ≫ w = TopCat.toSSet.map S.hi) (b : adj (belt _ ≫ w) = evaluate S)
    (d : Double (pt (TopCat.toSSet.obj (Fi p z))) ⟶ TopCat.toSSet.obj (Fi q (u z)))
    (e : d ≫ TopCat.toSSet.map (inclFi q (u z)) = mapOver (vertex p x hz).w ≫ w) :
    Covers (model (pt _)) (S.fibre z) (sSetTopAdj.counit.app (Fi p z)).hom (adj d).hom := by
  have eq {V : Base} (i : V ⟶ Double (pt (TopCat.toSSet.obj (Fi p z)))) :
      SSet.toTop.map i ≫ adj d ≫ inclFi q (u z) =
        adj (i ≫ mapOver (vertex p x hz).w ≫ w) := by
    rw [← post,e,pre i]
  refine ⟨?_,?_,?_⟩
  · have a := eq (south _)
    rw [← Category.assoc (south _),south_map,Category.assoc x,l,post] at a
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom a default).trans
      ((congrArg S.lo hz).trans (S.lowAt z).symm)
  · have a := eq (north _)
    rw [north_map_assoc,h,post] at a
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom a default).trans
      ((congrArg S.hi hz).trans (S.highAt z).symm)
  · intro y t
    have a := eq (belt _)
    rw [← Category.assoc (belt _),belt_map,Category.assoc (TopCat.toSSet.map _ ▷ Δ[1]),pre,b] at a
    apply Subtype.ext
    refine (ConcreteCategory.congr_hom a ((prism _).symm (y,t))).trans ?_
    rw [TopCat.comp_app]
    change S.band (sSetTopAdj.counit.app X (prism _ _).1,(prism _ _).2) =
      inclFi q (u z) ((S.fibre z).band (_,t))
    rw [prism_nat,S.bandAt]
    have j := ConcreteCategory.congr_hom (sSetTopAdj.counit.naturality (inclFi p z)) y
    exact congrArg (fun v => S.band (v,t)) j

lemma test {B C T V U W : Base} {p : T ⟶ B} {q : V ⟶ C} {u : B ⟶ C}
    {w : T ⟶ V} (e : w ≫ q = p ≫ u) {x : Δ[0] ⟶ B}
    {l : U ⟶ Δ[0]} {i : U ⟶ T} {k : W ⟶ Δ[0]} {j : W ⟶ V}
    (P : IsPullback l i x p) (Q : IsPullback k j (x ≫ u) q)
    (H : ∀ d : U ⟶ W, d ≫ j = i ≫ w → GoodMap d) :
    GoodMap (fibreMap (pullback.lift_fst p w e.symm) x) := by
  let d := Q.lift l (i ≫ w) (by rw [Category.assoc,e,← Category.assoc,P.w,Category.assoc])
  have hd : d ≫ j = i ≫ w := Q.lift_snd _ _ _
  have hk : d ≫ k = l := Q.lift_fst _ _ _
  let A := (IsPullback.of_hasPullback x (pullback.fst u q)).paste_vert
    (IsPullback.of_hasPullback u q)
  apply goodCancel (goodIso P.isoPullback)
  apply goodCancelRight (goodIso A.isoPullback)
  suffices P.isoPullback.hom ≫ fibreMap (pullback.lift_fst p w e.symm) x ≫ A.isoPullback.hom =
      d ≫ Q.isoPullback.hom by
    rw [Category.assoc,this]
    exact goodComp (H d hd) (goodIso Q.isoPullback)
  apply pullback.hom_ext
  · simp only [Category.assoc,IsPullback.isoPullback_hom_fst,fibreMap,pullback.lift_fst,hk]
  · simp only [Category.assoc,IsPullback.isoPullback_hom_snd,fibreMap,pullback.lift_snd_assoc,
      pullback.lift_snd,IsPullback.isoPullback_hom_snd_assoc,hd]

theorem comparison : Comparison := by
  intro X Y A D p q u S n h
  obtain ⟨w,l,k,b,e⟩ := sample S
  refine ⟨pullback.lift _ w e.symm,⟨pullback.lift_fst _ _ _,?_⟩,?_⟩
  · intro x
    let z := adj x default
    have a : adj (x ≫ TopCat.toSSet.map u) default = u z := by rw [post]; rfl
    apply test e (baseChange (vertex p x (z := z) rfl)) (vertex q _ a)
    intro d hd
    let hx := (h z).some
    have hy : Nonempty ((Fi q (u z)) ≃ₕ SphereSpec.BallBoundary ⟨n+1+3,by omega⟩) :=
      equiv (S.fibre z) (Round.model (n+3)) hx
    exact covered (r := ⟨n+3,by omega⟩) (s := ⟨n+1+3,by omega⟩) hx hy.some
      (coveredAt S x rfl l k b d hd)
  · dsimp only
    rw [pullback.lift_snd]
    exact ⟨l,k,fun y => ConcreteCategory.congr_hom b y⟩

end Suspension
end IndexGeometry.TOP08.Stable

namespace IndexGeometry.TOP08.Stable
open Ordered Extension Cylinder TOP05.GrassSpec HomotopicalAlgebra
open SSet.modelCategoryQuillen
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace UnitSphere
open scoped ContinuousMap
open Support.UnitSphereGeometry

lemma spherical (n : ℕ) (z : PlaneSpace n) :
    Nonempty (Suspension.Fi (proj n) z ≃ₕ SphereSpec.BallBoundary ⟨n+3,by omega⟩) :=
  ⟨(fibres n z).some.toHomotopyEquiv⟩

lemma singularType (n : ℕ) (v : Δ[0] ⟶ TopCat.toSSet.obj (PlaneSpace n)) :
    SameType (pullback v (sing n)) (Sphere (n+3)) := by
  let z := Suspension.adj v default
  let e := (Suspension.vertex (proj n) v (z := z) rfl).isoPullback
  let F := Suspension.Fi (proj n) z
  let h := (spherical n z).some
  obtain ⟨i,h₀,h₁⟩ := SphereComparison.evaluation_of_model (E := F) (r := ⟨n+3,by omega⟩) h
  let d : (↥|TopCat.toSSet.obj F|) ≃ₕ F := ⟨(sSetTopAdj.counit.app F).hom,i,h₀,h₁⟩
  have := kanAt (horns n) v
  exact Reduction.sameSphere (r := ⟨n+3,by omega⟩)
    (((Reduction.goodEquivalence (goodIso e.symm)).trans d).trans h)

lemma ordinary (U : RealTower) (h : ordinaryTower.{0} ℝ U) (n : ℕ) :
    ∃ a : Double (sing n) ⟶ pullback (nextMap (vectorStages U) n) (sing (n+1)),
      Realized (Cylinder.projection _) (pullback.fst _ _) a ∧
      Evaluates U n (a ≫ pullback.snd _ _) := by
  obtain ⟨S,lo,band⟩ := Support.UnitSphereGeometry.formulas U h n
  obtain ⟨c,hc,h₁⟩ := Suspension.comparison S n (spherical n)
  unfold nextMap vectorStages
  rw [Functor.ofSequence_map_homOfLE_succ]
  exact ⟨c,hc,S,lo,band,h₁⟩

theorem sequence : Sequence := by
  intro U h n
  obtain ⟨c,hc,_⟩ := ordinary U h n
  exact ⟨horns n,smallLifts n,singularType n,c,hc⟩

theorem classifyingMap : ClassifyingMap := by
  intro E π t h U hu
  choose f i H using fun n => @Reduction.classify _ _ _ (sing n) (horns n) _ _ (h.1 n)
    (smallLifts n) (singularType n)
  have tracks (n : ℕ) :
      ∃ P : Track (nextMap (vectorStages U) n ≫ f (n+1)) (f n ≫ t n),
        Square π t U f i H n P := by
    obtain ⟨b,hb⟩ := h.2 n
    have B := FamilyExtension.inclPullback (π := π (n+1)) (f := t n) (f n) rfl
    obtain ⟨_,⟨c,⟨hc,k⟩,_⟩⟩ := pullReplacement (H n) B b
      (fibPull (IsPullback.of_hasPullback (t n) (π (n+1))) (h.1 _).1) hb
    obtain ⟨a,ha,ev⟩ := ordinary U hu n
    let R := (IsPullback.of_hasPullback (nextMap (vectorStages U) n) (sing (n+1))).paste_vert
      (H (n+1))
    have Q : IsPullback (pullback.fst _ _) R.isoPullback.inv (𝟙 _)
        (pullback.fst (nextMap (vectorStages U) n) (sing (n+1))) :=
      IsPullback.of_vert_isIso ⟨by rw [Category.comp_id,R.isoPullback_inv_fst]⟩
    have A : IsPullback (Cylinder.projection (sing n)) (𝟙 _) (𝟙 _) (Cylinder.projection (sing n)) :=
      IsPullback.of_id_snd
    have hd := realizedPullback A Q (b := a ≫ R.isoPullback.hom) ha
      (by rw [Category.assoc,R.isoPullback_hom_fst,ha.1])
      (by rw [Category.assoc,Iso.hom_inv_id,Category.comp_id,Category.id_comp])
    obtain ⟨P,hP⟩ := choicePath (h.1 _) (horns n) hd hc
    exact ⟨P,a,b,c,ha,ev,hb,hc,k,hP⟩
  choose P hP using tracks
  have step (n : ℕ) : nextMap (compactStages t) n = t (n+1) := by
    unfold nextMap compactStages
    rw [Functor.ofSequence_map_homOfLE_succ]
  let D : SquareData (vectorStages U) (compactStages t) :=
    ⟨fun n => f n ≫ t n,fun n => (P n).map ≫ t (n+1),
      fun n => by rw [← Category.assoc,(P n).start,Category.assoc],
      fun n => by rw [← Category.assoc,(P n).finish,step]⟩
  obtain ⟨J,K,k₀,k₁,L⟩ := strictification _ _ D (stageConditions.1 U) (stageConditions.2 t)
  refine ⟨J,f,i,H,P,fun n => ⟨K n,k₀ n,k₁ n⟩,hP,?_,fun n => ?_⟩
  · intro n Y v
    exact ReductionOrientation.transport (h.1 (n+1)) _
  obtain ⟨l,a,b,c⟩ := L n
  rw [step] at b
  exact ⟨l,a,b,c⟩
end UnitSphere

namespace Telescope
open MorphismProperty
attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

local instance : MorphismProperty.IsSmall.{1} SSet.modelCategoryQuillen.I.{1} :=
  isSmall_ofHoms ..

local instance : IsCardinalForSmallObjectArgument SSet.modelCategoryQuillen.I.{1}
    Cardinal.aleph0.{1} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{1} A := by
      obtain ⟨n⟩ := hi
      infer_instance
    infer_instance


abbrev Triv := (monomorphisms Base).rlp

lemma factorStep {A B : Base} (g : A ⟶ B) :
    ∃ (T : Base) (i : A ⟶ T) (p : T ⟶ B), i ≫ p = g ∧ Mono i ∧ Triv p := by
  have : HasCoproducts.{1} (Type 1) := fun J => inferInstanceAs (HasColimitsOfShape (Discrete J) (Type 1))
  have : IsStableUnderCoproducts.{1} (monomorphisms Base) := by
    exact inferInstanceAs (IsStableUnderCoproducts.{1} (monomorphisms SSet.{1}))
  have hm : SSet.modelCategoryQuillen.I.{1}.rlp.llp ≤ monomorphisms Base := by
    rw [SmallObject.llp_rlp_of_isCardinalForSmallObjectArgument.{1} _ Cardinal.aleph0.{1},retracts_le_iff,transfiniteCompositions_le_iff.{1},
      pushouts_le_iff,coproducts_le_iff.{1}]
    exact I_le_monomorphisms
  let := SmallObject.hasFunctorialFactorization SSet.modelCategoryQuillen.I.{1} Cardinal.aleph0.{1}
  obtain ⟨T,i,p,e,hi,hp⟩ := factorizationData SSet.modelCategoryQuillen.I.rlp.llp
    SSet.modelCategoryQuillen.I.rlp g
  exact ⟨T,i,p,e,hm _ hi,by unfold Triv; rw [rlp_monomorphisms]; exact hp⟩

structure Piece {V G : ℕ ⥤ Base} (j : V ⟶ G) (n : ℕ) where
  top : Base
  q : top ⟶ G.obj n
  k : V.obj n ⟶ top
  triv : Triv q
  fac : k ≫ q = j.app n

lemma build {V G : ℕ ⥤ Base} (j : V ⟶ G) (hm : ∀ n, Mono (nextMap V n)) :
    ∃ (T : ℕ ⥤ Base) (q : T ⟶ G) (k : V ⟶ T), Telescope q ∧ k ≫ q = j := by
  have step (n : ℕ) (a : Piece j n) :
      ∃ (b : Piece j (n+1)) (i : a.top ⟶ b.top), Mono i ∧ i ≫ b.q = a.q ≫ nextMap G n ∧
        nextMap V n ≫ b.k = a.k ≫ i := by
    obtain ⟨T,i,p,h,hi,hp⟩ := factorStep (a.q ≫ nextMap G n)
    have sq : CommSq (a.k ≫ i) (nextMap V n) p (j.app (n+1)) :=
      ⟨by rw [Category.assoc,h,← Category.assoc,a.fac]; exact (j.naturality _).symm⟩
    have := hp _ (hm n)
    exact ⟨⟨T,p,sq.lift,hp,sq.fac_right⟩,i,hi,h,sq.fac_left⟩
  let a : ∀ n, Piece j n := Nat.rec ⟨_,𝟙 _,j.app 0,rlp_of_isIso _ _,Category.comp_id _⟩
    (fun n z => (step n z).choose)
  have edges (n : ℕ) : ∃ i : (a n).top ⟶ (a (n+1)).top,
      Mono i ∧ i ≫ (a (n+1)).q = (a n).q ≫ nextMap G n ∧
      nextMap V n ≫ (a (n+1)).k = (a n).k ≫ i := (step n (a n)).choose_spec
  choose i h using edges
  let T := Functor.ofSequence (X := fun n => (a n).top) i
  have t n : nextMap T n = i n := Functor.ofSequence_map_homOfLE_succ i n
  let q : T ⟶ G := NatTrans.ofSequence (fun n => (a n).q) (fun n => by
    unfold T; rw [Functor.ofSequence_map_homOfLE_succ]; exact (h n).2.1)
  let k : V ⟶ T := NatTrans.ofSequence (fun n => (a n).k) (fun n => by
    unfold T; rw [Functor.ofSequence_map_homOfLE_succ]; exact (h n).2.2)
  refine ⟨T,q,k,⟨fun n => ?_,fun n => (a n).triv⟩,?_⟩
  · rw [t]; exact (h n).1
  · exact NatTrans.ext (funext fun n => (a n).fac)

lemma trivialColimit {I : Type 1} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {A B : I ⥤ Base} (q : A ⟶ B) (hq : ∀ n, Triv (q.app n)) : Triv (colimMap q) := by
  unfold Triv
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  constructor
  intro a b sq
  obtain ⟨i,c,hc⟩ := factor (A := A) a
  obtain ⟨k,d,hd⟩ := factor (A := B) b
  have H := eventuallyEqual (A := B) (c ≫ q.app i) ((∂Δ[n]).ι ≫ d)
    (by rw [Category.assoc,← ι_colimMap,← Category.assoc,hc,sq.w,Category.assoc,hd])
  obtain ⟨m,hm,hi,hk⟩ := (H.and ((eventually_ge_atTop i).and (eventually_ge_atTop k))).exists
  let f := homOfLE hi
  let g := homOfLE hk
  have W : CommSq (c ≫ A.map f) (∂Δ[n]).ι (q.app m) (d ≫ B.map g) :=
    ⟨by rw [Category.assoc,q.naturality,← Category.assoc,hm f g,Category.assoc]⟩
  have := hq m (∂Δ[n]).ι inferInstance
  refine CommSq.HasLift.mk' { l := W.lift ≫ colimit.ι A m, fac_left := ?_, fac_right := ?_ }
  · rw [← Category.assoc,W.fac_left,Category.assoc,colimit.w,hc]
  · rw [Category.assoc,ι_colimMap,← Category.assoc,W.fac_right,Category.assoc,colimit.w,hd]

open private two ends endpoint both ends_ext prismLift from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension

variable {A B C D V X : Base}
lemma monoBox {i : A ⟶ B} {j : C ⟶ D} (hi : Mono i) (hj : Mono j)
    (u : (curriedTensor Base).PushoutObjObj i j) : Mono u.ι := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [CategoryTheory.mono_iff_injective]
  have l (x : (B ⊗ C).obj m) :
      u.ι.app m (u.inl.app m x) = (x.1,j.app m x.2) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app u.inl_ι m) x
  have r (x : (A ⊗ D).obj m) :
      u.ι.app m (u.inr.app m x) = (i.app m x.1,x.2) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app u.inr_ι m) x
  have mixed (x : (B ⊗ C).obj m) (y : (A ⊗ D).obj m)
      (e : u.ι.app m (u.inl.app m x) = u.ι.app m (u.inr.app m y)) :
      u.inl.app m x = u.inr.app m y := by
    rw [l,r] at e
    obtain ⟨a,c⟩ := x
    obtain ⟨b,d⟩ := y
    change (a,j.app m c) = (i.app m b,d) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ConcreteCategory.congr_hom (NatTrans.congr_app u.isPushout.w m) ((b,c) : (A ⊗ C).obj m)
  intro x y h
  rcases Types.eq_or_eq_of_isPushout (u.isPushout.app m) x with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
    rcases Types.eq_or_eq_of_isPushout (u.isPushout.app m) y with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · rw [l,l] at h
    exact congrArg (u.inl.app m) (Prod.ext (Prod.mk.inj h).1
      ((CategoryTheory.mono_iff_injective _).mp (inferInstance : Mono (j.app m)) (Prod.mk.inj h).2))
  · exact mixed _ _ h
  · exact (mixed _ _ h.symm).symm
  · rw [r,r] at h
    exact congrArg (u.inr.app m) (Prod.ext
      ((CategoryTheory.mono_iff_injective _).mp (inferInstance : Mono (i.app m)) (Prod.mk.inj h).1)
      (Prod.mk.inj h).2)
end Telescope

namespace Telescope
open private two ends endpoint both ends_ext prismLift from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension
variable {X V B C : Base} {j : V ⟶ B} {k : V ⟶ C} {q : C ⟶ B} {s : X ⟶ C}

lemma monoEnds (X : Base) : Mono (X ◁ ends) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [CategoryTheory.mono_iff_injective]
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  change (x,ends.app m i) = (y,ends.app m j) at h
  exact Prod.ext (Prod.mk.inj h).1
    ((CategoryTheory.mono_iff_injective _).mp (inferInstance : Mono (ends.app m)) (Prod.mk.inj h).2)

lemma projectOnto (hq : Triv q) (w : k ≫ q = j) (s : X ⟶ C) :
    Function.Surjective (projectLift (s := s) w) := by
  intro l
  have h : CommSq (both (l.vector ≫ k) s) (X ◁ ends) q l.path := by
    constructor
    apply ends_ext
    · change (l.vector ≫ k) ≫ q = ι₀ ≫ l.path
      rw [l.start,Category.assoc,w]
    · exact l.finish.symm
  have := hq _ (monoEnds X)
  have a : ι₀ ≫ h.lift = l.vector ≫ k := congrArg (endpoint 0 ≫ ·) h.fac_left
  have b : ι₁ ≫ h.lift = s := congrArg (endpoint 1 ≫ ·) h.fac_left
  refine ⟨⟨l.vector,h.lift,a,b⟩,?_⟩
  simp only [projectLift,h.fac_right]

def pair (f g : X ⊗ Δ[1] ⟶ C) : (X ⊗ two) ⊗ Δ[1] ⟶ C :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) ≫ both f g

lemma pair_ext {a b : (X ⊗ two) ⊗ Δ[1] ⟶ C}
    (e : (endpoint 0 : X ⟶ _) ▷ Δ[1] ≫ a = endpoint 0 ▷ Δ[1] ≫ b)
    (d : (endpoint 1 : X ⟶ _) ▷ Δ[1] ≫ a = endpoint 1 ▷ Δ[1] ≫ b) : a = b := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨x,⟨i⟩⟩,z⟩
  fin_cases i
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) ((x,z) : (X ⊗ Δ[1]).obj m)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app d m) ((x,z) : (X ⊗ Δ[1]).obj m)

lemma connects_iff (hq : Triv q) (w : k ≫ q = j) (l m : Lift k s) :
    Connects l m ↔ Connects (projectLift w l) (projectLift w m) := by
  constructor
  · rintro ⟨d,a,b,c,e⟩
    refine ⟨⟨d.vector,d.path ≫ q,?_,?_⟩,a,b,?_,?_⟩
    · rw [← Category.assoc,d.start,Category.assoc,w]
    · rw [← Category.assoc,d.finish,Category.assoc]
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) c)
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) e)
  rintro ⟨d,a,b,c,e⟩
  change ι₀ ≫ d.vector = l.vector at a
  change ι₁ ≫ d.vector = m.vector at b
  let u := Functor.PushoutObjObj.ofHasPushout (curriedTensor Base) (X ◁ ends) ends
  have ha : (X ◁ ends) ▷ two ≫ both (d.vector ≫ k) (fst _ _ ≫ s) =
      (X ⊗ two) ◁ ends ≫ pair l.path m.path := by
    apply ends_ext
    · change (X ◁ ends) ≫ d.vector ≫ k = ι₀ ≫ pair l.path m.path
      apply ends_ext
      · rw [← Category.assoc (endpoint _) (X ◁ ends),← Category.assoc (endpoint _) ι₀,← ι₀_comp,Category.assoc ι₀]
        change ι₀ ≫ d.vector ≫ k = ι₀ ≫ l.path
        rw [← Category.assoc,a,l.start]
      · rw [← Category.assoc (endpoint _) (X ◁ ends),← Category.assoc (endpoint _) ι₀,← ι₀_comp,Category.assoc ι₀]
        change ι₁ ≫ d.vector ≫ k = ι₀ ≫ m.path
        rw [← Category.assoc,b,m.start]
    · change (X ◁ ends) ≫ fst _ _ ≫ s = ι₁ ≫ pair l.path m.path
      apply ends_ext
      · rw [← Category.assoc (endpoint _) (X ◁ ends),← Category.assoc (endpoint _) ι₁,← ι₁_comp,Category.assoc ι₁]
        exact l.finish.symm
      · rw [← Category.assoc (endpoint _) (X ◁ ends),← Category.assoc (endpoint _) ι₁,← ι₁_comp,Category.assoc ι₁]
        exact m.finish.symm
  have hb : both (d.vector ≫ k) (fst _ _ ≫ s) ≫ q = (X ⊗ Δ[1]) ◁ ends ≫ d.path := by
    apply ends_ext
    · change (d.vector ≫ k) ≫ q = ι₀ ≫ d.path
      rw [Category.assoc,w,d.start]
    · change (fst _ _ ≫ s) ≫ q = ι₁ ≫ d.path
      rw [Category.assoc,d.finish]
  have hc : pair l.path m.path ≫ q = (X ◁ ends) ▷ Δ[1] ≫ d.path := by
    apply pair_ext
    · exact c.symm
    · exact e.symm
  obtain ⟨z,hz,hz',_⟩ := prismLift u (hq _ (monoBox (monoEnds X) inferInstance u)) _ _ _ ha hb hc
  exact ⟨⟨d.vector,z,congrArg (endpoint 0 ≫ ·) hz,congrArg (endpoint 1 ≫ ·) hz⟩,
    a,b,congrArg ((endpoint 0 : X ⟶ _) ▷ Δ[1] ≫ ·) hz',
    congrArg ((endpoint 1 : X ⟶ _) ▷ Δ[1] ≫ ·) hz'⟩
end Telescope

theorem telescopeClasses : TelescopeClasses := by
  intro V G j hm
  obtain ⟨T,q,k,h,hk⟩ := Telescope.build j hm
  have hq := Telescope.trivialColimit (Functor.whiskerLeft reindex q) (fun n => h.2 n.down)
  have w : limitMap k ≫ limitMap q = limitMap j := by
    apply colimit.hom_ext
    intro i
    unfold limitMap
    rw [← Category.assoc,ι_colimMap,Category.assoc,ι_colimMap,ι_colimMap,← hk]
    exact (Category.assoc _ _ _).symm
  refine ⟨T,q,k,h,hk,hq,w,?_,?_⟩
  · intro X s
    have := hq (initial.to X) (inferInstanceAs (Mono _))
    have H : CommSq (initial.to _) (initial.to X) (limitMap q) s :=
      ⟨initialIsInitial.hom_ext _ _⟩
    exact ⟨H.lift,H.fac_right⟩
  intro X s
  have onto := Telescope.projectOnto hq w s
  let d := Function.surjInv onto
  have hd : ∀ l, projectLift w (d l) = l := Function.surjInv_eq onto
  let f := Quot.map (projectLift (s := s) w) (fun a b => (Telescope.connects_iff hq w a b).mp)
  let g := Quot.map (ra := Connects) (rb := Connects) d (by
    intro a b h
    rwa [Telescope.connects_iff hq w,hd,hd])
  refine ⟨⟨f,g,?_,?_⟩,fun _ => rfl⟩
  · intro z
    induction z using Quot.inductionOn with
    | h a =>
      apply Quot.sound
      rw [Telescope.connects_iff hq w,hd]
      let b := projectLift w a
      exact ⟨b.res (fst _ _),by simp [Lift.res,b],by simp [Lift.res,b],
        by simp [Lift.res,b,← comp_whiskerRight_assoc],
        by simp [Lift.res,b,← comp_whiskerRight_assoc]⟩
  · intro z
    induction z using Quot.inductionOn with
    | h a => exact congrArg (Quot.mk _) (hd a)
namespace Cylinder
variable {A B X Y C T : Base} {p : X ⟶ A} {q : Y ⟶ B} {r : C ⟶ A} {s : T ⟶ B}
    {a : Double p ⟶ C} {b : Double q ⟶ T} {u : A ⟶ B} {f : X ⟶ Y}

lemma onVertex (h : Fibrewise u p q f) (x : Δ[0] ⟶ A) :
    ∃ v : Double (pullback.fst x p) ⟶ Double (pullback.fst (x ≫ u) q), GoodMap v ∧
      v ≫ mapOver (IsPullback.of_hasPullback (x ≫ u) q).w =
        mapOver (IsPullback.of_hasPullback x p).w ≫ mapOver h.choose.symm := by
  obtain ⟨w,t⟩ := h
  let d := pullback.lift (f := x ≫ u) (g := q) (pullback.fst x p) (pullback.snd x p ≫ f)
    (by rw [Category.assoc,w,pullback.condition_assoc])
  have H : GoodMap d := goodEquiv (t x)
  have e : pullback.fst x p ≫ 𝟙 _ = d ≫ pullback.fst (x ≫ u) q := by
    rw [Category.comp_id]; exact (pullback.lift_fst _ _ _).symm
  refine ⟨mapOver e,goodMapOver e H (goodIso (Iso.refl _)),?_⟩
  apply Cylinder.hom_ext
  · rw [← Category.assoc,south_map,Category.id_comp,south_map,← Category.assoc (south _),south_map,
      Category.assoc x (south _),south_map,Category.assoc]
  · rw [← Category.assoc,belt_map,Category.assoc,belt_map,← Category.assoc (belt _),
      belt_map,Category.assoc (_ ▷ Δ[1]),belt_map,← Category.assoc,← comp_whiskerRight]
    dsimp [d]
    rw [pullback.lift_snd,comp_whiskerRight,Category.assoc]
  · rw [← Category.assoc,north_map,Category.id_comp,north_map,← Category.assoc (north _),north_map,
      Category.assoc x (north _),north_map,Category.assoc]

theorem comparisonAction : ComparisonAction := by
  intro A B X Y C T p q r s a b u f hp hr hs ha hb h
  have e : (mapOver h.choose.symm ≫ b) ≫ s = projection p ≫ u := by
    rw [Category.assoc,hb.choose,mapOver_proj]
  let d := pullback.lift _ _ e.symm
  have hd : Realized (projection p) (pullback.fst u s) d := by
    refine ⟨pullback.lift_fst _ _ _,fun x => ?_⟩
    apply Suspension.test e (baseChange (IsPullback.of_hasPullback x p))
      (IsPullback.of_hasPullback (x ≫ u) s)
    intro l hl
    obtain ⟨v,hv,hk⟩ := onVertex h x
    let R := baseChange (IsPullback.of_hasPullback (x ≫ u) q)
    have el : l = (v ≫ R.isoPullback.hom) ≫ fibreMap hb.choose (x ≫ u) := by
      apply pullback.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [hl,Category.assoc,Category.assoc,fibreMap,pullback.lift_snd,R.isoPullback_hom_snd_assoc,
          ← Category.assoc v,hk,Category.assoc]
    rw [el]
    exact goodComp (goodComp hv (goodIso R.isoPullback)) (hb.choose_spec _)
  obtain ⟨v,w,hv,hw,h₁,h₂,L⟩ := choices p _ _ a d hp hr
    (fibPull (IsPullback.of_hasPullback u s) hs) ha hd
  refine ⟨v ≫ pullback.snd _ _,?_,?_⟩
  · have he : (v ≫ pullback.snd u s) ≫ s = r ≫ u := by
      rw [Category.assoc,← pullback.condition,← Category.assoc,hv]
    apply FamilyExtension.fibrewiseOfInverse he w hw
    · have k : pullback.lift r (v ≫ pullback.snd u s) he.symm = v := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst,hv]
        · rw [pullback.lift_snd]
      rw [k]; exact h₁
    · obtain ⟨H,x,y,z⟩ := h₂
      refine ⟨H ≫ pullback.snd _ _,?_,?_,?_⟩
      · rw [← Category.assoc,x,Category.assoc]
      · rw [← Category.assoc,y,Category.id_comp]
      · rw [Category.assoc,← pullback.condition,← Category.assoc,z,Category.assoc]
  · obtain ⟨H,x,y,z⟩ := L
    refine ⟨H ≫ pullback.snd _ _,?_,?_,?_⟩
    · rw [← Category.assoc,x,Category.assoc]
    · rw [← Category.assoc,y]; exact pullback.lift_snd _ _ _
    · rw [Category.assoc,← pullback.condition,← Category.assoc,z,Category.assoc]
end Cylinder
namespace Suspension
open scoped ContinuousMap unitInterval

lemma represent {r : Rank} {E A B : Base} {π : E ⟶ Ordered.BG r} {p : A ⟶ B}
    (hπ : Universal π) (hp : Fibration p)
    (h : ∀ x : Δ[0] ⟶ B, SameType (pullback x p) (Sphere r)) :
    ∃ (f : B ⟶ Ordered.BG r) (j : A ⟶ E), Fibrewise f p π j := by
  have ht : HasSphereFibres r p := by
    intro x
    obtain ⟨u,v,a,b⟩ := h x
    obtain ⟨g,c,d⟩ := SphereComparison.evaluation r
    let e : (↥|Sphere r|) ≃ₕ SphereSpec.BallBoundary r :=
      ⟨(sSetTopAdj.counit.app (TopCat.of (SphereSpec.BallBoundary r))).hom,g,c,d⟩
    exact ⟨(Reduction.goodEquivalence (goodEquiv (f := u) ⟨v,a,b⟩)).trans e⟩
  obtain ⟨M,q,a,f,j,hq,_,ha,P⟩ := Reduction.classifyRealized π hπ p hp ht
  have w : (a ≫ j) ≫ π = p ≫ f := by rw [Category.assoc,← P.w,← Category.assoc,ha.choose]
  refine ⟨f,a ≫ j,w,fun x => ?_⟩
  let R := (IsPullback.of_hasPullback x q).paste_vert P
  have e : pullback.lift (f := x ≫ f) (g := π) (pullback.fst x p) (pullback.snd x p ≫ a ≫ j)
      (by rw [Category.assoc,Category.assoc,← P.w,← Category.assoc a,ha.choose,pullback.condition_assoc]) =
        fibreMap ha.choose x ≫ R.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst,Category.assoc,R.isoPullback_hom_fst,fibreMap,pullback.lift_fst]
    · rw [pullback.lift_snd,Category.assoc,R.isoPullback_hom_snd,fibreMap,pullback.lift_snd_assoc,
        Category.assoc]
  have := kanAt hp x
  have := kanAt hπ.1 (x ≫ f)
  rw [e]
  exact equivOfGood (goodComp (ha.choose_spec x) (goodIso R.isoPullback))

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 90000 in
theorem onBase : OnBase := by
  intro B X Y p q S n hp hq
  have H := comparison S n hp.2
  obtain ⟨c,hc,l,k,m⟩ := H
  let η := sSetTopAdj.unit.app B
  let P := IsPullback.of_hasPullback η (TopCat.toSSet.map p)
  let R := IsPullback.of_hasPullback (𝟙 (TopCat.toSSet.obj |B|)) (TopCat.toSSet.map q)
  have e : SphereSpec.proj q ≫ η ≫ 𝟙 _ = SphereSpec.ev q ≫ TopCat.toSSet.map q := by
    rw [Category.comp_id]; exact pullback.condition (f := η) (g := TopCat.toSSet.map q)
  let g := pullback.lift (SphereSpec.proj q ≫ η) (SphereSpec.ev q) (f := 𝟙 _)
    (g := TopCat.toSSet.map q) (by rw [Category.assoc]; exact e)
  have Q : IsPullback (SphereSpec.proj q) g η (pullback.fst (𝟙 _) (TopCat.toSSet.map q)) := by
    apply IsPullback.of_bot _ _ R
    · rw [show g ≫ _ = SphereSpec.ev q from pullback.lift_snd _ _ _,Category.comp_id]
      exact IsPullback.of_hasPullback η (TopCat.toSSet.map q)
    · exact (pullback.lift_fst _ _ _).symm
  have hf := fibPull R (SphereComparison.singularFibration hq)
  obtain ⟨hF,a,⟨ha,hg⟩,_⟩ := pullReplacement P Q c hf hc
  have he : a ≫ SphereSpec.ev q = mapOver P.w ≫ c ≫ pullback.snd _ _ := by
    rw [← Category.assoc,← hg,Category.assoc]
    exact congrArg (a ≫ ·) (pullback.lift_snd _ _ _).symm
  have H₀ := SphereComparison.horns B X p hp.1
  refine ⟨hF,a,ha,?_,?_,?_,?_⟩
  · rw [he,← Category.assoc,south_map,Category.assoc,l]
  · rw [he,← Category.assoc,north_map,Category.assoc,k]
  · intro x
    rw [he,← Category.assoc,belt_map,Category.assoc,pre,TopCat.comp_app,m]
    have j := ConcreteCategory.congr_hom (JointFoundations.FND08.prismHomeomorphism.2 (SphereSpec.ev p)) x
    unfold adj
    rw [Adjunction.homEquiv_counit]
    exact congrArg (fun z : (↥|TopCat.toSSet.obj X| × ULift.{1} unitInterval) =>
      S.band (sSetTopAdj.counit.app X z.1,z.2.down)) j
  · intro t E π H
    refine ⟨represent (H.1 n) H₀ (SphereComparison.fibres _ B X p hp),?_⟩
    intro f j h b hb
    exact comparisonAction H₀ hF
      (fibPull (IsPullback.of_hasPullback (t n) (π (n+1))) (H.1 _).1) ha hb h
end Suspension

namespace Cylinder
lemma paramPull {A X : Base} (p : X ⟶ A) (L : Base) :
    IsPullback (p ▷ L) (fst _ _) (fst _ _) p := by
  refine IsPullback.mk' (whiskerRight_fst p L) ?_ ?_
  · intro T f g h e
    apply CartesianMonoidalCategory.hom_ext
    · exact e
    · simpa only [Category.assoc,whiskerRight_snd] using congrArg (· ≫ snd _ _) h
  · intro T f g h
    refine ⟨CartesianMonoidalCategory.lift g (f ≫ snd _ _),?_,lift_fst _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,whiskerRight_fst,lift_fst_assoc,h]
    · rw [Category.assoc,whiskerRight_snd,lift_snd]

theorem parameterComparison : ParameterComparison := by
  intro A B X Y C T L p q r s a b u f hp hr hs ha hb h
  obtain ⟨hr',c,⟨hc,k⟩,_⟩ := pullReplacement (paramPull p L) (paramPull r L) a hr ha
  obtain ⟨v,hv,l⟩ := comparisonAction (fibPull (paramPull p L) hp) hr' hs hc hb h
  exact ⟨c,v,hc,k,hv,l⟩
end Cylinder

lemma kanLimit {I : Type 1} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (G : I ⥤ Base) (hk : ∀ n, KanComplex (G.obj n)) : KanComplex (colimit G) := by
  apply (isFibrant_iff _).2
  constructor
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hf
  simp only [SSet.modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hf
  obtain ⟨n,⟨i⟩⟩ := hf
  constructor
  intro a b sq
  obtain ⟨m,v,rfl⟩ := factor (A := G) a
  have := hk m
  obtain ⟨φ,e⟩ := KanComplex.hornFilling v
  exact CommSq.HasLift.mk' {
    l := φ ≫ colimit.ι G m
    fac_left := by rw [← Category.assoc,← e]
    fac_right := terminalIsTerminal.hom_ext _ _ }

theorem stableReduction : StableReduction := by
  obtain ⟨U,hu⟩ := TOP05.Grassmann.stable.{0}.1 ℝ
  obtain ⟨E,π,t,h⟩ := stableSpace
  obtain ⟨j,hj⟩ := UnitSphere.classifyingMap h U hu
  obtain ⟨T,q,k,ht,hk,hq,w,hs,he⟩ := telescopeClasses j (stageConditions.1 U)
  refine ⟨U,E,π,t,j,T,q,k,hu,h,hj,?_,?_,ht,hk,hq,?_,w,?_⟩
  · exact kanLimit _ (fun i => JointFoundations.FND08.singularKan (PlaneSpace i.down))
  · exact kanLimit _ (fun i => stageConditions.2 t i.down)
  · intro n Y b l
    exact ReductionOrientation.lift n (h.1 (n+1)) l
  · intro X hX s
    exact ⟨hs s,he,towerClasses U t j s⟩
end IndexGeometry.TOP08.Stable

open scoped Simplicial unitInterval ContinuousMap
namespace IndexGeometry.TOP08.Stable.Suspension
open Ordered

open JointTopology.Bundles in
theorem bundleConditions : BundleConditions := by
  intro B hB Y F P
  let := SphereComparison.realization_compact B
  let := SphereComparison.realization_T2 B
  choose c hc hx using P.covers
  have hP : NumerableBundle P := by
    refine ⟨↥|B|,fun x => (c x).baseSet,paracompactNumerable _
      (fun x => (c x).isOpen_baseSet) (fun x => ⟨x,hx x⟩),fun x => ?_⟩
    exact ⟨P.index x,c x,rfl,P.constant_index _ _ (hc x)⟩
  let q : Y ⟶ |B| := TopCat.ofHom ⟨P.proj,P.continuous_proj⟩
  have hq : SphereSpec.HLP q := by
    intro X _ a h e
    obtain ⟨k,hk,he,_⟩ := (JointTopology.Covering.ordinary.{1,1} P hP).2.1 X
      ⟨fun z => h z.swap,h.continuous.comp continuous_swap⟩ a e
    exact ⟨⟨fun z => k z.swap,k.continuous.comp continuous_swap⟩,hk,fun z => he z.swap⟩
  refine ⟨hq,fun r h => ⟨hq,fun x => ?_⟩⟩
  obtain ⟨e⟩ := h
  have i := JointTopology.LerayHirsch.fibreHomeo (X := |B|) (Y := Y) (F := F) P (c x) ⟨x,hx x⟩
  exact ⟨i.symm.toHomotopyEquiv.trans e⟩
end IndexGeometry.TOP08.Stable.Suspension
