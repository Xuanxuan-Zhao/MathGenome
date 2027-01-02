import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesFiltration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Telescope

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesFiltration
open JamesFiltrationSpec JamesSplittingSpec TriangleSpec TelescopeSpec IndexGeometry.TOP05.Sequential
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable [p : Preadditive CatSp]

section
variable (F : J.{0} ⥤ CatSp) (B : ℕ → CatSp)
abbrev X (n : ℕ) := F.obj ⟨n⟩
abbrev inc (n : ℕ) : X F n ⟶ X F (n+1) := F.map (step ⟨n⟩)
abbrev trans {n N : ℕ} (h : n ≤ N) : X F n ⟶ X F N :=
  F.map (homOfLE (show (⟨n⟩ : J.{0}) ≤ ⟨N⟩ from h))

variable (Q : ∀ n, X F (n+1) ⟶ B n)
def Split : Prop :=
  ∀ n (b : X F (n+1) ⟶ X F n), inc F n ≫ b = 𝟙 _ →
    ∃ s, s ≫ Q n = 𝟙 _ ∧ s ≫ b = 0 ∧ b ≫ inc F n + Q n ≫ s = 𝟙 _

/-- Correct the old retraction on the new summand using the extended projection. -/
lemma retracts (hz : 𝟙 (X F 0) = 0) (hs : Split F B Q)
    (ext : ∀ n N (h : n+1 ≤ N), ∃ q : X F N ⟶ B n, trans F h ≫ q = Q n)
    (n N : ℕ) (h : n ≤ N) : ∃ r, trans F h ≫ r = 𝟙 _ := by
  induction n generalizing N with
  | zero => exact ⟨0,comp_zero.trans hz.symm⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih (n+1) (Nat.le_succ n)
    change inc F n ≫ b = 𝟙 _ at hb
    obtain ⟨s,hq,hsb,decomp⟩ := hs n b hb
    obtain ⟨q,eq⟩ := ext n N h
    obtain ⟨r,hr⟩ := ih N (Nat.le_succ n |>.trans h)
    have e : inc F n ≫ trans F h ≫ r = 𝟙 _ := by
      rw [← Category.assoc,inc,trans,← F.map_comp]
      exact hr
    have er := congrArg (· ≫ trans F h ≫ r) decomp
    rw [Preadditive.add_comp,Category.assoc,Category.assoc,e,Category.comp_id,
      Category.id_comp] at er
    refine ⟨(r - q ≫ s ≫ trans F h ≫ r) ≫ inc F n + q ≫ s,?_⟩
    rw [Preadditive.comp_add,← Category.assoc,Preadditive.comp_sub,
      ← Category.assoc (trans F h) q,eq,← Category.assoc (trans F h) q,eq,
      ← (eq_sub_iff_add_eq.mpr er)]
    exact decomp

variable (c : Cocone F)
abbrev leg (n : ℕ) := c.ι.app ⟨n⟩

/-- Split transitions make the Milnor difference surjective on desuspended coefficients. -/
lemma universal (hc : Tel F c)
    (b : ∀ n, X F (n+1) ⟶ X F n) (hb : ∀ n, inc F n ≫ b n = 𝟙 _)
    (Z : CatSp) (a : ∀ n, X F n ⟶ Z) (ha : ∀ n, inc F n ≫ a (n+1) = a n) :
    ∃! f : c.pt ⟶ Z, ∀ n, leg F c n ≫ f = a n := by
  obtain ⟨T,ht,_⟩ := Triangles.suspensionEquivalence.{0}
  let E := T.inverse.obj Z
  let v : Z ≅ T.functor.obj E := (T.counitIso.app Z).symm
  obtain ⟨l,_,ex,sur,lim⟩ := Telescope.milnor T ht F c hc E
  have sd := lim (by
    rintro ⟨n⟩ x
    exact ⟨b n ≫ x,(Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ x) (hb n)).trans (Category.id_comp x))⟩)
  have inj : Function.Injective (TelescopeSpec.restrict F c (T.functor.obj E)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨z,rfl⟩ := (ex y).mp hy
    obtain ⟨w,rfl⟩ := QuotientAddGroup.mk_surjective z
    have hw : (QuotientAddGroup.mk w : _ ⧸ (delta F E).range) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (sd w)
    rw [hw,map_zero]
  let t : (delta F (T.functor.obj E)).ker := ⟨fun i => a i.down ≫ v.hom,by
    apply AddMonoidHom.mem_ker.mpr
    funext i
    apply sub_eq_zero.mpr
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v.hom) (ha i.down))).symm⟩
  obtain ⟨f,hf⟩ := sur t
  refine ⟨f ≫ v.inv,?_,?_⟩
  · intro n
    have e : leg F c n ≫ f = a n ≫ v.hom :=
      congrFun (congrArg Subtype.val hf) ⟨n⟩
    rw [← Category.assoc,e,Category.assoc,v.hom_inv_id,Category.comp_id]
  · intro g hg
    apply (cancel_mono v.hom).mp
    rw [Category.assoc,v.inv_hom_id,Category.comp_id]
    apply inj
    rw [hf]
    apply Subtype.ext
    funext i
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v.hom) (hg i.down))

/-- The sections into successive stages give coproduct injections into the telescope. -/
lemma coproduct (hc : Tel F c) (hz : 𝟙 (X F 0) = 0) (hs : Split F B Q)
    (ext : ∀ n N (h : n+1 ≤ N), ∃ q : X F N ⟶ B n, trans F h ≫ q = Q n) :
    ∃ a : ∀ n, B n ⟶ c.pt, Nonempty (IsColimit (Cofan.mk _ a)) := by
  have ret (n) : ∃ b, inc F n ≫ b = 𝟙 _ :=
    retracts F B Q hz hs ext n (n+1) (Nat.le_succ n)
  choose b hb using ret
  choose s sq sb dec using fun n => hs n (b n) (hb n)
  have iq (n) : inc F n ≫ Q n = 0 := by
    have e := congrArg (fun z => inc F n ≫ z ≫ Q n) (dec n)
    rw [Preadditive.add_comp,Preadditive.comp_add,Category.assoc (b n),← Category.assoc (inc F n) (b n),
      Category.assoc (Q n),sq,Category.comp_id,Category.id_comp] at e
    rw [hb,Category.id_comp] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  let u := fun n => s n ≫ leg F c (n+1)
  have desc (t : Cofan B) : ∃! f : c.pt ⟶ t.pt, ∀ n, u n ≫ f = t.inj n := by
    let a : ∀ n, X F n ⟶ t.pt := Nat.rec (motive := fun n => X F n ⟶ t.pt) 0
      (fun n x => b n ≫ x + Q n ≫ t.inj n)
    have ha (n) : inc F n ≫ a (n+1) = a n := by
      change inc F n ≫ (b n ≫ a n + Q n ≫ t.inj n) = _
      rw [Preadditive.comp_add,← Category.assoc,hb,← Category.assoc,iq,
        Category.id_comp,zero_comp,add_zero]
    obtain ⟨f,hf,uniq⟩ := universal F c hc b hb t.pt a ha
    refine ⟨f,?_,?_⟩
    · intro n
      unfold u
      rw [Category.assoc,hf]
      change s n ≫ (b n ≫ a n + Q n ≫ t.inj n) = _
      rw [Preadditive.comp_add,← Category.assoc,sb,← Category.assoc,sq,
        zero_comp,zero_add,Category.id_comp]
    · intro g hg
      apply uniq g
      intro n
      induction n with
      | zero =>
        exact (Category.id_comp _).symm.trans ((congrArg (· ≫ leg F c 0 ≫ g) hz).trans zero_comp)
      | succ n ih =>
        have w : inc F n ≫ leg F c (n+1) = leg F c n := c.w (step ⟨n⟩)
        have e := congrArg (· ≫ leg F c (n+1) ≫ g) (dec n).symm
        rw [Category.id_comp,Preadditive.add_comp,Category.assoc,← Category.assoc (inc F n),
          w,ih,Category.assoc (Q n),← Category.assoc (s n)] at e
        exact e.trans (congrArg (fun z => b n ≫ a n + Q n ≫ z) (hg n))
  exact ⟨u,⟨Cofan.IsColimit.mk _ (fun t => (desc t).choose)
    (fun t => (desc t).choose_spec.1) (fun t m hm => (desc t).choose_spec.2 m hm)⟩⟩
end

abbrev down : J.{0} ⥤ ℕ :=
  (show Monotone (ULift.down : J.{0} → ℕ) from fun _ _ h => h).functor

open JointGeometry.StableExact.Biproducts in
lemma point (A : Obj) (h : Subsingleton A.val) : 𝟙 (stage A) = 0 := by
  let Y := suspensionSpectrumOf A
  have e : 𝟙 Y = constantConvenientMap Y Y := by
    apply ObjectProperty.hom_ext
    apply Triangles.free_ext (X := A.val)
    intro x
    exact h.elim x A.val.point
  exact (L.map_id Y).symm.trans ((congrArg (fun f : Y ⟶ Y => L.map f) e).trans
    (localizationMap_constant Y Y))

omit p in
theorem result : JamesFiltrationSpec.result := by
  intro p A B U i j Q _ emb compat h0 cover closed _ split extend
  let D := down ⋙ diagram A i
  have ds (k : J.{0}) : D.map (step k) = arrow (A k.down) (A (k.down+1)) (i k.down) :=
    Functor.ofSequence_map_homOfLE_succ
      (X := fun n => suspensionSpectrumOf (A n))
      (fun n => arrow (A n) (A (n+1)) (i n)) k.down
  let g : ∀ k, D.obj k ⟶ suspensionSpectrumOf U :=
    fun k => arrow (A k.down) U (j k.down)
  have comm (k : J.{0}) : D.map (step k) ≫ g (next k) = g k := by
    rw [ds]
    apply ObjectProperty.hom_ext
    apply Triangles.free_ext (X := (A k.down).val)
    exact compat k.down
  let c : Cocone D := {
    pt := suspensionSpectrumOf U
    ι := {
      app := g
      naturality := by
        intro k l f
        apply Telescope.natural (F := D) (G := (Functor.const _).obj (suspensionSpectrumOf U)) g _ f
        intro m
        exact (comm m).trans (Category.comp_id _).symm } }
  -- cwUnions takes only the closed embeddings, coverage and final topology.
  -- Telescope.levels propagates these to every suspension for compact tests.
  have hc : Tel (D ⋙ L) (L.mapCocone c) := by
    apply Telescope.cwUnions D c (fun k => ⟨A k.down,rfl⟩) ⟨U,rfl⟩
      (fun k => emb k.down)
    · intro x
      obtain ⟨n,h⟩ := cover x
      exact ⟨⟨n⟩,h⟩
    · exact fun s h => closed s fun n => h ⟨n⟩
  apply coproduct (D ⋙ L) (fun n => stage (B n)) Q (L.mapCocone c) hc (point _ h0) _ extend
  intro n b hb
  have e : inc (D ⋙ L) n = L.map (arrow (A n) (A (n+1)) (i n)) :=
    congrArg (fun f => L.map f) (ds ⟨n⟩)
  rw [e] at hb ⊢
  exact split n b hb

end IndexGeometry.TOP05.JamesFiltration
