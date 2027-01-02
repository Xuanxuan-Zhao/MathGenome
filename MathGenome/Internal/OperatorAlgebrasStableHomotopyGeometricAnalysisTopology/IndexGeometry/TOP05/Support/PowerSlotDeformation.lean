import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PowerSlotDeformation
import Mathlib.Topology.UrysohnsLemma
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open JointGeometry.Spectra.Specs
open Topology TopologicalSpace
open scoped unitInterval ComplexConjugate
namespace IndexGeometry.TOP05.PowerSlot
open PowerSpec
open private continuous_to_kification continuous_from_kification_id
  compactlyGenerated_kification compactlyGenerated_interval_prod from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
variable {X Y : BasedSpace.{0}}

theorem fiber_relabel (g : X → Y) (hg : g X.point = Y.point) (a : Raw X) (y : Y) :
    fiber (relabel (Y := Y) g a) y =
      ⨆ x : X, ⨆ (_ : g x = y ∧ y ≠ Y.point), fiber a x := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun x => iSup_le fun h =>
    Submodule.span_le.mpr ?_)
  · rintro v ⟨i, hy, hi, rfl⟩
    have hx : a.2.2.label i ≠ X.point := by
      intro e
      exact hy ((show g (a.2.2.label i) = y from hi).symm.trans ((congrArg g e).trans hg))
    exact (le_iSup₂ (f := fun x (_ : g x = y ∧ y ≠ Y.point) => fiber a x)
      (a.2.2.label i) ⟨hi, hy⟩) (Submodule.subset_span ⟨i,hx,rfl,rfl⟩)
  · rintro v ⟨i, _, hi, rfl⟩
    exact Submodule.subset_span ⟨i,h.2,(congrArg g hi).trans h.1,rfl⟩

def map (g : X → Y) (hg : g X.point = Y.point) : Config X → Config Y :=
  Quotient.lift (fun a => proj Y (relabel (Y := Y) g a)) (by
    intro a b h
    apply Quotient.sound
    change fiber _ = fiber _
    funext y
    rw [fiber_relabel g hg, fiber_relabel g hg, show fiber a = fiber b from h])

private abbrev stageTop (X : BasedSpace.{0}) (k N : ℕ) :=
  TopologicalSpace.induced (fun a : Stage X k N => (a.label, a.frame)) inferInstance

private theorem intoStage {A : Type*} {B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [UCompactlyGeneratedSpace.{0} A] (f : A → B) (hf : Continuous f) :
    Continuous[inferInstance, compactlyGenerated.{0} B] f := by
  refine @continuous_from_uCompactlyGeneratedSpace.{0} A B _ (compactlyGenerated.{0} B) _ f ?_
  intro K a
  exact continuous_to_kification (K := K) ⟨f ∘ a,hf.comp a.continuous⟩

open private compactlyGenerated_prod_compact from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

theorem continuous_family {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (g : K → X → Y)
    (hg : Continuous (fun p : K × X => g p.1 p.2)) (hb : ∀ t, g t X.point = Y.point) :
    Continuous (fun p : K × Config X => map (g p.1) (hb p.1) p.2) := by
  apply (isQuotientMap_quotient_mk' (s := Setoid.ker (@fiber X))).continuous_lift_prod_right
  suffices h : Continuous (fun p : K × Raw X => relabel (Y := Y) (g p.1) p.2) from
    continuous_quotient_mk'.comp h
  apply (Homeomorph.prodComm _ _).isQuotientMap.continuous_iff.mpr
  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro k

  apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma
  intro N
  apply (Homeomorph.prodComm _ _).isQuotientMap.continuous_iff.mpr
  let F : K × Stage X k N → Stage Y k N := fun p => ⟨g p.1 ∘ p.2.label,p.2.frame⟩
  have h : Continuous F := by
    have : UCompactlyGeneratedSpace.{0} (Stage X k N) :=
      @compactlyGenerated_kification.{0} _ (stageTop X k N)
    have : UCompactlyGeneratedSpace.{0} (K × Stage X k N) := by
      have : UCompactlyGeneratedSpace.{0} (Stage X k N × ULift.{0} K) :=
        compactlyGenerated_prod_compact _
      let e : Stage X k N × ULift.{0} K ≃ₜ K × Stage X k N :=
        (Homeomorph.prodCongr (Homeomorph.refl _) Homeomorph.ulift).trans (Homeomorph.prodComm _ _)
      exact uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced
    have ht : Continuous (fun a : Stage X k N => (a.label,a.frame)) :=
      @Continuous.comp _ _ _ _ (stageTop X k N) _ _ _ continuous_induced_dom
        (@continuous_from_kification_id _ (stageTop X k N))
    have hf : Continuous[inferInstance,stageTop Y k N] F := by
      apply continuous_induced_rng.mpr
      exact (continuous_pi fun i => hg.comp (continuous_fst.prodMk
        (((continuous_apply i).comp ht.fst).comp continuous_snd))).prodMk (ht.snd.comp continuous_snd)
    exact @intoStage _ _ _ (stageTop Y k N) _ F hf
  exact continuous_sigmaMk.comp (continuous_sigmaMk.comp h)
theorem label_cont {k n : ℕ} : Continuous (fun a : Stage X k n => a.label) :=
  (@Continuous.comp _ _ _ _ (stageTop X k n) _ _ _ continuous_induced_dom
      (@continuous_from_kification_id _ (stageTop X k n))).fst

local instance stageCG {k n : ℕ} : UCompactlyGeneratedSpace.{0} (Stage X k n) :=
  @compactlyGenerated_kification.{0} _ (stageTop X k n)

local instance rawCG : UCompactlyGeneratedSpace.{0} (Raw X) := by unfold Raw; infer_instance

theorem hausdorff {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    (h : ∀ x y : A, (∀ f : C(A,B), f x = f y) → x = y) : T2Space A := by
  refine (t2Space_iff A).mpr ?_
  intro x y hne
  obtain ⟨f,hf⟩ := not_forall.mp (mt (h x y) hne)
  obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation hf
  exact ⟨_,_,hu.preimage f.continuous,hv.preimage f.continuous,hx,hy,hd.preimage f⟩

theorem collapsed {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    {r : A → A → Prop} {s : Set A} (hs : IsClosed s)
    (hr : ∀ a b, r a b → a ∈ s ∧ b ∈ s)
    (he : ∀ a ∈ s, ∀ b ∈ s, Quot.mk r a = Quot.mk r b) : T2Space (Quot r) := by
  have aux (a b : A) (h : ∀ f : C(Quot r,ℝ), f (Quot.mk r a) = f (Quot.mk r b))
      (hne : Quot.mk r a ≠ Quot.mk r b) : a ∈ s := by
    by_contra ha
    have hab : a ≠ b := fun e => hne (congrArg _ e)
    obtain ⟨f,hf,hg,_⟩ := exists_continuous_zero_one_of_isClosed
      (hs.union (isClosed_singleton (x := b))) (isClosed_singleton (x := a)) (by simp [ha,hab])
    let F : C(Quot r,ℝ) := ⟨Quot.lift f (fun x y e =>
      (hf (Or.inl (hr x y e).1)).trans (hf (Or.inl (hr x y e).2)).symm),
      continuous_quot_lift _ f.continuous⟩
    exact one_ne_zero ((hg (Set.mem_singleton a)).symm.trans
      ((h F).trans (hf (Or.inr (Set.mem_singleton b)))))
  apply hausdorff (B := ℝ)
  intro x y
  induction x using Quot.inductionOn with | _ a =>
    induction y using Quot.inductionOn with | _ b =>
      intro h
      by_contra e
      exact e (he a (aux a b h e) b (aux b a (fun f => (h f).symm) (Ne.symm e)))

structure Collar (B : BasedSpace.{0}) where
  u : C(B,I)
  H : C(I × B,B)
  zero : u B.point = 0
  start : ∀ x, H (0,x) = x
  fixed : ∀ t, H (t,B.point) = B.point
  hit : ∀ t x, u x ≤ t → u x < 1 → H (t,x) = B.point

def radius : C(I,I) :=
  ⟨fun x => Set.projIcc 0 1 zero_le_one (min (4*x.val) (4*(1-x.val))),
   continuous_projIcc.comp (by fun_prop)⟩
def stretch : C(I × I,I) :=
  ⟨fun p => Set.projIcc 0 1 zero_le_one
    (p.2.val + p.1.val * (2*p.2.val-1)/2), continuous_projIcc.comp (by fun_prop)⟩

lemma stretch_hit (t x : I) (h : radius x ≤ t) (l : radius x < 1) :
    stretch (t,x) = 0 ∨ stretch (t,x) = 1 := by
  let z := min (4*x.val) (4*(1-x.val))
  have hz : z < 1 := by
    by_contra! e
    exact l.ne (Set.projIcc_of_right_le zero_le_one e)
  have hp : 0 ≤ z := le_min (by linarith [x.property.1]) (by linarith [x.property.2])
  have ht : z ≤ t.val := by
    change Set.projIcc 0 1 zero_le_one z ≤ t at h
    rw [Set.projIcc_of_mem _ ⟨hp,hz.le⟩] at h
    exact h
  unfold z at hz ht
  rcases le_total (4*x.val) (4*(1-x.val)) with e|e
  · rw [min_eq_left e] at hz ht
    left
    apply Set.projIcc_of_le_left (zero_le_one : (0:ℝ) ≤ 1)
    change x.val + t.val * (2*x.val-1)/2 ≤ 0
    nlinarith [t.property.1]
  · rw [min_eq_right e] at hz ht
    right
    apply Set.projIcc_of_right_le (zero_le_one : (0:ℝ) ≤ 1)
    change 1 ≤ x.val + t.val * (2*x.val-1)/2
    nlinarith [t.property.1]

lemma radius_end (x : I) (h : x = 0 ∨ x = 1) : radius x = 0 := by
  apply Set.projIcc_of_le_left (zero_le_one : (0:ℝ) ≤ 1)
  rcases h with rfl|rfl <;> norm_num

def suspendCollar (c : Collar X) : Collar (suspension X) := by
  let s := fun p : I × X => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point
  let u : C(I × X,I) := ⟨fun p => min (radius p.1) (c.u p.2), by fun_prop⟩
  have hu (p) (h : s p) : u p = 0 := by
    change min _ _ = _
    rcases h with e|e|e
    · rw [radius_end _ (.inl e)]; exact min_eq_left (c.u p.2).property.1
    · rw [radius_end _ (.inr e)]; exact min_eq_left (c.u p.2).property.1
    · rw [e,c.zero]; exact min_eq_right (radius p.1).property.1
  let H : C(I × I × X,suspension X) :=
    ⟨fun p => suspMk X (stretch (p.1,p.2.1)) (c.H (p.1,p.2.2)),
      (continuous_suspMk X).comp (show Continuous (fun p : I × I × X =>
        (stretch (p.1,p.2.1),c.H (p.1,p.2.2))) by fun_prop)⟩
  have hh (t : I) (p) (h : s p) : H (t,p) = (suspension X).point := by
    change suspMk X (stretch (t,p.1)) (c.H (t,p.2)) = _
    apply suspMk_eq_point
    rcases h with e|e|e
    · exact (stretch_hit t _ (by rw [radius_end _ (.inl e)]; exact t.property.1)
        (by rw [radius_end _ (.inl e)]; exact zero_lt_one)).imp_right Or.inl
    · exact (stretch_hit t _ (by rw [radius_end _ (.inr e)]; exact t.property.1)
        (by rw [radius_end _ (.inr e)]; exact zero_lt_one)).imp_right Or.inl
    · exact .inr (.inr (e ▸ c.fixed t))
  refine ⟨⟨Quot.lift u (fun a b e => (hu a e.1).trans (hu b e.2).symm),
    continuous_quot_lift _ u.continuous⟩,liftInterval H (fun t a b e =>
      (hh t a e.1).trans (hh t b e.2).symm),hu _ (.inl rfl),?_,
      fun t => hh t _ (.inl rfl),?_⟩
  · intro x
    refine Quot.inductionOn x ?_
    rintro ⟨a,b⟩
    change suspMk X (stretch (0,a)) (c.H (0,b)) = suspMk X a b
    rw [c.start]
    have : stretch (0,a) = a := by
      change Set.projIcc 0 1 zero_le_one (a.val + (0:I).val * (2*a.val-1)/2) = a
      simp only [show (0:I).val = (0:ℝ) from rfl, zero_mul,zero_div,add_zero]
      exact Set.projIcc_of_mem _ a.property
    rw [this]
  · intro t x
    refine Quot.inductionOn x ?_
    rintro ⟨a,b⟩
    change min (radius a) (c.u b) ≤ t → min (radius a) (c.u b) < 1 →
      suspMk X (stretch (t,a)) (c.H (t,b)) = _
    intro h l
    apply suspMk_eq_point
    rcases le_total (radius a) (c.u b) with e|e
    · rw [min_eq_left e] at h l
      exact (stretch_hit t a h l).imp_right Or.inl
    · rw [min_eq_right e] at h l
      exact .inr (.inr (c.hit t b h l))

theorem spheres (d : ℕ) : CompactSpace (sphere d) ∧ T2Space (sphere d) ∧
    Nonempty (Collar (sphere d)) := by
  induction d with
  | zero =>
    refine ⟨inferInstanceAs (CompactSpace Bool),inferInstanceAs (T2Space Bool),⟨?_⟩⟩
    letI : DiscreteTopology (sphere 0) := inferInstanceAs (DiscreteTopology Bool)
    exact ⟨⟨fun x : Bool => if x then 1 else 0,continuous_of_discreteTopology⟩,
      ⟨Prod.snd,continuous_snd⟩,rfl,fun _ => rfl,fun _ => rfl,by
        intro t x _ l
        cases x
        · rfl
        · exact (lt_irrefl (1:I) l).elim⟩
  | succ d ih =>
    obtain ⟨hc,ht,⟨c⟩⟩ := ih
    let A := sphere d
    let s := {p : I × A | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = A.point}
    have hs : IsClosed s := (isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        (isClosed_eq continuous_snd continuous_const))
    refine ⟨inferInstanceAs (CompactSpace (Quot (collapseRel (· ∈ s)))),?_,⟨suspendCollar c⟩⟩
    exact collapsed (r := collapseRel (· ∈ s)) hs (fun _ _ h => h)
      (fun _ h _ k => Quot.sound ⟨h,k⟩)

variable {n : ℕ}
abbrev family (X : BasedSpace.{0}) (n : ℕ) := fun _ : Fin n => X
abbrev W (X : BasedSpace.{0}) (n : ℕ) := wedgeSpace (family X n)
abbrev inc (X : BasedSpace.{0}) (i : Fin n) := wedgeInclusion (family X n) i

theorem wedgeHaus [CompactSpace X] [T2Space X] : T2Space (W X n) := by
  let A := PUnit.{1} ⊕ Σ _ : Fin n, X
  let s : Set A := {Sum.inl PUnit.unit} ∪
    Set.range (fun i : Fin n => Sum.inr (Sigma.mk (β := fun _ : Fin n => X.space) i X.point))
  have hs : IsClosed s := isClosed_singleton.union (Set.finite_range _).isClosed
  have he (a : A) (ha : a ∈ s) : Quot.mk (wedgeRel (family X n)) a = (W X n).point := by
    rcases ha with h|⟨i,rfl⟩
    · rw [Set.mem_singleton_iff.mp h]; rfl
    · exact (inc X i).point_eq
  refine collapsed (r := wedgeRel (family X n)) hs ?_
    (fun a h b k => (he a h).trans (he b k).symm)
  rintro _ _ ⟨i,rfl,rfl⟩
  exact ⟨.inr ⟨i,rfl⟩,.inl rfl⟩

def coord (c : Collar X) (i : Fin n) : C(W X n,I) := by
  let f : (PUnit.{1} ⊕ Σ _ : Fin n, X) → I :=
    Sum.elim (fun _ => 0) (fun q => if q.1 = i then c.u q.2 else 0)
  have hf : Continuous f := by
    refine continuous_sumElim.mpr ⟨continuous_const,continuous_sigma ?_⟩
    intro j
    change Continuous (fun x : X => if j = i then c.u x else 0)
    by_cases h : j = i <;> simp [h,c.u.continuous]; exact continuous_const
  refine ⟨Quot.lift f ?_,continuous_quot_lift _ hf⟩
  rintro _ _ ⟨j,rfl,rfl⟩
  change (if j = i then c.u X.point else 0) = 0
  simp [c.zero]

def motion (c : Collar X) (n : ℕ) : C(I × W X n,W X n) := by
  let g : ∀ i : Fin n, C(I × X,W X n) := fun i => (inc X i).hom.comp c.H
  let k : C(I × (Σ _ : Fin n, X), W X n) :=
    ⟨fun p => g p.2.1 (p.1, p.2.2), by
      have h : Continuous (fun p : (Σ _ : Fin n, X) × I => g p.1.1 (p.2, p.1.2)) :=
        let m : (Σ _ : Fin n, X × I) → W X n := fun p => g p.1 (p.2.2, p.2.1)
        ((continuous_sigma (f := m) fun i => (g i).continuous.comp continuous_swap).comp
          Homeomorph.sigmaProdDistrib.continuous).congr (by rintro ⟨⟨i, x⟩, t⟩; rfl)
      exact h.comp continuous_swap⟩
  let l : C(I × (PUnit.{1} ⊕ Σ _ : Fin n, X), W X n) :=
    ⟨fun p => p.2.elim (fun _ => (W X n).point) (fun q => k (p.1, q)), by
      exact ((continuous_sumElim.2 ⟨continuous_const (y := (W X n).point), k.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t, x | x⟩ <;> rfl)⟩
  exact liftInterval l (by
    rintro t _ _ ⟨i, rfl, rfl⟩
    change inc X i (c.H (t,X.point)) = (W X n).point
    rw [c.fixed]; exact (inc X i).point_eq)

lemma motion_start (c : Collar X) (x : W X n) : motion c n (0,x) = x := by
  refine Quot.inductionOn x ?_
  rintro (⟨⟩|⟨i,x⟩)
  · rfl
  · change inc X i (c.H (0,x)) = inc X i x
    rw [c.start]

lemma coord_inc (c : Collar X) (i j : Fin n) (x : X) :
    coord c i (inc X j x) = if j = i then c.u x else 0 := rfl

lemma coord_hit (c : Collar X) (i : Fin n) (t : I) (y : W X n)
    (h : coord c i y ≤ t) (ht : t < 1) : coord c i (motion c n (t,y)) = 0 := by
  revert h
  refine Quot.inductionOn y ?_
  rintro (⟨⟩|⟨j,x⟩) h
  · rfl
  · change coord c i (inc X j (c.H (t,x))) = 0
    change coord c i (inc X j x) ≤ t at h
    rw [coord_inc] at h ⊢
    by_cases e : j = i
    · rw [ite_eq_left e] at h ⊢
      rw [c.hit t x h (lt_of_le_of_lt h ht),c.zero]
    · exact ite_eq_right e

lemma present (a : Raw X) (i : Fin a.1) (h : a.2.2.label i ≠ X.point) :
    fiber a (a.2.2.label i) ≠ ⊥ := by
  have hv : a.2.2.frame.vec i ∈ fiber a (a.2.2.label i) :=
    Submodule.subset_span ⟨i,h,rfl,rfl⟩
  intro e
  rw [e,Submodule.mem_bot] at hv
  have ho := a.2.2.frame.orth i i
  simp [hv] at ho

def height (f : C(X,I)) (z : Config X) : I :=
  ⨆ x : X, ⨆ _ : atLabel z x ≠ ⊥, f x

lemma height_proj (f : C(X,I)) (hf : f X.point = 0) (a : Raw X) :
    height f (proj X a) = Finset.univ.sup (fun i => f (a.2.2.label i)) := by
  apply le_antisymm
  · refine iSup_le fun x => iSup_le fun h => ?_
    have ex : ∃ i, a.2.2.label i = x := by
      by_contra! e
      apply h
      change fiber a x = ⊥
      simp [fiber,e]
    obtain ⟨i,rfl⟩ := ex
    exact Finset.le_sup (f := fun i => f (a.2.2.label i)) (Finset.mem_univ i)
  · refine Finset.sup_le fun i _ => ?_
    by_cases e : a.2.2.label i = X.point
    · rw [e,hf]; exact bot_le
    · exact le_iSup₂ (f := fun x (_ : atLabel (proj X a) x ≠ ⊥) => f x) _ (present a i e)

lemma height_cont (f : C(X,I)) (hf : f X.point = 0) : Continuous (height f) := by
  apply (isQuotientMap_quotient_mk' (s := Setoid.ker (@fiber X))).continuous_iff.mpr
  change Continuous (fun a : Raw X => height f (proj X a))
  simp_rw [height_proj f hf]
  refine continuous_sigma fun k => continuous_sigma fun N => ?_
  exact Continuous.finset_sup_apply (s := Finset.univ)
    (f := fun i (a : Stage X k N) => f (a.label i))
    fun i _ => f.continuous.comp ((continuous_apply i).comp label_cont)

lemma collar_zero (c : Collar X) (x : X) (h : c.u x = 0) : x = X.point :=
  (c.start x).symm.trans (c.hit 0 x h.le (h.trans_lt zero_lt_one))

lemma slot_zero (c : Collar X) (i : Fin n) (z : Config (W X n)) :
    height (coord c i) z ≤ 0 ↔
    ∀ x : X, x ≠ X.point → atLabel z (inc X i x) = ⊥ := by
  simp only [height,iSup_le_iff]
  constructor
  · intro h x hx
    by_contra e
    have l := h _ e
    rw [coord_inc,ite_eq_left rfl] at l
    exact hx (collar_zero c x (le_antisymm l bot_le))
  · intro h y
    refine Quot.inductionOn y ?_
    rintro (⟨⟩|⟨j,x⟩) hy
    · exact le_rfl
    · change coord c i (inc X j x) ≤ 0
      rw [coord_inc]
      split
      next e =>
        subst j
        by_cases he : x = X.point
        · rw [he,c.zero]
        · exact (hy (h x he)).elim
      · exact le_rfl

def move (c : Collar X) (n : ℕ) : C(I × Config (W X n),Config (W X n)) :=
  ⟨fun p => map (X := W X n) (Y := W X n) (fun y => motion c n (p.1,y)) rfl p.2,
    continuous_family (X := W X n) (Y := W X n)
      (fun t y => motion c n (t,y)) (motion c n).continuous (fun _ => rfl)⟩

lemma move_start (c : Collar X) (z : Config (W X n)) : move c n (0,z) = z := by
  refine Quotient.inductionOn z ?_
  intro a
  change proj _ (relabel (X := W X n) (Y := W X n) (fun y => motion c n (0,y)) a) = proj _ a
  rw [show (fun y => motion c n (0,y)) = id from funext (motion_start c)]
  rfl

lemma move_hit (c : Collar X) (i : Fin n) (t : I) (ht : t < 1) (z : Config (W X n))
    (h : height (coord c i) z ≤ t) : height (coord c i) (move c n (t,z)) ≤ 0 := by
  revert h
  refine Quotient.inductionOn z ?_
  intro a
  change height _ (proj _ a) ≤ t → height _ (proj _ (relabel (X := W X n) (Y := W X n)
    (fun y => motion c n (t,y)) a)) ≤ 0
  rw [height_proj _ rfl,height_proj _ rfl,Finset.sup_le_iff,Finset.sup_le_iff]
  intro H j hj
  exact (coord_hit c i t _ (H j hj) ht).le

lemma ndr (c : Collar X) (S : Fin n → Prop) :
    let D := fun z : Config (W X n) => ∃ i, S i ∧ ∀ x : X, x ≠ X.point →
      atLabel z (inc X i x) = ⊥
    ∃ (u : C(Config (W X n),I)) (H : C(I × Config (W X n),Config (W X n))),
      (∀ z, u z = 0 ↔ D z) ∧ (∀ z, H (0,z) = z) ∧ (∀ t z, D z → H (t,z) = z) ∧
      ∀ z, u z < 1 → D (H (1,z)) := by
  classical
  intro D
  let s := Finset.univ.filter S
  let u : C(Config (W X n),I) := ⟨fun z => s.inf fun i => height (coord c i) z,
    Continuous.finset_inf_apply (f := fun i => height (coord c i))
      (fun i _ => height_cont _ rfl)⟩
  have hu (z) : u z = 0 ↔ D z := by
    rw [show u z = 0 ↔ u z ≤ 0 from ⟨Eq.le,fun h => le_antisymm h bot_le⟩]
    change s.inf _ ≤ (0:I) ↔ _
    rw [Finset.inf_le_iff (show (0:I) < ⊤ from zero_lt_one)]
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,slot_zero,D]
  refine ⟨u,⟨fun p => move c n (p.1 * u p.2,p.2),
    (move c n).continuous.comp ((continuous_fst.mul (u.continuous.comp continuous_snd)).prodMk
      continuous_snd)⟩,hu,?_,?_,?_⟩
  · intro z
    change move c n (0 * u z,z) = z
    rw [zero_mul,move_start]
  · intro t z hz
    change move c n (t * u z,z) = z
    rw [(hu z).mpr hz,mul_zero,move_start]
  · intro z hz
    have hm : s.inf (fun i => height (coord c i) z) ≤ u z := le_rfl
    obtain ⟨i,hi,hl⟩ := (Finset.inf_le_iff hz).mp hm
    refine ⟨i,(Finset.mem_filter.mp hi).2, (slot_zero c i _).mp ?_⟩
    change height _ (move c n (1 * u z,z)) ≤ 0
    rw [one_mul]
    exact move_hit c i _ hz z hl

/-- Entries of the finite-rank operator with eigenvalue f(x) on the x-fiber. -/
def entry (a : Raw X) (f : X → ℝ) (p q : ℕ) : ℂ :=
  ∑ i, (f (a.2.2.label i) : ℂ) * a.2.2.frame.vec i p * conj (a.2.2.frame.vec i q)

lemma hermitian (a : Raw X) (f : X → ℝ) (p q : ℕ) :
    conj (entry a f p q) = entry a f q p := by
  simp only [entry,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  apply Finset.sum_congr rfl
  intros
  ring

lemma eigen (a : Raw X) (f : X → ℝ) (p N : ℕ) (hN : a.2.1 ≤ N)
    (x : X) (v : Vec) (hv : v ∈ fiber a x) :
    ∑ q ∈ Finset.range N, entry a f p q * v q = (f x : ℂ) * v p := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨j,_,rfl,rfl⟩ := h
    simp only [entry,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    have ho (i : Fin a.1) :
        ∑ q ∈ Finset.range N, conj (a.2.2.frame.vec i q) * a.2.2.frame.vec j q =
        if i = j then 1 else 0 := by
      rw [← a.2.2.frame.orth i j]
      symm
      apply Finset.sum_subset (Finset.range_mono hN)
      intro q _ hq
      rw [a.2.2.frame.bound j q (le_of_not_gt (mt Finset.mem_range.mpr hq)),mul_zero]
    simp_rw [← Finset.mul_sum,ho]
    simp
  | zero => simp
  | add v w _ _ hv hw => simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hv,hw]
  | smul r v _ hv =>
    simp only [Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm (entry a f p _) r,← Finset.mul_sum,hv]
    ring

lemma entry_product (a b : Raw X) (h : fiber a = fiber b) (f : X → ℝ)
    (hf : f X.point = 0) (p q N : ℕ) (hn : a.2.1 ≤ N) :
    ∑ r ∈ Finset.range N, entry a f p r * entry b f r q =
      entry b (fun x => f x * f x) p q := by
  let v := b.2.2.frame.vec
  let y := b.2.2.label
  have expand (r : ℕ) : entry a f p r * entry b f r q =
      ∑ i, (f (y i) : ℂ) * conj (v i q) * (entry a f p r * v i r) := by
    unfold entry
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold v y
    ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  conv_rhs => unfold entry
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  by_cases e : y i = X.point
  · change b.2.2.label i = X.point at e
    simp [y,e,hf]
  have hv : v i ∈ fiber a (y i) := by
    rw [h]
    exact Submodule.subset_span ⟨i,e,rfl,rfl⟩
  rw [show (∑ r ∈ Finset.range N, entry a f p r * v i r) = _ from
    eigen a f p N hn _ _ hv]
  unfold y v
  rw [Complex.ofReal_mul]
  ring

lemma entry_invariant (a b : Raw X) (h : fiber a = fiber b) (f : X → ℝ)
    (hf : f X.point = 0) (p q : ℕ) :
    entry a (fun x => f x * f x) p q = entry b (fun x => f x * f x) p q := by
  let N := max a.2.1 b.2.1
  rw [← hermitian a _ q p,← entry_product b a h.symm f hf q p N (le_max_right _ _),
    ← entry_product a b h f hf p q N (le_max_left _ _)]
  simp only [map_sum,map_mul,hermitian]
  apply Finset.sum_congr rfl
  exact fun _ _ => mul_comm _ _

def observable (f : C(X,ℝ)) (hf : f X.point = 0) (p q : ℕ) : C(Config X,ℂ) := by
  refine ⟨Quotient.lift (fun a => entry a (fun x => f x * f x) p q)
    (fun a b h => entry_invariant a b h f hf p q),?_⟩
  apply (isQuotientMap_quotient_mk' (s := Setoid.ker (@fiber X))).continuous_iff.mpr
  refine continuous_sigma fun k => continuous_sigma fun N => ?_
  have ht : Continuous (fun a : Stage X k N => (a.label,a.frame)) :=
    @Continuous.comp _ _ _ _ (stageTop X k N) _ _ _ continuous_induced_dom
      (@continuous_from_kification_id _ (stageTop X k N))
  have hv (i : Fin k) (r : ℕ) : Continuous (fun a : Stage X k N => a.frame.vec i r) :=
    (continuous_apply r).comp ((continuous_apply i).comp (continuous_induced_dom.comp ht.snd))
  change Continuous (fun a : Stage X k N =>
    ∑ i, ((f (a.label i) * f (a.label i) : ℝ) : ℂ) * a.frame.vec i p * conj (a.frame.vec i q))
  apply continuous_finsetSum
  intro i _
  have hl := f.continuous.comp ((continuous_apply i).comp ht.fst)
  exact ((Complex.continuous_ofReal.comp (hl.mul hl)).mul (hv i p)).mul
    (Complex.continuous_conj.comp (hv i q))

lemma column_mem (b : Raw X) (f : X → ℝ) (x : X) (hx : x ≠ X.point)
    (hf : ∀ i, b.2.2.label i ≠ x → f (b.2.2.label i) = 0) (q : ℕ) :
    (fun p => entry b f p q) ∈ fiber b x := by
  let w := fun i => (f (b.2.2.label i) : ℂ) * conj (b.2.2.frame.vec i q)
  have eq : (fun p => entry b f p q) = ∑ i, w i • b.2.2.frame.vec i := by
    funext p
    simp only [entry,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,w]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  by_cases e : b.2.2.label i = x
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hx,e,rfl⟩)
  · simp [w,hf i e]

theorem recover [CompactSpace X] [T2Space X] (a b : Raw X)
    (h : ∀ g : C(Config X,ℂ), g (proj X a) = g (proj X b)) (x : X) :
    fiber a x ≤ fiber b x := by
  apply Submodule.span_le.mpr
  rintro v ⟨i,hx,hi,rfl⟩
  let s := insert X.point (Set.range b.2.2.label \ {x})
  have hs : IsClosed s := (((Set.finite_range b.2.2.label).sdiff).insert X.point).isClosed
  obtain ⟨f,hf,hx1,_⟩ := exists_continuous_zero_one_of_isClosed hs
    (isClosed_singleton (x := x)) (by simp [s,hx])
  have hf0 : f X.point = 0 := hf (Set.mem_insert _ _)
  let g := fun y => f y * f y
  have hg : g x = 1 := by
    have : f x = 1 := hx1 (Set.mem_singleton _)
    simp [g,this]
  have hg0 (j) (hj : b.2.2.label j ≠ x) : g (b.2.2.label j) = 0 := by
    have : f (b.2.2.label j) = 0 := hf (.inr ⟨⟨j,rfl⟩,hj⟩)
    simp [g,this]
  let v := a.2.2.frame.vec i
  have hv : v ∈ fiber a x := Submodule.subset_span ⟨i,hx,hi,rfl⟩
  have he (p q) : entry b g p q = entry a g p q := (h (observable f hf0 p q)).symm
  have eq : v = ∑ q ∈ Finset.range a.2.1, v q • (fun p => entry b g p q) := by
    funext p
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he]
    simp_rw [mul_comm (v _) (entry a g p _)]
    rw [eigen a g p _ le_rfl x v hv,hg,Complex.ofReal_one,one_mul]
  change v ∈ fiber b x
  rw [eq]
  exact Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (column_mem b g x hx hg0 q)

theorem configHaus [CompactSpace X] [T2Space X] : T2Space (Config X) := by
  apply hausdorff (B := ℂ)
  intro z w
  refine Quotient.inductionOn₂ z w ?_
  intro a b h
  apply Quotient.sound
  change fiber a = fiber b
  exact funext fun x => le_antisymm (recover a b h x) (recover b a (fun f => (h f).symm) x)

theorem deformation : PowerSpec.slotDeformation := by
  intro d n
  obtain ⟨hc,ht,⟨c⟩⟩ := spheres (d+1)
  let B := sphere (d+1)
  let : T2Space (W B n) := wedgeHaus
  let : CompactSpace (W B n) :=
    inferInstanceAs (CompactSpace (Quot (wedgeRel (family B n))))
  exact ⟨inferInstanceAs (UCompactlyGeneratedSpace.{0} (Config (W B n))),configHaus,ndr c⟩

end IndexGeometry.TOP05.PowerSlot
