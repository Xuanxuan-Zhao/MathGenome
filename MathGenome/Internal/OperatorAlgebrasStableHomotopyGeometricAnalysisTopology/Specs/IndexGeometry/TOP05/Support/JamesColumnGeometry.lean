import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnCohomology
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesBonds
open TriangleSpec TelescopeSpec JamesSplittingSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Product
open Topology
variable {m n r : ℕ}

abbrev Conf (n : ℕ) := {z : Fin n → ℝ × ℝ // Function.Injective z}
abbrev Input (n r : ℕ) := Raw n (Spaces.sphere r)
abbrev Out (n r : ℕ) := Quot (Identify n (Spaces.sphere r))
abbrev project (n r : ℕ) := @Quot.mk _ (Identify n (Spaces.sphere r))
abbrev Block (m r : ℕ) := Conf m × (Fin m → Spaces.sphere r)
end Product
namespace Charts
open Product Topology
variable {n k r : ℕ}

abbrev Plane (n : ℕ) := Fin n → ℝ × ℝ

def levels (z : Plane n) := Finset.univ.image (fun i => (z i).1)

def stage (n k : ℕ) : Set (Conf n) := {z | k ≤ (levels z.val).card}

def reindex (σ : Equiv.Perm (Fin n)) (z : Conf n) : Conf n :=
  ⟨z.val ∘ σ,z.property.comp σ.injective⟩

lemma levels_perm (σ : Equiv.Perm (Fin n)) (z : Conf n) :
    levels (reindex σ z).val = levels z.val := by
  ext x
  simp only [levels,reindex,Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
  exact (σ.surjective.exists (p := fun a => (z.val a).1 = x)).symm

lemma cont_reindex (σ : Equiv.Perm (Fin n)) : Continuous (reindex σ) :=
  by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply (σ i)).comp continuous_subtype_val

lemma open_stage (n k : ℕ) : IsOpen (stage n k) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  let U := ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : (z.val i).1 ≠ (z.val j).1),
    {w : Conf n | (w.val i).1 ≠ (w.val j).1}
  refine ⟨U,?_,?_,by simp [U]⟩
  · intro w hw
    simp only [U,Set.mem_iInter,Set.mem_ofPred_eq] at hw
    let f : levels z.val → Fin n := fun x => (Finset.mem_image.mp x.property).choose
    have h (x : levels z.val) : (z.val (f x)).1 = x.val :=
      (Finset.mem_image.mp x.property).choose_spec.2
    let g : levels z.val → levels w.val :=
      fun x => ⟨_,Finset.mem_image.mpr ⟨f x,Finset.mem_univ _,rfl⟩⟩
    have inj : Function.Injective g := by
      intro x y e
      apply Subtype.ext
      by_contra ne
      exact hw (f x) (f y) (by rw [h,h]; exact ne) (congrArg Subtype.val e)
    exact le_trans hz (by simpa using Fintype.card_le_of_injective g inj)
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ =>
        isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val).fst
          ((continuous_apply j).comp continuous_subtype_val).fst

structure Shape (n k : ℕ) where
  col : Fin n → Fin k
  mono : Monotone col
  onto : Function.Surjective col

namespace Shape

variable (b : Shape n k)

def patch : Set (Plane n) := {z |
    (∀ i j, b.col i < b.col j → (z i).1 < (z j).1) ∧
    (∀ i j, i < j → b.col i = b.col j → (z i).2 < (z j).2)}

lemma open_patch : IsOpen b.patch := by
  unfold patch
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact IsOpen.inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i).fst (continuous_apply j).fst)
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (continuous_apply i).snd (continuous_apply j).snd)

lemma injective {z : Plane n} (hz : z ∈ b.patch) : Function.Injective z := by
  have h (i j) (lt : i < j) : z i ≠ z j := by
    rcases (b.mono lt.le).eq_or_lt with e|e
    · exact fun he => (hz.2 i j lt e).ne (congrArg Prod.snd he)
    · exact fun he => (hz.1 i j e).ne (congrArg Prod.fst he)
  intro i j e
  exact le_antisymm (le_of_not_gt fun t => h _ _ t e.symm) (le_of_not_gt fun t => h _ _ t e)

def anchor := Function.surjInv b.onto

@[simp] lemma anchor_col (j : Fin k) : b.col (b.anchor j) = j := Function.surjInv_eq b.onto j

def ends (z : Plane n) (j : Fin k) := (z (b.anchor j)).1

lemma increasing {z : Plane n} (hz : z ∈ b.patch) : StrictMono (b.ends z) :=
  fun _ _ h => hz.1 _ _ (by simpa using h)

lemma lower {z : Plane n} (hz : z ∈ b.patch) :
    k ≤ (levels z).card := by
  have sub : Finset.univ.image (b.ends z) ⊆ levels z := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨b.anchor j,Finset.mem_univ _,rfl⟩
  simpa [Finset.card_image_of_injective _ (b.increasing hz).injective] using
    Finset.card_le_card sub


lemma reflect {z : Plane n} (hz : z ∈ b.patch) {i j} (e : (z i).1 = (z j).1) :
    b.col i = b.col j :=
  le_antisymm (le_of_not_gt fun h => (hz.1 _ _ h).ne e.symm)
    (le_of_not_gt fun h => (hz.1 _ _ h).ne e)

lemma center {z : Plane n} (hz : z ∈ b.patch) :
    (levels z).card = k ↔ ∀ i, (z i).1 = b.ends z (b.col i) := by
  have sub : Finset.univ.image (b.ends z) ⊆ levels z := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨b.anchor j,Finset.mem_univ _,rfl⟩
  have card : (Finset.univ.image (b.ends z)).card = k := by
    rw [Finset.card_image_of_injective _ (b.increasing hz).injective,Finset.card_fin]
  constructor
  · intro h i
    have hi : (z i).1 ∈ levels z := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [← Finset.eq_of_subset_of_card_le sub (by omega)] at hi
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    have e := b.reflect hz (i := b.anchor j) (j := i) hj
    rw [b.anchor_col] at e
    rw [← e,hj]
  · intro h
    rw [← card]
    congr 1
    apply Finset.Subset.antisymm _ sub
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,(h i).symm⟩


lemma rigid {z : Plane n} (hz : z ∈ b.patch) (σ : Equiv.Perm (Fin n))
    (hw : z ∘ σ ∈ b.patch) : σ = 1 := by
  have h (i j) (e : b.col i < b.col j) : b.col (σ i) ≤ b.col (σ j) :=
    le_of_not_gt fun t => (hw.1 _ _ e).not_ge (hz.1 _ _ t).le
  have le (i) : b.col (σ i) ≤ b.col i := by
    by_contra! gt
    let S := Finset.univ.filter fun j => b.col i < b.col j
    have sub : S.image σ ⊆ S := by
      intro j hj
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt.trans_le (h i l (Finset.mem_filter.mp hl).2)⟩
    have eq := Finset.eq_of_subset_of_card_le sub
      (by rw [Finset.card_image_of_injective _ σ.injective])
    have m : σ i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩
    rw [← eq] at m
    obtain ⟨j,hj,equal⟩ := Finset.mem_image.mp m
    obtain rfl := σ.injective equal
    exact (lt_irrefl _) (Finset.mem_filter.mp hj).2
  have eq (i) : b.col (σ i) = b.col i := by
    apply le_antisymm (le i)
    by_contra! gt
    let S := Finset.univ.filter fun j => b.col j < b.col i
    have sub : S.image σ ⊆ S := by
      intro j hj
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(le l).trans_lt (Finset.mem_filter.mp hl).2⟩
    have e := Finset.eq_of_subset_of_card_le sub
      (by rw [Finset.card_image_of_injective _ σ.injective])
    have m : σ i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩
    rw [← e] at m
    obtain ⟨j,hj,equal⟩ := Finset.mem_image.mp m
    obtain rfl := σ.injective equal
    exact (lt_irrefl _) (Finset.mem_filter.mp hj).2
  apply (Equiv.Perm.monotone_iff σ).mp
  intro i j hij
  by_contra! gt
  have e := b.mono gt.le
  rw [eq,eq] at e
  have he := (b.mono hij).antisymm e
  exact (hw.2 i j (lt_of_le_of_ne hij (fun t => gt.ne (congrArg σ t.symm))) he).not_ge
    (hz.2 _ _ gt (by rw [eq,eq,he])).le

lemma sorted {z : Plane n} (hz : z ∈ b.patch) (hc : (levels z).card = k) :
    StrictMono (toLex ∘ z) := by
  intro i j hij
  apply Prod.Lex.lt_iff.mpr
  rcases (b.mono hij.le).eq_or_lt with h|h
  · exact .inr ⟨by change (z i).1 = (z j).1; rw [(b.center hz).mp hc i,h,← (b.center hz).mp hc j],
      hz.2 i j hij h⟩
  · exact .inl (hz.1 i j h)

lemma unique {z : Plane n} (hz : z ∈ b.patch) (hc : (levels z).card = k)
    (c : Shape n k) (hw : z ∈ c.patch) : b = c := by
  have he (d : Shape n k) (hd : z ∈ d.patch) :
      d.ends z = (levels z).orderEmbOfFin hc :=
    Finset.orderEmbOfFin_unique hc (fun j =>
      Finset.mem_image.mpr ⟨d.anchor j,Finset.mem_univ _,rfl⟩) (d.increasing hd)
  have e : b.col = c.col := by
    funext i
    apply (b.increasing hz).injective
    rw [← (b.center hz).mp hc i,he b hz,← he c hw,← (c.center hw).mp hc]
  cases b; cases c; congr


end Shape

lemma cover (z : Conf n) (hc : (levels z.val).card = k) :
    ∃ (σ : Equiv.Perm (Fin n)) (b : Shape n k), (reindex σ z).val ∈ b.patch := by
  let σ := Tuple.sort (toLex ∘ z.val)
  let w := (reindex σ z).val
  have hm : StrictMono (toLex ∘ w) :=
    (Tuple.monotone_sort (toLex ∘ z.val)).strictMono_of_injective
      ((toLex.injective.comp z.property).comp σ.injective)
  have hh : (levels w).card = k := (congrArg Finset.card (levels_perm σ z)).trans hc
  let e := (levels w).orderIsoOfFin hh
  let x (i : Fin n) : levels w := ⟨(w i).1,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hx : Monotone x := by
    intro i j hij
    exact (Prod.Lex.le_iff.mp (hm.monotone hij)).elim (fun h => h.le) (fun h => h.1.le)
  have surj : Function.Surjective x := by
    rintro ⟨t,ht⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨i,rfl⟩
  refine ⟨σ,⟨e.symm ∘ x,e.symm.monotone.comp hx,e.symm.surjective.comp surj⟩,?_,?_⟩
  · intro i j h
    exact e.symm.lt_iff_lt.mp h
  · intro i j h eq
    have he : (w i).1 = (w j).1 := congrArg Subtype.val (e.symm.injective eq)
    exact ((Prod.Lex.lt_iff.mp (hm h)).resolve_left (fun lt => lt.ne he)).2

lemma unique_cover (z : Conf n) (hc : (levels z.val).card = k)
    (σ τ : Equiv.Perm (Fin n)) (b c : Shape n k)
    (h : (reindex σ z).val ∈ b.patch) (g : (reindex τ z).val ∈ c.patch) :
    σ = τ ∧ b = c := by
  have e : (toLex ∘ z.val) ∘ σ = (toLex ∘ z.val) ∘ τ := Tuple.unique_monotone
    (b.sorted h ((congrArg Finset.card (levels_perm σ z)).trans hc)).monotone
    (c.sorted g ((congrArg Finset.card (levels_perm τ z)).trans hc)).monotone
  have eq : σ = τ := Equiv.ext fun i =>
    (toLex.injective.comp z.property) (congrFun e i)
  subst τ
  exact ⟨rfl,b.unique h ((congrArg Finset.card (levels_perm σ z)).trans hc) c g⟩


namespace Shape

variable (b : Shape n k)

abbrev Free := {i : Fin n // ¬ i = b.anchor (b.col i)}
abbrev Normal := b.Free → ℝ

lemma free_card : Fintype.card b.Free = n-k := by
  let e : Fin k ≃ {i : Fin n // i = b.anchor (b.col i)} :=
    { toFun := fun j => ⟨b.anchor j, by simp⟩
      invFun := fun i => b.col i.val
      left_inv := b.anchor_col
      right_inv := fun i => Subtype.ext i.property.symm }
  unfold Free
  rw [Fintype.card_subtype_compl,← Fintype.card_congr e,Fintype.card_fin,Fintype.card_fin]

def normal (z : Plane n) : b.Normal :=
  fun i => (z i.val).1 - b.ends z (b.col i.val)

lemma continuous_normal : Continuous b.normal := by
  unfold normal ends
  fun_prop

lemma zero_iff {z : Plane n} (hz : z ∈ b.patch) :
    b.normal z = 0 ↔ (levels z).card = k := by
  rw [b.center hz]
  constructor
  · intro h i
    by_cases e : i = b.anchor (b.col i)
    · exact congrArg (fun t => (z t).1) e
    · exact sub_eq_zero.mp (congrFun h ⟨i,e⟩)
  · intro h
    funext i
    exact sub_eq_zero.mpr (h i.val)

lemma punctured {z : Plane n} (hz : z ∈ b.patch) :
    b.normal z ≠ 0 ↔ k+1 ≤ (levels z).card := by
  have := b.lower hz
  rw [ne_eq,b.zero_iff hz]
  omega

def offset (v : b.Normal) (i : Fin n) : ℝ :=
  if h : i = b.anchor (b.col i) then 0 else v ⟨i,h⟩

def liftNormal (v : b.Normal) : Plane n :=
  fun i => ((b.col i).val * (2 * ‖v‖ + 1) + b.offset v i,i.val)

lemma continuous_lift : Continuous b.liftNormal := by
  apply continuous_pi
  intro i
  have h : Continuous (fun v => b.offset v i) := by
    unfold offset
    split
    · exact continuous_const
    · exact continuous_apply _
  exact Continuous.prodMk (Continuous.add (continuous_const.mul
    ((continuous_const.mul continuous_norm).add continuous_const)) h) continuous_const

lemma normal_lift (v : b.Normal) : b.normal (b.liftNormal v) = v := by
  funext i
  simp [normal,ends,liftNormal,offset,i.property]

lemma lift_mem (v : b.Normal) : b.liftNormal v ∈ b.patch := by
  have bd (i : Fin n) : |b.offset v i| ≤ ‖v‖ := by
    unfold offset
    split
    · simp
    · exact norm_le_pi_norm v _
  constructor
  · intro i j h
    have lt : ((b.col i).val : ℝ) + 1 ≤ (b.col j).val := by
      exact_mod_cast (show (b.col i).val+1 ≤ (b.col j).val from h)
    have eq := mul_le_mul_of_nonneg_right lt (show 0 ≤ 2*‖v‖+1 by linarith [norm_nonneg v])
    simp only [liftNormal]
    linarith [(abs_le.mp (bd i)).2,(abs_le.mp (bd j)).1]
  · intro i j h _
    exact Nat.cast_lt.mpr h


def deform (t : unitInterval) (z : Plane n) : Plane n :=
  fun i => ((1-t.val) * (z i).1 + t.val * (b.liftNormal (b.normal z) i).1,
    (1-t.val) * (z i).2 + t.val * (b.liftNormal (b.normal z) i).2)

lemma deform_continuous : Continuous (fun p : unitInterval × Plane n => b.deform p.1 p.2) := by
  have h := b.continuous_lift.comp b.continuous_normal
  unfold deform
  apply continuous_pi
  intro i
  have h₁ := (continuous_apply i).comp (h.comp (continuous_snd (X := unitInterval)))
  have h₂ := (continuous_apply i (A := fun _ => ℝ × ℝ)).comp (continuous_snd (X := unitInterval))
  have h₃ := continuous_subtype_val.comp (continuous_fst (X := unitInterval) (Y := Plane n))
  exact (((continuous_const.sub h₃).mul h₂.fst).add (h₃.mul h₁.fst)).prodMk
    (((continuous_const.sub h₃).mul h₂.snd).add (h₃.mul h₁.snd))

lemma deform_mem (t : unitInterval) {z : Plane n} (hz : z ∈ b.patch) :
    b.deform t z ∈ b.patch := by
  have mix {x y a c : ℝ} (h : x < y) (g : a < c) :
      (1-t.val)*x + t.val*a < (1-t.val)*y + t.val*c := by
    rcases t.property.1.eq_or_lt with e|e
    · rw [← e]
      simpa using h
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr t.property.2))
        (mul_lt_mul_of_pos_left g e)
  exact ⟨fun i j h => mix (hz.1 i j h) ((b.lift_mem _).1 i j h),
    fun i j h e => mix (hz.2 i j h e) ((b.lift_mem _).2 i j h e)⟩

lemma normal_deform (t : unitInterval) (z : Plane n) :
    b.normal (b.deform t z) = b.normal z := by
  funext i
  have h := congrFun (b.normal_lift (b.normal z)) i
  simp only [normal,ends,deform] at h ⊢
  linarith [congrArg (fun x : ℝ => t.val*x) h]

lemma deform_zero (z : Plane n) : b.deform 0 z = z := by
  funext i
  simp [deform]

lemma deform_one (z : Plane n) : b.deform 1 z = b.liftNormal (b.normal z) := by
  funext i
  simp [deform]

lemma deform_fixed (t : unitInterval) (v : b.Normal) :
    b.deform t (b.liftNormal v) = b.liftNormal v := by
  funext i
  rw [deform,normal_lift]
  apply Prod.ext <;> dsimp <;> linarith

end Shape


def live (n r : ℕ) : Set (Block n r) :=
  {u | ∀ i, u.2 i ≠ (Spaces.sphere r).point}

def act (σ : Equiv.Perm (Fin n)) (u : Block n r) : Block n r :=
  (reindex σ u.1,u.2 ∘ σ)

lemma act_cont (σ : Equiv.Perm (Fin n)) : Continuous (act (r := r) σ) := by
  apply Continuous.prodMk ((cont_reindex σ).comp continuous_fst)
  apply continuous_pi
  intro i
  exact (continuous_apply (σ i)).comp continuous_snd

lemma act_live {u : Block n r} (hu : u ∈ live n r) (σ : Equiv.Perm (Fin n)) :
    act σ u ∈ live n r := fun i => hu (σ i)

def label (u : Block n r) := project n r (.inl u)

lemma label_act (σ : Equiv.Perm (Fin n)) (u : Block n r) : label u = label (act σ u) :=
  Quot.sound (Identify.perm u.1 u.2 σ)

def orbit (u : Block n r) (hu : u ∈ live n r) : Out n r → Prop :=
  Quot.lift (fun v => ∃ σ, Sum.inl (act σ u) = v) (by
    intro a b h
    apply propext
    cases h with
    | perm z x τ =>
      constructor
      · rintro ⟨σ,e⟩
        have he := Sum.inl.inj e
        change act σ u = (z,x) at he
        refine ⟨τ.trans σ,congrArg Sum.inl ?_⟩
        exact congrArg (act τ) he
      · rintro ⟨σ,e⟩
        have he := Sum.inl.inj e
        change act σ u = act τ (z,x) at he
        refine ⟨τ.symm.trans σ,congrArg Sum.inl ?_⟩
        change act τ.symm (act σ u) = (z,x)
        rw [he]
        simp [act,reindex,Function.comp_def]
    | collapse z x i hi =>
      constructor
      · rintro ⟨σ,e⟩
        have he := Sum.inl.inj e
        have ht := act_live hu σ
        rw [he] at ht
        exact (ht i hi).elim
      · rintro ⟨_,e⟩
        contradiction)

lemma orbit_label {u : Block n r} (hu : u ∈ live n r) : orbit u hu (label u) :=
  ⟨Equiv.refl _,rfl⟩

lemma label_eq {u v : Block n r} (hu : u ∈ live n r) :
    label u = label v ↔ ∃ σ, act σ u = v := by
  constructor
  · intro e
    have h := orbit_label hu
    rw [e] at h
    obtain ⟨σ,g⟩ := h
    exact ⟨σ,Sum.inl.inj g⟩
  · rintro ⟨σ,rfl⟩
    exact label_act σ u


lemma label_open {U : Set (Block n r)} (ho : IsOpen U) (hl : U ⊆ live n r) :
    IsOpen (label '' U) := by
  have q : IsQuotientMap (project n r) := isQuotientMap_quot_mk
  rw [← q.isOpen_preimage]
  have eq : project n r ⁻¹' (label '' U) =
      Sum.inl '' (⋃ σ, act σ ⁻¹' U) := by
    ext a
    constructor
    · rintro ⟨u,hu,e⟩
      have h := orbit_label (hl hu)
      rw [e] at h
      obtain ⟨σ,rfl⟩ := h
      refine ⟨act σ u,Set.mem_iUnion.mpr ⟨σ.symm,?_⟩,rfl⟩
      change act σ.symm (act σ u) ∈ U
      simpa [act,reindex,Function.comp_def] using hu
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp hv
      exact ⟨act σ v,hσ,(label_act σ v).symm⟩
  rw [eq]
  exact isOpenMap_inl _ (isOpen_iUnion fun σ => ho.preimage (act_cont σ))

lemma open_live (n r : ℕ) [T2Space (Spaces.sphere r)] : IsOpen (live n r) := by
  unfold live
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun ((continuous_apply i).comp continuous_snd) continuous_const

def layer (n k r : ℕ) : Set (Out n r) :=
  label '' (live n r ∩ Prod.fst ⁻¹' stage n k)

lemma layer_open (n k r : ℕ) [T2Space (Spaces.sphere r)] : IsOpen (layer n k r) :=
  label_open ((open_live n r).inter ((open_stage n k).preimage continuous_fst)) Set.inter_subset_left

lemma layer_iff {u : Block n r} (hu : u ∈ live n r) :
    label u ∈ layer n k r ↔ u.1 ∈ stage n k := by
  constructor
  · rintro ⟨v,⟨hv,h⟩,e⟩
    obtain ⟨σ,rfl⟩ := (label_eq hv).mp e
    change k ≤ (levels (reindex σ v.1).val).card
    rw [levels_perm]
    exact h
  · exact fun h => ⟨u,⟨hu,h⟩,rfl⟩

namespace Shape

variable (b : Shape n k)

def domain (r : ℕ) : Set (Block n r) :=
  live n r ∩ {u | u.1.val ∈ b.patch}

lemma domain_open (r : ℕ) [T2Space (Spaces.sphere r)] : IsOpen (b.domain r) :=
  (open_live n r).inter (b.open_patch.preimage (continuous_subtype_val.comp continuous_fst))

def chart (r : ℕ) (u : b.domain r) : Out n r := label u.val

lemma chart_open (r : ℕ) [T2Space (Spaces.sphere r)] : IsOpenEmbedding (b.chart r) := by
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨?_,?_,?_⟩
  · exact continuous_quot_mk.comp (continuous_inl.comp continuous_subtype_val)
  · intro u v e
    obtain ⟨σ,h⟩ := (label_eq u.property.1).mp e
    have w : (act σ u.val).1.val ∈ b.patch := h.symm ▸ v.property.2
    have t := b.rigid u.property.2 σ w
    subst σ
    exact Subtype.ext h
  · intro U h
    change IsOpen ((label ∘ Subtype.val) '' U)
    rw [Set.image_comp]
    exact label_open ((b.domain_open r).isOpenEmbedding_subtypeVal.isOpenMap U h)
      (by rintro _ ⟨u,_,rfl⟩; exact u.property.1)


lemma chart_mem (u : b.domain r) : b.chart r u ∈ layer n k r :=
  (layer_iff u.property.1).mpr (b.lower u.property.2)

lemma chart_next (u : b.domain r) :
    b.chart r u ∈ layer n (k+1) r ↔ b.normal u.val.1.val ≠ 0 :=
  (layer_iff u.property.1).trans (b.punctured u.property.2).symm

lemma chart_inter (c : Shape n k) (u : b.domain r) (v : c.domain r)
    (he : b.chart r u = c.chart r v) (hne : b ≠ c) :
    b.chart r u ∈ layer n (k+1) r := by
  obtain ⟨σ,e⟩ := (label_eq u.property.1).mp he
  have h : (reindex σ u.val.1).val ∈ c.patch := by
    change (act σ u.val).1.val ∈ c.patch
    rw [e]
    exact v.property.2
  apply (layer_iff u.property.1).mpr
  have l := b.lower u.property.2
  change k+1 ≤ (levels u.val.1.val).card
  by_contra! lt
  exact hne (unique_cover u.val.1 (by omega) (Equiv.refl _) σ b c u.property.2 h).2

end Shape

lemma layer_cover (n k r : ℕ) : layer n k r =
    layer n (k+1) r ∪ ⋃ b : Shape n k, Set.range (b.chart r) := by
  ext x
  constructor
  · rintro ⟨u,⟨hu,h⟩,rfl⟩
    change k ≤ (levels u.1.val).card at h
    rcases h.eq_or_lt with eq|lt
    · obtain ⟨σ,b,hb⟩ := cover u.1 eq.symm
      exact .inr (Set.mem_iUnion.mpr ⟨b,⟨act σ u,act_live hu σ,hb⟩,(label_act σ u).symm⟩)
    · exact .inl ((layer_iff hu).mpr lt)
  · rintro (⟨u,⟨hu,h⟩,rfl⟩|h)
    · exact (layer_iff hu).mpr (Nat.le_of_succ_le h)
    · obtain ⟨b,u,rfl⟩ := Set.mem_iUnion.mp h
      exact b.chart_mem u

lemma layer_zero (n r : ℕ) : layer n 0 r = {x | x ≠ project n r (.inr ())} := by
  ext x
  constructor
  · rintro ⟨u,⟨hu,_⟩,rfl⟩ e
    have h := orbit_label hu
    rw [e] at h
    obtain ⟨_,he⟩ := h
    contradiction
  · induction x using Quot.ind with
    | _ u =>
      rcases u with ⟨z,x⟩|⟨⟩
      · intro h
        have hu : (z,x) ∈ live n r := fun i hi => h (Quot.sound (Identify.collapse z x i hi))
        exact (layer_iff hu).mpr (Nat.zero_le _)
      · exact fun h => (h rfl).elim

lemma layer_end (n r : ℕ) : layer n (n+1) r = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨u,⟨_,h⟩,rfl⟩
  have he : (levels u.1.val).card ≤ n :=
    Finset.card_image_le.trans (by simp)
  exact Nat.not_succ_le_self n (le_trans h he)

end Charts

namespace Charts.Relative
open Product Topology
variable {n k r : ℕ}

/-- Keep all labels until after passing to unordered configurations. -/
def permutations (n r : ℕ) : Setoid (Block n r) where
  r u v := ∃ σ, act σ u = v
  iseqv := by
    constructor
    · exact fun _ => ⟨Equiv.refl _,rfl⟩
    · rintro u _ ⟨σ,rfl⟩
      exact ⟨σ.symm,by simp [act,reindex,Function.comp_def]⟩
    · rintro u _ _ ⟨σ,rfl⟩ ⟨τ,rfl⟩
      exact ⟨τ.trans σ,rfl⟩

abbrev Total (n r : ℕ) := Quotient (permutations n r)
def π : Block n r → Total n r := Quotient.mk _
lemma quotient : IsQuotientMap (π (n := n) (r := r)) := isQuotientMap_quot_mk

lemma fiber {u v : Block n r} : π u = π v ↔ ∃ σ, act σ u = v :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := permutations n r) h⟩

lemma open_projection : IsOpenMap (π (n := n) (r := r)) := by
  intro U ho
  rw [← quotient.isOpen_preimage]
  have e : π ⁻¹' (π '' U) = ⋃ σ, act σ ⁻¹' U := by
    ext u
    constructor
    · rintro ⟨v,hv,h⟩
      obtain ⟨σ,eq⟩ := fiber.mp h.symm
      exact Set.mem_iUnion.mpr ⟨σ,show act σ u ∈ U from eq.symm ▸ hv⟩
    · intro h
      obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp h
      exact ⟨_,hσ,(fiber.mpr ⟨σ,rfl⟩).symm⟩
  rw [e]
  exact isOpen_iUnion fun σ => ho.preimage (act_cont σ)

def collapse : Total n r → Out n r :=
  Quotient.lift label (by
    rintro u _ ⟨σ,rfl⟩
    exact label_act σ u)

lemma continuous_collapse : Continuous (collapse (n := n) (r := r)) :=
  quotient.continuous_iff.mpr (continuous_quot_mk.comp continuous_inl)

def fat (n r : ℕ) : Set (Total n r) := {x | collapse x = project n r (.inr ())}

lemma fat_iff (u : Block n r) : π u ∈ fat n r ↔ ∃ i, u.2 i = (Spaces.sphere r).point := by
  change label u = project n r (.inr ()) ↔ _
  constructor
  · intro h
    by_contra! hu
    have ho := orbit_label (u := u) hu
    rw [h] at ho
    obtain ⟨_,he⟩ := ho
    contradiction
  · rintro ⟨i,hi⟩
    exact Quot.sound (Identify.collapse _ _ i hi)

lemma collapse_eq {x y : Total n r} :
    collapse x = collapse y ↔ x = y ∨ (x ∈ fat n r ∧ y ∈ fat n r) := by
  constructor
  · obtain ⟨u,rfl⟩ := quotient.surjective x
    obtain ⟨v,rfl⟩ := quotient.surjective y
    intro e
    by_cases h : π u ∈ fat n r
    · exact .inr ⟨h,e.symm.trans h⟩
    · rw [fat_iff,not_exists] at h
      exact .inl (fiber.mpr ((label_eq h).mp e))
  · rintro (rfl|⟨hx,hy⟩)
    · rfl
    · exact Eq.trans hx (Eq.symm hy)

/-- The extra point also handles empty configurations. -/
def pointed : Total n r ⊕ Unit → Out n r :=
  Sum.elim collapse (fun _ => project n r (.inr ()))

lemma pointed_quotient : IsQuotientMap (pointed (n := n) (r := r)) := by
  have q : IsQuotientMap (project n r) := isQuotientMap_quot_mk
  let f : Input n r → Total n r ⊕ Unit := Sum.map π id
  have hf : Continuous f := quotient.continuous.sumMap continuous_id
  have e : project n r = pointed ∘ f := by funext x; cases x <;> rfl
  rw [e] at q
  exact q.of_comp hf (continuous_collapse.sumElim continuous_const)

def U (n k r : ℕ) : Set (Total n r) := π '' (Prod.fst ⁻¹' stage n k)

lemma open_U (n k r : ℕ) : IsOpen (U n k r) :=
  open_projection _ ((open_stage n k).preimage continuous_fst)

lemma mem_U {u : Block n r} : π u ∈ U n k r ↔ u.1 ∈ stage n k := by
  constructor
  · rintro ⟨v,h,e⟩
    obtain ⟨σ,rfl⟩ := fiber.mp e
    change k ≤ (levels (reindex σ v.1).val).card
    rw [levels_perm]
    exact h
  · exact fun h => ⟨u,h,rfl⟩

variable (b : Shape n k)

def domain (r : ℕ) : Set (Block n r) := {u | u.1.val ∈ b.patch}

def chart (r : ℕ) (u : domain b r) := π u.val

lemma chart_open (r : ℕ) : IsOpenEmbedding (chart b r) := by
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨quotient.continuous.comp continuous_subtype_val,?_,?_⟩
  · intro u v e
    obtain ⟨σ,h⟩ := fiber.mp e
    have w : (act σ u.val).1.val ∈ b.patch := h.symm ▸ v.property
    have t := b.rigid u.property σ w
    subst σ
    exact Subtype.ext h
  · have ho : IsOpen (domain b r) :=
      b.open_patch.preimage (continuous_subtype_val.comp continuous_fst)
    exact open_projection.comp ho.isOpenEmbedding_subtypeVal.isOpenMap

lemma relative_pair (u : domain b r) :
    chart b r u ∈ U n (k+1) r ∪ fat n r ↔
    b.normal u.val.1.val ≠ 0 ∨ ∃ i, u.val.2 i = (Spaces.sphere r).point :=
  or_congr (mem_U.trans (b.punctured u.property).symm) (fat_iff _)

lemma overlap (c : Shape n k) (u : domain b r) (v : domain c r)
    (he : chart b r u = chart c r v) (hne : b ≠ c) :
    chart b r u ∈ U n (k+1) r := by
  obtain ⟨σ,e⟩ := fiber.mp he
  have h : (reindex σ u.val.1).val ∈ c.patch := by
    change (act σ u.val).1.val ∈ c.patch
    rw [e]
    exact v.property
  apply mem_U.mpr
  have l := b.lower u.property
  change k+1 ≤ (levels u.val.1.val).card
  by_contra! lt
  exact hne (unique_cover u.val.1 (by omega) (Equiv.refl _) σ b c u.property h).2

lemma cover_U (n k r : ℕ) : U n k r =
    U n (k+1) r ∪ ⋃ c : Shape n k, Set.range (chart c r) := by
  ext x
  constructor
  · rintro ⟨u,h,rfl⟩
    change k ≤ (levels u.1.val).card at h
    rcases h.eq_or_lt with eq|lt
    · obtain ⟨σ,c,hc⟩ := cover u.1 eq.symm
      exact .inr (Set.mem_iUnion.mpr ⟨c,⟨act σ u,hc⟩,(fiber.mpr ⟨σ,rfl⟩).symm⟩)
    · exact .inl (mem_U.mpr lt)
  · rintro (⟨u,h,rfl⟩|h)
    · exact mem_U.mpr (Nat.le_of_succ_le h)
    · obtain ⟨c,u,rfl⟩ := Set.mem_iUnion.mp h
      exact mem_U.mpr (c.lower u.property)

lemma U_zero (n r : ℕ) : U n 0 r = Set.univ := by
  ext x
  obtain ⟨u,rfl⟩ := quotient.surjective x
  exact iff_of_true (mem_U.mpr (Nat.zero_le _)) trivial

lemma U_end (n r : ℕ) : U n (n+1) r = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨u,h,rfl⟩
  have he : (levels u.1.val).card ≤ n := Finset.card_image_le.trans (by simp)
  exact Nat.not_succ_le_self n (le_trans h he)

abbrev Model (r : ℕ) := b.Normal × (Fin n → Spaces.sphere r)

def flatten (u : domain b r) : Model b r := (b.normal u.val.1.val,u.val.2)

def insert (v : Model b r) : domain b r :=
  ⟨(⟨b.liftNormal v.1,b.injective (b.lift_mem _)⟩,v.2),b.lift_mem _⟩

lemma flatten_cont (r : ℕ) : Continuous (flatten b (r := r)) :=
  (b.continuous_normal.comp
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp continuous_subtype_val)

lemma insert_cont (r : ℕ) : Continuous (insert b (r := r)) := by
  apply Continuous.subtype_mk
  exact ((b.continuous_lift.comp continuous_fst).subtype_mk _).prodMk continuous_snd

lemma retract (v : Model b r) : flatten b (insert b v) = v :=
  Prod.ext (b.normal_lift _) rfl

def slide (t : unitInterval) (u : domain b r) : domain b r :=
  ⟨(⟨b.deform t u.val.1.val,b.injective (b.deform_mem t u.property)⟩,u.val.2),
    b.deform_mem t u.property⟩

lemma slide_cont (r : ℕ) :
    Continuous (fun x : unitInterval × domain b r => slide b x.1 x.2) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact b.deform_continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_snd))))
  · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)

lemma slide_zero (u : domain b r) : slide b 0 u = u :=
  Subtype.ext (Prod.ext (Subtype.ext (b.deform_zero _)) rfl)

lemma slide_one (u : domain b r) : slide b 1 u = insert b (flatten b u) :=
  Subtype.ext (Prod.ext (Subtype.ext (b.deform_one _)) rfl)

lemma slide_fixed (t : unitInterval) (v : Model b r) : slide b t (insert b v) = insert b v :=
  Subtype.ext (Prod.ext (Subtype.ext (b.deform_fixed _ _)) rfl)

def boundary (r : ℕ) : Set (Model b r) :=
  {v | v.1 ≠ 0 ∨ ∃ i, v.2 i = (Spaces.sphere r).point}

lemma boundary_eq (r : ℕ) :
    chart b r ⁻¹' (U n (k+1) r ∪ fat n r) = flatten b ⁻¹' boundary b r :=
  Set.ext (relative_pair b)

lemma slide_pair (t : unitInterval) (u : domain b r) :
    chart b r (slide b t u) ∈ U n (k+1) r ∪ fat n r ↔
    chart b r u ∈ U n (k+1) r ∪ fat n r := by
  have e : flatten b (slide b t u) = flatten b u :=
    Prod.ext (b.normal_deform _ _) rfl
  rw [relative_pair,relative_pair]
  change flatten b (slide b t u) ∈ boundary b r ↔ flatten b u ∈ boundary b r
  rw [e]

end Charts.Relative
end IndexGeometry.TOP05.JamesBonds
namespace IndexGeometry.TOP05.JamesBonds.Charts.Shape
variable {n k : ℕ}

def size (b : Shape n k) (j : Fin k) := Fintype.card {i // b.col i = j}

lemma size_pos (b : Shape n k) (j : Fin k) : 0 < b.size j := by
  obtain ⟨i,hi⟩ := b.onto j
  exact Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
variable (b : Shape n k)

/-- One nonempty set of non-anchor points moves off a single column.
The sign of the common displacement specifies the side of the split. -/
def singleSplit (v : b.Normal) : Prop :=
  ∃ i : b.Free, v i ≠ 0 ∧ ∀ j : b.Free, v j ≠ 0 →
    b.col j.val = b.col i.val ∧ v j = v i

lemma singleSplit_iff {z : Plane n} (hz : z ∈ b.patch) :
    b.singleSplit (b.normal z) ↔ (levels z).card = k + 1 := by
  let A := Finset.univ.image (b.ends z)
  have card : A.card = k := by
    unfold A
    rw [Finset.card_image_of_injective _ (b.increasing hz).injective,Finset.card_fin]
  have sub : A ⊆ levels z := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨b.anchor j,Finset.mem_univ _,rfl⟩
  have outside (i : b.Free) (hi : b.normal z i ≠ 0) : (z i.val).1 ∉ A := by
    intro h
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
    have hc := b.reflect hz (i := b.anchor j) (j := i.val) he
    rw [anchor_col] at hc
    exact hi (sub_eq_zero.mpr (by rw [← hc]; exact he.symm))
  have inside (i : b.Free) : (z i.val).1 ∈ levels z :=
    Finset.mem_image.mpr ⟨i.val,Finset.mem_univ _,rfl⟩
  constructor
  · rintro ⟨i,hi,h⟩
    have eq : levels z = insert (z i.val).1 A := by
      refine Finset.Subset.antisymm ?_ (Finset.insert_subset (inside i) sub)
      intro x hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      by_cases e : (z j).1 = b.ends z (b.col j)
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,e.symm⟩)
      have hj : j ≠ b.anchor (b.col j) := fun he =>
        e (congrArg (fun t => (z t).1) he)
      obtain ⟨hc,ht⟩ := h ⟨j,hj⟩ (sub_ne_zero.mpr e)
      change b.col j = b.col i.val at hc
      change (z j).1 - b.ends z (b.col j) = (z i.val).1 - b.ends z (b.col i.val) at ht
      rw [hc] at ht
      exact Finset.mem_insert.mpr (.inl (by linarith only [ht]))
    rw [eq,Finset.card_insert_of_notMem (outside i hi),card]
  · intro h
    have ne : b.normal z ≠ 0 := (b.punctured hz).mpr h.ge
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have eq : insert (z i.val).1 A = levels z :=
      Finset.eq_of_subset_of_card_le (Finset.insert_subset (inside i) sub)
        (by rw [Finset.card_insert_of_notMem (outside i hi),card,h])
    refine ⟨i,hi,?_⟩
    intro j hj
    have hj' := inside j
    rw [← eq] at hj'
    have e := (Finset.mem_insert.mp hj').resolve_right (outside j hj)
    have hc := b.reflect hz e
    exact ⟨hc,by simp only [normal,e,hc]⟩

lemma singleSplit_scale {v : b.Normal} (h : b.singleSplit v) {t : ℝ} (ht : t ≠ 0) :
    b.singleSplit (t • v) := by
  obtain ⟨i,hi,h⟩ := h
  refine ⟨i,mul_ne_zero ht hi,?_⟩
  intro j hj
  obtain ⟨e,g⟩ := h j (fun he => hj (by simp [he]))
  exact ⟨e,congrArg (t * ·) g⟩

end IndexGeometry.TOP05.JamesBonds.Charts.Shape
namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative
open Topology Product JamesSplittingSpec
variable {n k r : ℕ}

/-- Each stage collapses the fat locus inside the corresponding open set.
Use the quotient topology at each stage, including at the extra point. -/
abbrev Aug (n k r : ℕ) := U n k r ⊕ Unit

def value (n k r : ℕ) : Aug n k r → Out n r :=
  Sum.elim (collapse ∘ Subtype.val) (fun _ => project n r (.inr ()))

lemma value_cont (n k r : ℕ) : Continuous (value n k r) :=
  (continuous_collapse.comp continuous_subtype_val).sumElim continuous_const

def piece (n k r : ℕ) : BasedSpace.{0} :=
  based (Quotient (Setoid.ker (value n k r))) (Quotient.mk _ (.inr ()))

def mk : Aug n k r → piece n k r := Quotient.mk _

lemma mk_quotient : IsQuotientMap (mk (n := n) (k := k) (r := r)) :=
  isQuotientMap_quot_mk

lemma mk_eq {x y : Aug n k r} : mk x = mk y ↔ value n k r x = value n k r y :=
  ⟨Quotient.exact,fun e => Quotient.sound (s := Setoid.ker (value n k r)) e⟩

def into (n k r : ℕ) : BasedMap (piece n k r) (power n r) :=
  ⟨⟨Quotient.lift (value n k r) (fun _ _ h => h),
    mk_quotient.continuous_iff.mpr (value_cont n k r)⟩,rfl⟩

lemma into_inj (n k r : ℕ) : Function.Injective (into n k r) := by
  intro x y
  obtain ⟨u,rfl⟩ := mk_quotient.surjective x
  obtain ⟨v,rfl⟩ := mk_quotient.surjective y
  exact mk_eq.mpr

lemma smaller (n k r : ℕ) : U n (k+1) r ⊆ U n k r := by
  rw [cover_U n k r]
  exact Set.subset_union_left

def upAug (n k r : ℕ) : Aug n (k+1) r → Aug n k r :=
  Sum.map (Set.inclusion (smaller n k r)) id

lemma value_up (x : Aug n (k+1) r) :
    value n k r (upAug n k r x) = value n (k+1) r x := by cases x <;> rfl

def step (n k r : ℕ) : BasedMap (piece n (k+1) r) (piece n k r) := by
  let f := mk ∘ upAug n k r
  have hf : ∀ x y, Setoid.ker (value n (k+1) r) x y → f x = f y := by
    intro x y e
    apply mk_eq.mpr
    rw [value_up,value_up]
    exact e
  have hc : Continuous (upAug n k r) :=
    (continuous_inclusion (smaller n k r)).sumMap continuous_id
  exact ⟨⟨Quot.lift f hf,continuous_quot_lift hf (mk_quotient.continuous.comp hc)⟩,rfl⟩

lemma step_into (x : piece n (k+1) r) :
    into n k r (step n k r x) = into n (k+1) r x := by
  obtain ⟨u,rfl⟩ := mk_quotient.surjective x
  exact value_up u

lemma step_inj (n k r : ℕ) : Function.Injective (step n k r) := by
  intro x y h
  apply into_inj
  rw [← step_into,← step_into,h]

def start (n r : ℕ) : Total n r ⊕ Unit → Aug n 0 r :=
  Sum.map (fun x => ⟨x,by rw [U_zero]; trivial⟩) id

lemma into_quotient (n r : ℕ) : IsQuotientMap (into n 0 r) := by
  have h : Continuous (start n r) :=
    (continuous_id.subtype_mk _).sumMap continuous_id
  have e : pointed = into n 0 r ∘ (mk ∘ start n r) := by
    funext x
    cases x <;> rfl
  have q := pointed_quotient (n := n) (r := r)
  rw [e] at q
  exact q.of_comp (mk_quotient.continuous.comp h) (into n 0 r).hom.continuous

lemma terminal (h : n < k) (x : piece n k r) : x = (piece n k r).point := by
  obtain ⟨u,rfl⟩ := mk_quotient.surjective x
  rcases u with ⟨a,ha⟩|⟨⟩
  · obtain ⟨v,hv,rfl⟩ := ha
    have le : (levels v.1.val).card ≤ n := Finset.card_image_le.trans (by simp)
    exact (h.not_ge (le_trans hv le)).elim
  · rfl

end IndexGeometry.TOP05.JamesBonds.Charts.Relative

namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative
open OrdinarySpec HomologicalComplex Opposite P202Specs.ChainLES
variable (n k : ℕ) (G : Type) [AddCommGroup G]

/-- Complementary degree of a word of length j and weight n. -/
def deg (n j : ℕ) : ℤ := 2*(n : ℤ) - j

lemma adjacent (n j : ℕ) : (ComplexShape.up ℤ).Rel (deg n (j+1)) (deg n j) := by
  simp only [ComplexShape.up_Rel,deg]
  omega

abbrev stageChains := red (piece n k 1)
abbrev inclusion := push (step n k 1)
abbrev sequence := ShortComplex.cokernelSequence (inclusion n k)
abbrev dual := (sequence n k).op.map (contra G)

abbrev absolute (j : ℕ) :=
  ((contra G).obj (op (stageChains n k))).homology (deg n j)
abbrev relative (j : ℕ) :=
  (dual n k G).X₁.homology (deg n j)

def Concentrated (n : ℕ) (G : Type) [AddCommGroup G] : Prop :=
  ∀ k j, k ≠ j → ∀ x : relative n k G j, x = 0

open P202Specs.RelativeSingularChains
lemma push_identity (X : BasedSpace.{0}) : push (.id X) = 𝟙 (red X) := by
  let P : Pair := ⟨X.space,{X.point}⟩
  exact (relativeFunctor sing).map_id P

abbrev pointedPair (X : BasedSpace.{0}) : Pair.{0} := ⟨X.space,{X.point}⟩
end IndexGeometry.TOP05.JamesBonds.Charts.Relative
namespace IndexGeometry.TOP05.JamesBonds.Charts.Shape
variable {n k : ℕ} {b : Shape n k}

/-- A split of one column. L is its nonempty proper left subcolumn. -/
@[ext] structure Cut (b : Shape n k) where
  j : Fin k
  L : Finset (Fin n)
  within : ∀ i ∈ L, b.col i = j
  left : L.Nonempty
  right : ∃ i, b.col i = j ∧ i ∉ L

namespace Cut
variable (c : Cut b) {t : ℝ}

def side (i : Fin n) : ℝ := if i ∈ c.L then 0 else 1

def ray (t : ℝ) : b.Normal :=
  fun i => t * (c.side i - c.side (b.anchor (b.col i)))

lemma extend_ray (t : ℝ) (i : Fin n) :
    b.offset (c.ray t) i = t * (c.side i - c.side (b.anchor (b.col i))) := by
  unfold offset
  split
  next h => rw [congrArg c.side h,sub_self,mul_zero]
  next => rfl

lemma gap (t : ℝ) {i l : Fin n} (e : b.col i = b.col l) :
    b.offset (c.ray t) l - b.offset (c.ray t) i = t * (c.side l - c.side i) := by
  rw [extend_ray,extend_ray,e]
  ring

lemma order (ht : 0 < t) {i l : Fin n} (e : b.col i = b.col l) :
    b.offset (c.ray t) i < b.offset (c.ray t) l ↔ i ∈ c.L ∧ l ∉ c.L := by
  rw [← sub_pos,c.gap t e,mul_pos_iff_of_pos_left ht,sub_pos]
  unfold side
  split <;> split <;> simp_all

lemma gap_value {i l : Fin n} (e : b.col i = b.col l) (hi : i ∈ c.L) (hl : l ∉ c.L) :
    b.offset (c.ray t) l - b.offset (c.ray t) i = t := by
  rw [c.gap t e]
  simp [side,hi,hl]

lemma mem_iff (ht : 0 < t) (i : Fin n) :
    i ∈ c.L ↔ ∃ l, b.col i = b.col l ∧ b.offset (c.ray t) i < b.offset (c.ray t) l := by
  constructor
  · intro hi
    obtain ⟨l,he,hl⟩ := c.right
    have e := (c.within i hi).trans he.symm
    exact ⟨l,e,(c.order ht e).mpr ⟨hi,hl⟩⟩
  · rintro ⟨l,e,h⟩
    exact ((c.order ht e).mp h).1

lemma unique {d : Cut b} {s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (e : c.ray t = d.ray s) : c = d ∧ t = s := by
  have hL : c.L = d.L := by
    ext i
    rw [c.mem_iff ht,d.mem_iff hs,e]
  obtain ⟨i,hi⟩ := c.left
  obtain ⟨l,he,hl⟩ := c.right
  have hcol := (c.within i hi).trans he.symm
  have hd : i ∈ d.L := hL ▸ hi
  have ed : c = d := Cut.ext ((c.within i hi).symm.trans (d.within i hd)) hL
  subst d
  refine ⟨rfl,?_⟩
  rw [← c.gap_value (t := t) hcol hi hl,e,c.gap_value hcol hi hl]

lemma split (ht : 0 < t) : b.singleSplit (c.ray t) := by
  have nz : c.ray t ≠ 0 := by
    obtain ⟨i,hi⟩ := c.left
    obtain ⟨l,he,hl⟩ := c.right
    have h := (c.order ht ((c.within i hi).trans he.symm)).mpr ⟨hi,hl⟩
    intro e
    have z (u : Fin n) : b.offset 0 u = 0 := by simp [offset]
    rw [e,z,z] at h
    exact (lt_irrefl _) h
  have h (i : b.Free) (hi : c.ray t i ≠ 0) :
      b.col i.val = c.j ∧ c.ray t i = t * (1 - 2*c.side (b.anchor c.j)) := by
    have ne : c.side i.val ≠ c.side (b.anchor (b.col i.val)) := by
      intro e
      exact hi (by rw [ray,e,sub_self,mul_zero])
    have eq : b.col i.val = c.j := by
      by_contra hn
      have a : i.val ∉ c.L := fun hh => hn (c.within _ hh)
      have d : b.anchor (b.col i.val) ∉ c.L :=
        fun hh => hn ((b.anchor_col _).symm.trans (c.within _ hh))
      exact ne (by simp [side,a,d])
    rw [eq] at ne
    refine ⟨eq,?_⟩
    rw [ray,eq]
    unfold side at *
    split_ifs at ne ⊢ <;> first | contradiction | ring
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  refine ⟨i,hi,?_⟩
  intro l hl
  exact ⟨(h l hl).1.trans (h i hi).1.symm,(h l hl).2.trans (h i hi).2.symm⟩

lemma realize_ray {v : b.Normal} (h : b.singleSplit v) :
    ∃ (c : Cut b) (t : ℝ), 0 < t ∧ c.ray t = v := by
  obtain ⟨i,hi,h⟩ := h
  let j := b.col i.val
  let lo := min 0 (v i)
  let hi' := max 0 (v i)
  have lt : lo < hi' := by
    unfold lo hi'
    rcases lt_or_gt_of_ne hi with h|h
    · exact lt_of_le_of_lt (min_le_right _ _) (h.trans_le (le_max_left _ _))
    · exact lt_of_le_of_lt (min_le_left _ _) (h.trans_le (le_max_right _ _))
  have e (u : Fin n) : b.offset v u ≠ 0 → b.col u = j ∧ b.offset v u = v i := by
    unfold offset
    split
    · exact fun hn => (hn rfl).elim
    · exact h _
  have two (u : Fin n) : b.offset v u = lo ∨ b.offset v u = hi' := by
    have t : b.offset v u = 0 ∨ b.offset v u = v i :=
      or_iff_not_imp_left.mpr (fun hn => (e u hn).2)
    rcases le_total 0 (v i) with g|g
    · simpa [lo,hi',min_eq_left g,max_eq_right g] using t
    · simpa [lo,hi',min_eq_right g,max_eq_left g] using t.symm
  have a : b.offset v (b.anchor j) = 0 := by simp [offset]
  have d : b.offset v i.val = v i := by simp [offset,i.property]
  let L := Finset.univ.filter fun u => b.col u = j ∧ b.offset v u = lo
  have mem (u : Fin n) : u ∈ L ↔ b.col u = j ∧ b.offset v u = lo := by simp [L]
  have left : L.Nonempty := by
    rcases le_total 0 (v i) with g|g
    · exact ⟨_,(mem _).mpr ⟨b.anchor_col j,a.trans (min_eq_left g).symm⟩⟩
    · exact ⟨_,(mem _).mpr ⟨rfl,d.trans (min_eq_right g).symm⟩⟩
  have right : ∃ u, b.col u = j ∧ u ∉ L := by
    have out (u) (hu : b.offset v u = hi') : u ∉ L :=
      fun hm => lt.ne (((mem u).mp hm).2.symm.trans hu)
    rcases le_total 0 (v i) with g|g
    · exact ⟨_,rfl,out i.val (d.trans (max_eq_right g).symm)⟩
    · exact ⟨_,b.anchor_col j,out _ (a.trans (max_eq_left g).symm)⟩
  let c : Cut b := ⟨j,L,fun u hu => ((mem u).mp hu).1,left,right⟩
  have side_eq (u : Fin n) (hu : b.col u = j) :
      (hi' - lo) * c.side u = b.offset v u - lo := by
    change (hi' - lo) * (if u ∈ L then 0 else 1) = _
    rcases two u with hl|hh
    · rw [ite_eq_left ((mem u).mpr ⟨hu,hl⟩),hl,mul_zero,sub_self]
    · have hn : u ∉ L := fun hm => lt.ne (((mem u).mp hm).2.symm.trans hh)
      rw [ite_eq_right hn,hh,mul_one]
  refine ⟨c,hi'-lo,sub_pos.mpr lt,?_⟩
  funext u
  have off : b.offset v u.val = v u := by simp [offset,u.property]
  rw [ray,mul_sub]
  by_cases hu : b.col u.val = j
  · rw [side_eq _ hu,hu,side_eq _ (b.anchor_col _),a,off]
    ring
  · have z : b.offset v u.val = 0 := by_contra fun hn => hu (e _ hn).1
    have hu' : u.val ∉ c.L := fun hm => hu (c.within _ hm)
    have ha : b.anchor (b.col u.val) ∉ c.L :=
      fun hm => hu ((b.anchor_col _).symm.trans (c.within _ hm))
    simp [side,hu',ha,← off,z]

def rayEquiv (b : Shape n k) :
    Cut b × Set.Ioi (0 : ℝ) ≃ {v // b.singleSplit v} :=
  Equiv.ofBijective (fun p => ⟨p.1.ray p.2.val,p.1.split p.2.property⟩) (by
    constructor
    · rintro ⟨c,t⟩ ⟨d,s⟩ h
      obtain ⟨hc,ht⟩ := c.unique (d := d) t.property s.property (congrArg Subtype.val h)
      exact Prod.ext hc (Subtype.ext ht)
    · rintro ⟨v,hv⟩
      obtain ⟨c,t,ht,e⟩ := realize_ray hv
      exact ⟨(c,⟨t,ht⟩),Subtype.ext e⟩)

end Cut
end IndexGeometry.TOP05.JamesBonds.Charts.Shape
namespace IndexGeometry.TOP05.JamesBonds.Charts.Shape.Cut
variable {n k : ℕ} {b : Shape n k} (c : Cut b)

/-- Column number after inserting the right half immediately after the left. -/
def index (i : Fin n) : Fin (k+1) :=
  if b.col i < c.j ∨ i ∈ c.L then (b.col i).castSucc else (b.col i).succ

lemma index_onto : Function.Surjective c.index := by
  intro x
  rcases lt_trichotomy x.val c.j.val with lt|eq|gt
  · obtain ⟨i,hi⟩ := b.onto ⟨x.val,by omega⟩
    exact ⟨i,by rw [index,ite_eq_left (.inl (by rw [hi]; exact lt)),hi]; rfl⟩
  · obtain ⟨i,hi⟩ := c.left
    exact ⟨i,by rw [index,ite_eq_left (.inr hi),c.within i hi]; exact Fin.ext eq.symm⟩
  · by_cases h : x.val = c.j.val+1
    · obtain ⟨i,e,hi⟩ := c.right
      exact ⟨i,by rw [index,ite_eq_right (by simp [e,hi]),e]; exact Fin.ext h.symm⟩
    · obtain ⟨i,hi⟩ := b.onto ⟨x.val-1,by omega⟩
      have g : c.j < b.col i := by rw [hi]; exact Fin.lt_def.mpr (by simp; omega)
      have d : i ∉ c.L := fun hi => g.ne (c.within i hi).symm
      refine ⟨i,?_⟩
      rw [index,ite_eq_right (not_or_intro g.not_gt d),hi]
      apply Fin.ext
      simp
      omega

lemma index_order (i l : Fin n) : c.index i < c.index l ↔
    b.col i < b.col l ∨ (b.col i = b.col l ∧ i ∈ c.L ∧ l ∉ c.L) := by
  have hi := c.within i
  have hl := c.within l
  unfold index
  split_ifs <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] <;> grind

lemma same {i l : Fin n} (h : c.index i = c.index l) : b.col i = b.col l := by
  exact le_antisymm
    (le_of_not_gt fun g => (c.index_order l i |>.mpr (.inl g)).ne h.symm)
    (le_of_not_gt fun g => (c.index_order i l |>.mpr (.inl g)).ne h)

lemma offset_eq (z : Plane n) (i : Fin n) :
    b.offset (b.normal z) i = (z i).1 - b.ends z (b.col i) := by
  unfold offset
  split
  next e => exact (sub_eq_zero.mpr (congrArg (fun t => (z t).1) e)).symm
  next => rfl

lemma horizontal {z : Plane n} (hz : z ∈ b.patch) {t : ℝ} (ht : 0 < t)
    (he : b.normal z = c.ray t) (i l : Fin n) :
    (z i).1 < (z l).1 ↔ c.index i < c.index l := by
  rw [index_order]
  rcases lt_trichotomy (b.col i) (b.col l) with g|g|g
  · exact iff_of_true (hz.1 _ _ g) (.inl g)
  · have h := c.order ht g
    rw [← he,offset_eq,offset_eq,g,sub_lt_sub_iff_right] at h
    simpa [g] using h
  · exact iff_of_false (hz.1 _ _ g).not_gt (by simp [g.ne',g.not_gt])

def key (i : Fin n) := toLex (c.index i,i)
def shuffle : Equiv.Perm (Fin n) := Tuple.sort c.key

lemma key_strict : StrictMono (c.key ∘ c.shuffle) :=
  (Tuple.monotone_sort c.key).strictMono_of_injective
    ((show Function.Injective c.key from fun _ _ h => congrArg Prod.snd
      (toLex.injective h)).comp c.shuffle.injective)

def refined : Shape n (k+1) where
  col := c.index ∘ c.shuffle
  mono := by
    intro i l h
    exact (Prod.Lex.le_iff.mp (c.key_strict.monotone h)).elim
      (fun g => g.le) (fun e => e.1.le)
  onto := c.index_onto.comp c.shuffle.surjective

lemma shuffle_order {i l : Fin n} (h : i < l) (g : c.refined.col i = c.refined.col l) :
    c.shuffle i < c.shuffle l :=
  ((Prod.Lex.lt_iff.mp (c.key_strict h)).resolve_left (fun t => t.ne g)).2

lemma sorted_patch {z : Plane n} (hz : z ∈ b.patch) {t : ℝ} (ht : 0 < t)
    (he : b.normal z = c.ray t) : z ∘ c.shuffle ∈ c.refined.patch := by
  constructor
  · exact fun i l h => (c.horizontal hz ht he _ _).mpr h
  · exact fun i l h g => hz.2 _ _ (c.shuffle_order h g) (c.same g)

lemma sorted_unique (z : Product.Conf n) (hz : z.val ∈ b.patch) {t : ℝ} (ht : 0 < t)
    (he : b.normal z.val = c.ray t) (σ : Equiv.Perm (Fin n)) (d : Shape n (k+1))
    (hd : z.val ∘ σ ∈ d.patch) : σ = c.shuffle ∧ d = c.refined :=
  unique_cover z ((b.singleSplit_iff hz).mp (he.symm ▸ c.split ht)) σ c.shuffle d c.refined
    hd (c.sorted_patch hz ht he)


def ℓ : Fin n := c.left.choose
def ρ : Fin n := c.right.choose
lemma ℓ_mem : c.ℓ ∈ c.L := c.left.choose_spec
lemma ρ_out : c.ρ ∉ c.L := c.right.choose_spec.2
lemma ℓ_col : b.col c.ℓ = c.j := c.within _ c.ℓ_mem
lemma ρ_col : b.col c.ρ = c.j := c.right.choose_spec.1

def base (i : Fin n) := c.shuffle (c.refined.anchor (c.refined.col i))

lemma base_eq (i : Fin n) : c.index (c.base i) = c.index (c.shuffle i) :=
  c.refined.anchor_col (c.refined.col i)

/-- Local linear coordinates in the merged normal space. The first coordinate
measures the signed displacement of the chosen right and left representatives. -/
def transition : b.Normal →ₗ[ℝ] ℝ × c.refined.Normal where
  toFun v := (b.offset v c.ρ - b.offset v c.ℓ,
    fun i => b.offset v (c.shuffle i.val) - b.offset v (c.base i.val))
  map_add' v w := by
    have e (i : Fin n) : b.offset (v+w) i = b.offset v i + b.offset w i := by
      unfold offset; split <;> simp
    apply Prod.ext
    · simp only [Prod.fst_add,e]; abel
    · funext i
      simp only [Prod.snd_add,Pi.add_apply,e]; abel
  map_smul' t v := by
    have e (i : Fin n) : b.offset (t • v) i = t * b.offset v i := by
      unfold offset; split <;> simp
    apply Prod.ext
    · simp [e,mul_sub]
    · funext i
      simp [e,mul_sub]

lemma transition_normal (z : Plane n) :
    (c.transition (b.normal z)).2 = c.refined.normal (z ∘ c.shuffle) := by
  funext i
  change b.offset (b.normal z) (c.shuffle i.val) - b.offset (b.normal z) (c.base i.val) =
    (z (c.shuffle i.val)).1 - (z (c.base i.val)).1
  rw [offset_eq,offset_eq,c.same (c.base_eq _)]
  ring

lemma transition_ray (t : ℝ) : c.transition (c.ray t) = (t,0) := by
  apply Prod.ext
  · exact c.gap_value (c.ℓ_col.trans c.ρ_col.symm) c.ℓ_mem c.ρ_out
  · funext i
    have e := c.base_eq i.val
    have g := c.same e
    have m : c.base i.val ∈ c.L ↔ c.shuffle i.val ∈ c.L := by
      constructor
      · intro h
        by_contra hn
        exact ((c.index_order _ _).mpr (.inr ⟨g,h,hn⟩)).ne e
      · intro h
        by_contra hn
        exact ((c.index_order _ _).mpr (.inr ⟨g.symm,h,hn⟩)).ne e.symm
    change b.offset (c.ray t) (c.shuffle i.val) - b.offset (c.ray t) (c.base i.val) = 0
    simp [extend_ray,g,side,m]

lemma transition_inj : Function.Injective c.transition := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have eq : b.offset v c.ρ = b.offset v c.ℓ := sub_eq_zero.mp (congrArg Prod.fst hv)
  have zero (i : Fin n) : b.offset v (c.shuffle i) = b.offset v (c.base i) := by
    by_cases h : i = c.refined.anchor (c.refined.col i)
    · exact congrArg (fun a => b.offset v (c.shuffle a)) h
    · exact sub_eq_zero.mp (congrFun (congrArg Prod.snd hv) ⟨i,h⟩)
  have same_val (i l : Fin n) (h : c.index i = c.index l) : b.offset v i = b.offset v l := by
    obtain ⟨a,rfl⟩ := c.shuffle.surjective i
    obtain ⟨d,rfl⟩ := c.shuffle.surjective l
    change c.refined.col a = c.refined.col d at h
    rw [zero,zero,base,base,h]
  have crossing (i l : Fin n) (g : b.col i = b.col l) (h : c.index i < c.index l) :
      b.offset v i = b.offset v l := by
    obtain ⟨_,hi,hl⟩ := ((c.index_order i l).mp h).resolve_left (by simp [g])
    have gi := c.within i hi
    have gl := g.symm.trans gi
    have ei : c.index i = c.index c.ℓ := by simp [index,hi,gi,c.ℓ_mem,c.ℓ_col]
    have el : c.index l = c.index c.ρ := by simp [index,hl,gl,c.ρ_out,c.ρ_col]
    rw [same_val _ _ ei,same_val _ _ el,eq]
  funext i
  let l := b.anchor (b.col i.val)
  have g : b.col l = b.col i.val := b.anchor_col _
  have t : b.offset v i.val = b.offset v l := by
    rcases lt_trichotomy (c.index i.val) (c.index l) with h|h|h
    · exact crossing _ _ g.symm h
    · exact same_val _ _ h
    · exact (crossing _ _ g h).symm
  simpa [offset,i.property,l] using t

def normalEquiv : b.Normal ≃ₗ[ℝ] ℝ × c.refined.Normal :=
  c.transition.linearEquivOfInjective c.transition_inj (by
    rw [Module.finrank_prod,Module.finrank_self]
    change Module.finrank ℝ (b.Free → ℝ) = 1 + Module.finrank ℝ (c.refined.Free → ℝ)
    rw [Module.finrank_pi,Module.finrank_pi,b.free_card,c.refined.free_card]
    have h : k+1 ≤ n := by simpa using Fintype.card_le_of_surjective _ c.refined.onto
    omega)

end IndexGeometry.TOP05.JamesBonds.Charts.Shape.Cut
namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative
variable {n k r : ℕ} {b : Shape n k} {d : Shape n (k+1)}

/-- Exact incidence locus on the all-label chart, before the fat wedge
is collapsed. The full labels are permuted by the very same shuffle. -/
lemma intersection_iff (u : domain b r) (w : domain d r) :
    chart b r u = chart d r w ∧ chart b r u ∉ U n (k+2) r ↔
    ∃ (c : b.Cut) (t : ℝ), 0 < t ∧ b.normal u.val.1.val = c.ray t ∧
      d = c.refined ∧ act c.shuffle u.val = w.val := by
  constructor
  · rintro ⟨e,out⟩
    have le : k+1 ≤ (levels u.val.1.val).card :=
      mem_U.mp (show chart b r u ∈ U n (k+1) r by
        rw [e]
        exact mem_U.mpr (d.lower w.property))
    have lt : ¬ k+2 ≤ (levels u.val.1.val).card := fun h => out (mem_U.mpr h)
    have hs := (b.singleSplit_iff u.property).mpr (by omega)
    obtain ⟨c,t,ht,hc⟩ := Shape.Cut.realize_ray hs
    obtain ⟨σ,hσ⟩ := fiber.mp e
    have hd : u.val.1.val ∘ σ ∈ d.patch := by
      change (act σ u.val).1.val ∈ d.patch
      rw [hσ]
      exact w.property
    obtain ⟨rfl,eq⟩ := c.sorted_unique u.val.1 u.property ht hc.symm σ d hd
    exact ⟨c,t,ht,hc.symm,eq,hσ⟩
  · rintro ⟨c,t,ht,hc,_,e⟩
    refine ⟨fiber.mpr ⟨_,e⟩,?_⟩
    have eq := (b.singleSplit_iff u.property).mp (hc.symm ▸ c.split ht)
    intro h
    have le : k+2 ≤ (levels u.val.1.val).card := mem_U.mp h
    omega

lemma rays_iff (u : domain b r) :
    chart b r u ∈ Set.range (chart d r) ∧ chart b r u ∉ U n (k+2) r ↔
    ∃ (c : b.Cut) (t : ℝ), 0 < t ∧ b.normal u.val.1.val = c.ray t ∧ d = c.refined := by
  constructor
  · rintro ⟨⟨w,e⟩,out⟩
    obtain ⟨c,t,ht,hc,hd,_⟩ := (intersection_iff u w).mp ⟨e.symm,out⟩
    exact ⟨c,t,ht,hc,hd⟩
  · rintro ⟨c,t,ht,hc,rfl⟩
    let w : domain c.refined r := ⟨act c.shuffle u.val,c.sorted_patch u.property ht hc⟩
    obtain ⟨e,out⟩ := (intersection_iff u w).mpr ⟨c,t,ht,hc,rfl,rfl⟩
    exact ⟨⟨w,e.symm⟩,out⟩

/-- In the lifted chart overlap, the normal map is the second coordinate
of the linear normal equivalence, and labels are simply reindexed. -/
lemma coordinate_change (c : b.Cut) (u : domain b r) (w : domain c.refined r)
    (h : act c.shuffle u.val = w.val) :
    flatten c.refined w =
      ((c.normalEquiv (flatten b u).1).2,(flatten b u).2 ∘ c.shuffle) := by
  change (c.refined.normal w.val.1.val,w.val.2) = _
  rw [← h]
  exact Prod.ext (c.transition_normal _).symm rfl

end IndexGeometry.TOP05.JamesBonds.Charts.Relative
namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative
open JamesSplittingSpec Product Topology
open JointGeometry.Spectra.Specs
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Shrink

namespace Squeeze
open P202Specs.RelativeSingularChains
def pair (n k : ℕ) : Pair.{0} :=
  ⟨TopCat.of (Aug n k 1),{x | value n k 1 x = project n 1 (.inr ())}⟩

def projection (n k : ℕ) : pair n k ⟶ pointedPair (piece n k 1) :=
  ⟨TopCat.ofHom ⟨Relative.mk,mk_quotient.continuous⟩,fun x h => (mk_eq (x := x) (y := .inr ())).mpr h⟩

end Squeeze
end Shrink
end IndexGeometry.TOP05.JamesBonds.Charts.Relative

namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative
open OrdinarySpec Opposite
open P202Specs.RelativeSingularChains (Pair PairMap relativeMap relativeFunctor)
variable {n k : ℕ} (b : Shape n k)

abbrev M := Model b 1
def F : Set (M b) := {v | ∃ i, v.2 i = (Spaces.sphere 1).point}
abbrev MStar := {v : M b // v.1 ≠ 0}
def FStar : Set (MStar b) := Subtype.val ⁻¹' F b

def modelPair : Pair.{0} := ⟨TopCat.of (M b), F b⟩
def modelStarPair : Pair.{0} := ⟨TopCat.of (MStar b), FStar b⟩
def modelInclusion : modelStarPair b ⟶ modelPair b :=
  ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun _ h => h⟩

abbrev modelChains : Ch.{0} := cokernel (relativeMap sing (modelInclusion b))
abbrev modelH (G : Type) [AddCommGroup G] (i : ℤ) :=
  ((contra G).obj (op (modelChains b))).homology i

def sliceAug : modelPair b ⟶ Shrink.Squeeze.pair n k := by
  have h (v : M b) : chart b 1 (insert b v) ∈ U n k 1 :=
    mem_U.mpr (b.lower (insert b v).property)
  exact ⟨TopCat.ofHom ⟨fun v => Sum.inl ⟨chart b 1 (insert b v), h v⟩,
    continuous_inl.comp (((chart_open b 1).continuous.comp (insert_cont b 1)).subtype_mk h)⟩,
    fun v hv => (fat_iff (insert b v).val).mpr hv⟩

def sliceStarAug : modelStarPair b ⟶ Shrink.Squeeze.pair n (k+1) := by
  have h (v : MStar b) : chart b 1 (insert b v.val) ∈ U n (k+1) 1 := by
    apply mem_U.mpr
    apply (b.punctured (insert b v.val).property).mp
    change b.normal (b.liftNormal v.val.1) ≠ 0
    rw [b.normal_lift]
    exact v.property
  exact ⟨TopCat.ofHom ⟨fun v => Sum.inl ⟨chart b 1 (insert b v.val), h v⟩,
    continuous_inl.comp ((((chart_open b 1).continuous.comp (insert_cont b 1)).comp
      continuous_subtype_val).subtype_mk h)⟩,
    fun v hv => (fat_iff (insert b v.val).val).mpr hv⟩

def sliceMap := sliceAug b ≫ Shrink.Squeeze.projection n k
def sliceStarMap := sliceStarAug b ≫ Shrink.Squeeze.projection n (k+1)

lemma slice_step (v : MStar b) :
    step n k 1 ((sliceStarMap b).map v) = (sliceMap b).map v.val := rfl

lemma slice_square :
    relativeMap sing (modelInclusion b) ≫ relativeMap sing (sliceMap b) =
      relativeMap sing (sliceStarMap b) ≫ inclusion n k := by
  let R := relativeFunctor sing
  unfold inclusion push
  change R.map _ ≫ R.map _ = R.map _ ≫ R.map _
  rw [← R.map_comp, ← R.map_comp]
  apply R.congr_map
  exact PairMap.ext _ _ rfl

def slice : modelChains b ⟶ (sequence n k).X₃ :=
  cokernel.map _ _ (relativeMap sing (sliceStarMap b)) (relativeMap sing (sliceMap b))
    (slice_square b)

def shortSpec : Prop :=
  ∀ (n k : ℕ) (G : Type) [AddCommGroup G], (dual n k G).ShortExact

def projectionIsoSpec : Prop :=
  ∀ (n k : ℕ) [NeZero n] (G : Type) [AddCommGroup G],
    isoOnGroups (relativeMap sing (Shrink.Squeeze.projection n k)) G

end IndexGeometry.TOP05.JamesBonds.Charts.Relative
