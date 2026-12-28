import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Unary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CellTopology
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ContStep
import Batteries.Tactic.OpenPrivate

open FirstOrder Set Filter Topology
universe u v w
namespace JointFoundations.FND03
open private add add_base add_last add_self add_cont base_cont from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CellTopology
open Unary
namespace Cont
set_option linter.unusedSectionVars false
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] {A : Set M}
  {ι : Type} {n m : ℕ} {D : Set (Power M n)} {f : Power M n → M}

lemma exV {R : (ι → M) → Power M n → Prop}
    (h : Form L A (fun v : ι ⊕ Fin n → M => R (v ∘ Sum.inl) (v ∘ Sum.inr))) :
    Form L A (fun v => ∃ x, R v x) := Definable.exists_of_finite h
lemma allV {R : (ι → M) → Power M n → Prop}
    (h : Form L A (fun v : ι ⊕ Fin n → M => R (v ∘ Sum.inl) (v ∘ Sum.inr))) :
    Form L A (fun v => ∀ x, R v x) := Definable.forall_of_finite h
lemma eachF {R : (ι → M) → Fin n → Prop} (h : ∀ i, Form L A (fun v => R v i)) :
    Form L A (fun v => ∀ i, R v i) := by
  unfold Form
  rw [Set.ofPred_forall]
  exact definable_iInter_of_finite h

lemma scalarF (hf : DefScalar L A D f) (i : Fin n → ι) (j : ι) :
    Form L A (fun v => v ∘ i ∈ D ∧ v j = f (v ∘ i)) := by
  have h := Definable.preimage_comp (add i j) hf
  unfold Form
  convert h using 1
  ext v
  have e : baseTuple (v ∘ add i j) = v ∘ i := by funext k; simp [baseTuple,add]
  simp [scalarGraph,e]

lemma dom (hf : DefScalar L A D f) : A.Definable L D := by
  have h : Form L A (fun x : Power M n => ∃ y, x ∈ D ∧ y = f x) := by
    apply exF
    exact scalarF hf Sum.inl _
  simp only [exists_and_left,exists_eq,and_true] at h
  exact h

variable [LinearOrder M] [TopologicalSpace M] [OrderTopology M]

/-- A neighborhood test with parameters is definable by quantifying the two corners of a box. -/
lemma nearF (o : OMinimal L M) (i : Fin n → ι) (R : (ι → M) → Power M n → Prop)
    (h : Form L A (fun v : ι ⊕ Fin n → M => R (v ∘ Sum.inl) (v ∘ Sum.inr))) :
    Form L A (fun v => {y | R v y} ∈ 𝓝 (v ∘ i)) := by
  have := o.1.2.2.1
  have := o.1.2.2.2.1
  have e (v : ι → M) : {y | R v y} ∈ 𝓝 (v ∘ i) ↔
      ∃ a b : Power M n, (∀ j, a j < v (i j) ∧ v (i j) < b j) ∧
      ∀ y, (∀ j, a j < y j ∧ y j < b j) → R v y := by
    rw [nhds_pi]
    constructor
    · intro k
      obtain ⟨I,_,t,ht,hs⟩ := Filter.mem_pi.mp k
      choose a b hab hsub using fun j => mem_nhds_iff_exists_Ioo_subset.mp (ht j)
      exact ⟨a,b,hab,fun y hy => hs (fun j _ => hsub j (hy j))⟩
    · rintro ⟨a,b,hx,hy⟩
      exact mem_of_superset (pi_mem_pi (s := fun j => Ioo (a j) (b j)) (finite_univ)
        (fun j _ => Ioo_mem_nhds (hx j).1 (hx j).2)) (fun y k => hy y (fun j => k j trivial))
  simp_rw [e]
  apply exV
  apply exV
  apply conjF
  · apply eachF
    intro j
    exact conjF (ltF o _ _) (ltF o _ _)
  apply allV
  apply impF
  · apply eachF
    intro j
    exact conjF (ltF o _ _) (ltF o _ _)
  exact Definable.preimage_comp (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr) h

def tube (D : Set (Power M n)) (f : Power M n → M) (x : Power M n) (l r : M) :=
  ∃ t, (x ∈ D ∧ t = f x) ∧ l < t ∧ t < r

lemma tubeF (o : OMinimal L M) (hf : DefScalar L A D f) (i : Fin n → ι) (j k : ι) :
    Form L A (fun v => tube D f (v ∘ i) (v j) (v k)) := by
  unfold tube
  apply exF
  exact conjF (scalarF hf (Sum.inl ∘ i) _) (conjF (ltF o _ _) (ltF o _ _))

/-- The map p replaces selected coordinates by y. Taking all coordinates gives ordinary continuity, and replacing the base gives horizontal continuity. -/
lemma locus (o : OMinimal L M) (hf : DefScalar L A D f) (hd : IsOpen D)
    (i : Fin m → Fin n) (s : Fin n → Fin n ⊕ Fin m)
    (p : Power M n → Power M m → Power M n)
    (ep : ∀ x y, p x y = Sum.elim x y ∘ s) (ex : ∀ x, p x (x ∘ i) = x)
    (cp : ∀ x, Continuous (p x)) :
    A.Definable L {x | x ∈ D ∧ ContinuousAt (f ∘ p x) (x ∘ i)} := by
  have := o.1.2.2.1
  have := o.1.2.2.2.1
  have h : Form L A (fun x : Power M n => ∀ l r, tube D f x l r →
      {y | tube D f (p x y) l r} ∈ 𝓝 (x ∘ i)) := by
    apply allF
    apply allF
    apply impF
    · exact tubeF o hf (Sum.inl ∘ Sum.inl) _ _
    apply nearF o (Sum.inl ∘ Sum.inl ∘ i)
      (fun v y => tube D f (p (v ∘ Sum.inl ∘ Sum.inl) y) (v (.inl (.inr ()))) (v (.inr ())))
    have e (v : ((Fin n ⊕ Unit) ⊕ Unit) ⊕ Fin m → M) :
        p (v ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inr) =
        v ∘ Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr ∘ s := by
      rw [ep]
      funext j
      simp only [Function.comp_apply]
      cases s j <;> rfl
    simp_rw [show ∀ v : ((Fin n ⊕ Unit) ⊕ Unit) ⊕ Fin m → M,
      p ((v ∘ Sum.inl) ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inr) = _ from e]
    exact tubeF o hf _ _ _
  unfold Form at h
  convert (dom hf).inter h using 1
  ext x
  simp only [mem_inter_iff,mem_ofPred_eq,and_congr_right_iff]
  intro hx
  constructor
  · rintro hc l r ⟨_,⟨_,rfl⟩,ht⟩
    have h1 := (cp x).continuousAt (x := x ∘ i) (hd.mem_nhds (show p x (x ∘ i) ∈ D by rwa [ex]))
    have h2 := hc.preimage_mem_nhds (t := Ioo l r) (by
      simp only [Function.comp_apply,ex]
      exact Ioo_mem_nhds ht.1 ht.2)
    exact mem_of_superset (inter_mem h1 h2) fun y hy => ⟨_,⟨hy.1,rfl⟩,hy.2⟩
  · intro hr
    apply tendsto_def.mpr
    intro S hs
    simp only [Function.comp_apply,ex] at hs
    obtain ⟨l,r,hy,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
    apply mem_of_superset (hr l r ⟨_,⟨hx,rfl⟩,hy⟩)
    rintro y ⟨_,⟨_,rfl⟩,ht⟩
    exact sub ht

lemma contDef (o : OMinimal L M) (hf : DefScalar L A D f) (hd : IsOpen D) :
    A.Definable L {x | x ∈ D ∧ ContinuousAt f x} :=
  locus o hf hd id Sum.inr (fun _ => id) (fun _ _ => rfl) (fun _ => rfl) (fun _ => continuous_id)

lemma sliceF (hf : DefScalar L A D f) (a : Power M m) (i : Fin n → Fin m ⊕ ι)
    (j : ι) : Form L univ (fun v : ι → M =>
      Sum.elim a v ∘ i ∈ D ∧ v j = f (Sum.elim a v ∘ i)) := by
  have h : Form L univ (fun v : ι → M => ∃ b : Power M m, (∀ k, b k ∈ ({a k} : Set M)) ∧
      Sum.elim b v ∘ i ∈ D ∧ v j = f (Sum.elim b v ∘ i)) := by
    apply exV
    apply conjF
    · apply eachF
      intro k
      exact unaryF (Definable.singleton_of_mem L (mem_univ (a k))) _
    have e (v : ι ⊕ Fin m → M) :
        Sum.elim (v ∘ Sum.inr) (v ∘ Sum.inl) ∘ i = v ∘ Sum.swap ∘ i := by
      funext k
      simp only [Function.comp_apply]
      cases i k <;> rfl
    simp_rw [e]
    exact scalarF (A := univ) (D := D) (f := f) (Definable.mono hf (subset_univ _)) _ _
  simpa only [mem_singleton_iff,← funext_iff,exists_eq_left] using h

lemma addC {X : Type*} [TopologicalSpace X] {p : X → Power M m} {q : X → M}
    (hp : Continuous p) (hq : Continuous q) : Continuous (fun x => add (p x) (q x)) :=
  continuousOn_univ.mp (add_cont hp.continuousOn hq.continuousOn)

variable {E : Set (Power M (m+1))} {g : Power M (m+1) → M}
def vert (g : Power M (m+1) → M) (z : Power M m) (t : M) := g (add z t)
def hor (g : Power M (m+1) → M) (t : M) (z : Power M m) := g (add z t)
def vd (E : Set (Power M (m+1))) (z : Power M m) := {t | add z t ∈ E}
def hd (E : Set (Power M (m+1))) (t : M) := {z | add z t ∈ E}

lemma vgraph (hf : DefScalar L A E g) (z : Power M m) :
    (univ : Set M).Definable₂ L (UnaryGraph (vd E z) (vert g z)) := by
  have h := sliceF hf z (add Sum.inl (Sum.inr (0 : Fin 2))) 1
  have e (v : Fin 2 → M) :
      Sum.elim z v ∘ add Sum.inl (Sum.inr (0 : Fin 2)) = add z (v 0) := by
    funext i
    cases i using Fin.lastCases <;> simp [add]
  simp_rw [e] at h
  exact h

lemma hgraph (hf : DefScalar L A E g) (t : M) :
    DefScalar L univ (hd E t) (hor g t) := by
  let i : Fin (m+1) → Fin 1 ⊕ Fin (m+1) := add (Sum.inr ∘ Fin.castSucc) (Sum.inl 0)
  have h := sliceF hf (fun _ => t) i (Fin.last m)
  have e (v : Power M (m+1)) :
      Sum.elim (fun _ => t) v ∘ i = add (baseTuple v) t := by
    funext j
    cases j using Fin.lastCases <;> simp [i,add,baseTuple]
  simp_rw [e] at h
  exact h

def H (E : Set (Power M (m+1))) (g : Power M (m+1) → M) :=
  {x | x ∈ E ∧ ContinuousAt (hor g (x (Fin.last m))) (baseTuple x)}

lemma Hdef (o : OMinimal L M) (hf : DefScalar L A E g) (he : IsOpen E) :
    A.Definable L (H E g) := by
  apply locus o hf he Fin.castSucc (add Sum.inr (Sum.inl (Fin.last m)))
    (fun x y => add y (x (Fin.last m)))
  · intro x y
    funext j
    cases j using Fin.lastCases <;> simp [add]
  · exact add_self
  · intro x
    exact addC continuous_id continuous_const

def V (E : Set (Power M (m+1))) (g : Power M (m+1) → M) (c : Ordering) :=
  {x | ∃ a b, (a < x (Fin.last m) ∧ x (Fin.last m) < b) ∧
    ∀ y, a < y → y < b → ∀ z, a < z → z < b → y < z →
      Color (vd E (baseTuple x)) (vert g (baseTuple x)) c y z}

lemma vgF (hf : DefScalar L A E g) (i : Fin m → ι) (j k : ι) :
    Form L A (fun v => v j ∈ vd E (v ∘ i) ∧ v k = vert g (v ∘ i) (v j)) := by
  have h := scalarF hf (add i j) k
  have e (v : ι → M) : v ∘ add i j = add (v ∘ i) (v j) := by
    funext a
    cases a using Fin.lastCases <;> simp [add]
  simp_rw [e] at h
  exact h

lemma vcF (o : OMinimal L M) (hf : DefScalar L A E g) (c : Ordering)
    (i : Fin m → ι) (j k : ι) :
    Form L A (fun v => Color (vd E (v ∘ i)) (vert g (v ∘ i)) c (v j) (v k)) := by
  have h : Form L A (fun v : ι → M => ∃ x y,
      (v j ∈ vd E (v ∘ i) ∧ x = vert g (v ∘ i) (v j)) ∧
      (v k ∈ vd E (v ∘ i) ∧ y = vert g (v ∘ i) (v k)) ∧ compare x y = c) := by
    apply exF
    apply exF
    exact conjF (vgF hf (Sum.inl ∘ Sum.inl ∘ i) _ _)
      (conjF (vgF hf (Sum.inl ∘ Sum.inl ∘ i) _ _) (cmpF o c _ _))
  simpa only [and_assoc, exists_and_left, exists_eq_left,Color] using h

lemma Vdef (o : OMinimal L M) (hf : DefScalar L A E g) (c : Ordering) :
    A.Definable L (V E g c) := by
  change Form L A (fun x : Power M (m+1) => x ∈ V E g c)
  simp only [V,mem_ofPred_eq]
  repeat' first | exact vcF o hf c (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Fin.castSucc) _ _ | apply exF | apply conjF | apply allF | apply impF | exact ltF o _ _

variable {P : Set (Set (Power M n))} {C S U : Set (Power M n)}

lemma part (hp : Cylindrical L A P) : PartitionByCells L A P := by
  cases n with
  | zero => exact hp
  | succ n => exact hp.1

lemma inside (hp : Cylindrical L A P) (hc : C ∈ P) (hs : Compatible P S)
    {x} (hx : x ∈ C) (hy : x ∈ S) : C ⊆ S := by
  obtain ⟨Q,hq,rfl⟩ := hs
  obtain ⟨T,ht,hxt⟩ := mem_sUnion.mp hy
  have e : C = T := by
    by_contra hn
    exact disjoint_left.mp ((part hp).2.2.1 hc (hq ht) hn) hx hxt
  exact e.symm ▸ subset_sUnion_of_mem ht

lemma openCell (o : OMinimal L M) (hp : Cylindrical L A P)
    (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ C ∈ P, IsOpen C ∧ (C ∩ U).Nonempty := by
  let Q := {C ∈ P | ¬ IsOpen C}
  have hf : Q.Finite := (part hp).1.subset (fun _ h => h.1)
  have hn : IsNowhereDense (⋃₀ Q) := by
    have := hf.fintype
    rw [sUnion_eq_iUnion]
    apply IsNowhereDense.iUnion
    intro T
    obtain ⟨F,hF⟩ := (part hp).2.2.2 T.val T.property.1
    obtain ⟨_,_,_,ho,hd⟩ := cellTopology o hF
    exact hd (fun he => T.property.2 (ho he))
  obtain ⟨x,hx⟩ := hne
  by_contra h
  have hnot : x ∉ interior (closure (⋃₀ Q)) := by rw [hn]; simp
  apply hnot
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (hu.mem_nhds hx)
  intro y hy
  obtain ⟨T,ht,hyt⟩ := mem_sUnion.mp (show y ∈ ⋃₀ P by rw [(part hp).2.1]; trivial)
  exact subset_closure (mem_sUnion.mpr ⟨T,⟨ht,fun ho => h ⟨T,ht,ho,y,hyt,hy⟩⟩,hyt⟩)

lemma hit (o : OMinimal L M) (d : decompositionAt L A n) (hf : DefScalar L A D f)
    (hu : IsOpen U) (hne : U.Nonempty) (sub : U ⊆ D) :
    ∃ x ∈ U, ContinuousAt f x := by
  obtain ⟨P,hp,_,k⟩ := d ∅ {(D,f)} finite_empty (finite_singleton _)
    (by simp) (by simpa)
  obtain ⟨T,ht,ho,x,hx,hy⟩ := openCell o hp hu hne
  obtain ⟨hs,hc⟩ := k (D,f) rfl
  exact ⟨x,hy,(hc T ht (inside hp ht hs hx (sub hy))).continuousAt (ho.mem_nhds hx)⟩

lemma rectangle [NoMinOrder M] [NoMaxOrder M] {T : Set (Power M (m+1))}
    (ht : IsOpen T) (hne : T.Nonempty) :
    ∃ B : Set (Power M m), IsOpen B ∧ B.Nonempty ∧
      ∃ a b : M, a < b ∧ ∀ z ∈ B, ∀ r ∈ Ioo a b, add z r ∈ T := by
  obtain ⟨x,hx⟩ := hne
  have h : IsOpen {p : Power M m × M | add p.1 p.2 ∈ T} :=
    ht.preimage (addC continuous_fst continuous_snd)
  obtain ⟨B,J,hB,hJ,hb,hj,sub⟩ := isOpen_prod_iff.mp h (baseTuple x) (x (Fin.last m))
    (show add (baseTuple x) (x (Fin.last m)) ∈ T by rwa [add_self])
  obtain ⟨a,b,hr,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hj)
  exact ⟨B,hB,⟨_,hb⟩,a,b,hr.1.trans hr.2,fun z hz r hr => sub (mk_mem_prod hz (hs hr))⟩

lemma sandwiched {u : M → M} {c : Ordering} {J : Set M} (h : UniformComparison u c J)
    {a b l r t : M} (ha : a ∈ J) (hb : b ∈ J) (ht : t ∈ J) (at' : a < t) (tb : t < b)
    (hl : u a ∈ Ioo l r) (hr : u b ∈ Ioo l r) : u t ∈ Ioo l r := by
  have h1 := h a ha t ht at'
  have h2 := h t ht b hb tb
  cases c with
  | lt => exact ⟨hl.1.trans (compare_lt_iff_lt.mp h1),(compare_lt_iff_lt.mp h2).trans hr.2⟩
  | eq => rwa [← compare_eq_iff_eq.mp h1]
  | gt => exact ⟨hr.1.trans (compare_gt_iff_gt.mp h2),(compare_gt_iff_gt.mp h1).trans hl.2⟩

lemma squeeze [NoMinOrder M] [NoMaxOrder M] [DenselyOrdered M]
    {B : Set (Power M m)} {a b : M} {c : Ordering} {z : Power M m} {t : M}
    (hz : B ∈ 𝓝 z) (ht : t ∈ Ioo a b)
    (mono : ∀ y ∈ B, UniformComparison (vert g y) c (Ioo a b))
    (hh : ∀ r ∈ Ioo a b, ContinuousAt (hor g r) z)
    (hv : ContinuousAt (vert g z) t) : ContinuousAt g (add z t) := by
  apply tendsto_def.mpr
  intro S hs
  obtain ⟨l,r,hx,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  have hv' := hv.preimage_mem_nhds (t := Ioo l r) (Ioo_mem_nhds hx.1 hx.2)
  obtain ⟨p,q,ht',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhds ht.1 ht.2) hv')
  obtain ⟨s,ps,st⟩ := exists_between ht'.1
  obtain ⟨u,tu,uq⟩ := exists_between ht'.2
  have h₁ := hsub (show s ∈ Ioo p q from ⟨ps,st.trans ht'.2⟩)
  have h₂ := hsub (show u ∈ Ioo p q from ⟨ht'.1.trans tu,uq⟩)
  have hb : ContinuousAt baseTuple (add z t) := base_cont.continuousAt
  rw [ContinuousAt,add_base] at hb
  have hl : ContinuousAt (fun x : Power M (m+1) => x (Fin.last m)) (add z t) :=
    (continuous_apply _).continuousAt
  rw [ContinuousAt,add_last] at hl
  have k (y : M) (hy : y ∈ Ioo a b) (ky : vert g z y ∈ Ioo l r) :=
    (hh y hy).preimage_mem_nhds (t := Ioo l r) (Ioo_mem_nhds ky.1 ky.2)
  filter_upwards [hb hz,hb (k s h₁.1 h₁.2),hb (k u h₂.1 h₂.2),hl (Ioo_mem_nhds st tu)]
    with x hB hs' hu' hx'
  apply sub
  have htx : x (Fin.last m) ∈ Ioo a b :=
    ⟨h₁.1.1.trans hx'.1,hx'.2.trans h₂.1.2⟩
  simpa only [vert,add_self] using sandwiched (mono _ hB) h₁.1 h₂.1 htx hx'.1 hx'.2 hs' hu'

/-- Decompose for the horizontal locus and the three local vertical comparison predicates. On an open cell meeting W, one vertical witness and one horizontal witness suffice by compatibility. Global comparison extends the local direction across the interval in each fiber. -/
lemma denseHit (o : OMinimal L M) (d : ∀ A : Set M, decompositionAt L A m)
    (ds : SetsDecompose L A (m+1)) (hf : DefScalar L A E g) (he : IsOpen E)
    {W : Set (Power M (m+1))} (hw : IsOpen W) (hne : W.Nonempty) (sub : W ⊆ E) :
    ∃ x ∈ W, ContinuousAt g x := by
  obtain ⟨_,dense,lo,hi,_⟩ := o.1
  obtain ⟨Q,hq,k⟩ := ds (insert (H E g) (range (V E g)))
    ((finite_range _).insert _) (by
      rintro S (rfl|⟨c,rfl⟩)
      · exact Hdef o hf he
      · exact Vdef o hf c)
  obtain ⟨T,ht,ho,hn⟩ := openCell o hq hw hne
  obtain ⟨B,hb,⟨z,hz⟩,a,b,ab,hs⟩ := rectangle (ho.inter hw) hn
  have ve (y : Power M m) (hy : y ∈ B) : Ioo a b ⊆ vd E y :=
    fun _ hr => sub (hs y hy _ hr).2
  obtain ⟨s,u,su,hsu,hprep⟩ := monotoneSubinterval o (vgraph hf z) a b ab (ve z hz)
  obtain ⟨t,ht'⟩ := nonempty_Ioo.mpr su
  obtain ⟨c,hc⟩ := hprep.2
  have vt : add z t ∈ V E g c := by
    simp only [V,mem_ofPred_eq,add_last,add_base]
    exact ⟨s,u,ht',fun y sy yu r sr ru yr =>
      ⟨ve z hz (hsu ⟨sy,yu⟩),ve z hz (hsu ⟨sr,ru⟩),hc y ⟨sy,yu⟩ r ⟨sr,ru⟩ yr⟩⟩
  have tv := inside hq ht (k _ (Or.inr (mem_range_self c))) (hs z hz t (hsu ht')).1 vt
  obtain ⟨y,hy,cy⟩ := hit o (d univ) (hgraph hf t) hb ⟨z,hz⟩
    (fun y hy => ve y hy (hsu ht'))
  have yt : add y t ∈ H E g := by
    simp only [H,mem_ofPred_eq,add_last,add_base]
    exact ⟨ve y hy (hsu ht'),cy⟩
  have th := inside hq ht (k _ (mem_insert _ _)) (hs y hy t (hsu ht')).1 yt
  refine ⟨_,(hs z hz t (hsu ht')).2,squeeze (c := c) (hb.mem_nhds hz) (hsu ht') ?_ ?_
    (hprep.1.continuousAt (isOpen_Ioo.mem_nhds ht'))⟩
  · intro w hw'
    apply globalComparison o (vgraph hf w) _ ordConnected_Ioo (ve w hw') c
    intro r hr
    have h := tv (hs w hw' r hr).1
    simp only [V,mem_ofPred_eq,add_last,add_base] at h
    obtain ⟨l,q,hx,hcol⟩ := h
    exact ⟨l,q,hx,fun i hi j hj ij => (hcol i hi.1 hi.2 j hj.1 hj.2 ij).2.2⟩
  · intro r hr
    simpa only [add_last,add_base] using (th (hs z hz r hr).1).2

end Cont
open Cont

theorem denseContinuityStep {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] (o : OMinimal L M)
    {m : ℕ} (_hm : 1 ≤ m) (d : ∀ A : Set M, decompositionAt L A m)
    {A : Set M} (ds : SetsDecompose L A (m+1))
    {D : Set (Power M (m+1))} {f : Power M (m+1) → M}
    (hf : DefScalar L A D f) (hd : IsOpen D) :
    A.Definable L {x | x ∈ D ∧ ContinuousAt f x} ∧
    D ⊆ closure {x | x ∈ D ∧ ContinuousAt f x} := by
  refine ⟨contDef o hf hd,fun x hx => mem_closure_iff.mpr ?_⟩
  intro U hu hxu
  obtain ⟨y,hy,hc⟩ := denseHit o d ds hf hd (hu.inter hd) ⟨x,hxu,hx⟩ inter_subset_right
  exact ⟨y,hy.1,hy.2,hc⟩

namespace Cont
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] {A : Set M} {m n k : ℕ}
    {C D : Set (Power M n)} {f : Power M n → M}

def Cover (L : Language.{u,v}) {M : Type w} [L.Structure M] [TopologicalSpace M]
    (A : Set M) (D : Set (Power M n)) (f : Power M n → M) : Prop :=
  ∃ R : Set (Set (Power M n)), R.Finite ∧
    (∀ T ∈ R, A.Definable L T ∧ ContinuousOn f T) ∧ D ⊆ ⋃₀ R

omit [LinearOrder M] [OrderTopology M] in
lemma singletonCover (h : A.Definable L C) (hc : ContinuousOn f C) : Cover L A C f :=
  ⟨{C},finite_singleton _,by simpa using And.intro h hc,subset_sUnion_of_mem rfl⟩

omit [LinearOrder M] [TopologicalSpace M] [OrderTopology M] in
lemma restrict (hf : DefScalar L A D f) (hc : A.Definable L C) (hs : C ⊆ D) :
    DefScalar L A C f := by
  unfold DefScalar
  convert (Definable.inter hf (hc.preimage_comp Fin.castSucc)) using 1
  ext x
  change (_ ∧ _) ↔ (_ ∧ _) ∧ baseTuple x ∈ C
  exact ⟨fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

omit [LinearOrder M] [TopologicalSpace M] [OrderTopology M] in
/-- Project the restricted graph onto the free coordinates and the output coordinate. The left inverse identifies the resulting graph without adding parameters. -/
lemma transport (hf : DefScalar L A C f) (i : Fin k → Fin n)
    (g : Power M k → Power M n) (hg : ∀ x ∈ C, g (x ∘ i) = x) :
    DefScalar L A ((fun x => x ∘ i) '' C) (f ∘ g) := by
  let j := add (Fin.castSucc ∘ i) (Fin.last n)
  have e (x : Power M (n+1)) : baseTuple (x ∘ j) = baseTuple x ∘ i := by
    funext a
    simp [baseTuple,j,add]
  unfold DefScalar
  convert Definable.image_comp hf j using 1
  ext y
  constructor
  · rintro ⟨⟨x,hx,he⟩,hy⟩
    change x ∘ i = baseTuple y at he
    rw [Function.comp_apply,← he,hg x hx] at hy
    refine ⟨add x (f x),by simp [scalarGraph,hx],?_⟩
    funext a
    cases a using Fin.lastCases with
    | last => simp [j,hy]
    | cast a => simpa [j,add,baseTuple] using congrFun he a
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    change baseTuple (x ∘ j) ∈ _ ∧ (x ∘ j) (Fin.last k) = (f ∘ g) (baseTuple (x ∘ j))
    rw [e,Function.comp_apply (f := f),hg _ hx]
    exact ⟨mem_image_of_mem _ hx,by simpa [j] using hy⟩

lemma glue {P : Set (Set (Power M n))}
    (hp : Cylindrical L A P) (hs : Compatible P D)
    (h : ∀ T ∈ P, T ⊆ D → ∀ F, Cell L A T F → Cover L A T f) :
    Cover L A D f := by
  obtain ⟨Q,hq,e⟩ := hs
  have := ((part hp).1.subset hq).fintype
  have k (t : Q) : Cover L A t.val f := by
    obtain ⟨F,hF⟩ := (part hp).2.2.2 _ (hq t.property)
    exact h _ (hq t.property) (e.symm ▸ subset_sUnion_of_mem t.property) F hF
  unfold Cover at *
  choose R hr hd hs using k
  refine ⟨⋃ t, R t, finite_iUnion hr,?_,?_⟩
  · intro T ht
    obtain ⟨t,ht⟩ := mem_iUnion.mp ht
    exact hd t T ht
  · rw [e]
    intro x hx
    obtain ⟨T,ht,hx⟩ := mem_sUnion.mp hx
    exact sUnion_mono (subset_iUnion R (⟨T,ht⟩ : Q)) (hs ⟨T,ht⟩ hx)

/-- Pull a continuity cover back by the free projection. With no free coordinates the left inverse forces the cell to be a singleton. -/
lemma lowerCover (o : OMinimal L M)
    (d : ∀ k ≤ m, 1 ≤ k → ∀ A : Set M, decompositionAt L A k)
    {T : Set (Power M (m+1))} {F : Set (Fin (m+1))} (hc : Cell L A T F)
    (hn : F ≠ univ) {g : Power M (m+1) → M} (hf : DefScalar L A T g) :
    Cover L A T g := by
  obtain ⟨k,i,hi,hr,_,_,cp,_,r,_,inv⟩ := cellProjection o hc
  let p := fun x : Power M (m+1) => x ∘ i
  have ht := (cellTopology o hc).1
  have left : ∀ x ∈ T, r (x ∘ i) = x := fun _ hx => inv.1 hx
  cases k with
  | zero =>
    apply singletonCover ht
    obtain ⟨z,hz⟩ := (cellTopology o hc).2.1
    apply (continuousOn_const (c := g z)).congr
    intro x hx
    exact congrArg g ((left x hx).symm.trans
      ((congrArg r (Subsingleton.elim _ _)).trans (left z hz)))
  | succ k =>
    have lt := Fintype.card_lt_of_injective_not_surjective i hi.injective
      (fun h => hn (hr.symm.trans (range_eq_univ.mpr h)))
    simp only [Fintype.card_fin] at lt
    have htr := transport hf i r left
    obtain ⟨P,hp,_,h⟩ := d (k+1) (Nat.le_of_lt_succ lt) (Nat.succ_pos _) A
      ∅ {(p '' T,g ∘ r)} finite_empty (finite_singleton _) (by simp) (by simpa using htr)
    obtain ⟨⟨Q,hq,e⟩,cc⟩ := h (p '' T,g ∘ r) rfl
    change p '' T = ⋃₀ Q at e
    refine ⟨(fun U => T ∩ p ⁻¹' U) '' Q, ((part hp).1.subset hq).image _,?_,?_⟩
    · rintro _ ⟨U,hu,rfl⟩
      obtain ⟨G,hG⟩ := (part hp).2.2.2 _ (hq hu)
      refine ⟨ht.inter ((cellTopology o hG).1.preimage_comp i),?_⟩
      have sub : U ⊆ p '' T := e.symm ▸ subset_sUnion_of_mem hu
      have con : ContinuousOn (g ∘ r) U := cc _ (hq hu) sub
      apply (con.comp (show ContinuousOn p (T ∩ p ⁻¹' U) from cp.continuousOn)
        (fun _ hx => hx.2)).congr
      intro x hx
      exact congrArg g (left x hx.1).symm
    · intro x hx
      have hy : p x ∈ p '' T := mem_image_of_mem _ hx
      rw [e] at hy
      obtain ⟨U,hu,hx'⟩ := mem_sUnion.mp hy
      exact mem_sUnion.mpr ⟨_,mem_image_of_mem _ hu,hx,hx'⟩

/-- Refining by the continuity locus puts every open cell in the domain inside that locus by density. The remaining cells have fewer free coordinates. -/
lemma openCover (o : OMinimal L M) (hm : 1 ≤ m)
    (d : ∀ k ≤ m, 1 ≤ k → ∀ A : Set M, decompositionAt L A k)
    (ds : SetsDecompose L A (m+1))
    {T : Set (Power M (m+1))} {g : Power M (m+1) → M}
    (hf : DefScalar L A T g) (ho : IsOpen T) : Cover L A T g := by
  let R := {x | x ∈ T ∧ ContinuousAt g x}
  obtain ⟨hr,hcl⟩ := denseContinuityStep o hm (d m le_rfl hm) ds hf ho
  obtain ⟨P,hp,h⟩ := ds {T,R} ((finite_singleton _).insert _)
    (by simp only [forall_mem_insert,forall_mem_singleton]; exact ⟨dom hf,hr⟩)
  apply glue hp (h T (mem_insert _ _))
  intro U hu sub F hF
  have hd := (cellTopology o hF).1
  by_cases he : F = univ
  · have op := (cellTopology o hF).2.2.2.1 he
    obtain ⟨x,hx⟩ := (cellTopology o hF).2.1
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp (hcl (sub hx)) U op hx
    have ss : U ⊆ R := inside hp hu (h R (by simp)) hy hy'
    exact singletonCover hd (fun z hz => (ss hz).2.continuousWithinAt)
  · exact lowerCover o d hF he (restrict hf hd sub)

lemma anyCover (o : OMinimal L M) (hm : 1 ≤ m)
    (d : ∀ k ≤ m, 1 ≤ k → ∀ A : Set M, decompositionAt L A k)
    (ds : SetsDecompose L A (m+1))
    {T : Set (Power M (m+1))} {g : Power M (m+1) → M}
    (hf : DefScalar L A T g) : Cover L A T g := by
  obtain ⟨P,hp,h⟩ := ds {T} (finite_singleton _) (by simpa using dom hf)
  apply glue hp (h T rfl)
  intro U _ sub F hF
  have ht := cellTopology o hF
  have hu := restrict hf ht.1 sub
  by_cases he : F = univ
  · exact openCover o hm d ds hu (ht.2.2.2.1 he)
  · exact lowerCover o d hF he hu

end Cont

theorem continuityStep {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] (o : OMinimal L M)
    {m : ℕ} (hm : 1 ≤ m)
    (d : ∀ k ≤ m, 1 ≤ k → ∀ A : Set M, decompositionAt L A k)
    {A : Set M} (ds : SetsDecompose L A (m+1)) : decompositionAt L A (m+1) := by
  intro S G hs hg hS hG
  have := hg.fintype
  have k (g : G) := anyCover o hm d ds (hG g.val g.property)
  unfold Cover at k
  choose R hr hd hsub using k
  let B := ⋃ g : G, insert g.val.1 (R g)
  have hb : B.Finite := finite_iUnion (fun g => (hr g).insert _)
  obtain ⟨P,hp,h⟩ := ds (S ∪ B) (hs.union hb) (by
    rintro T (ht|ht)
    · exact hS T ht
    obtain ⟨g,hg⟩ := mem_iUnion.mp ht
    rcases hg with rfl|hg
    · exact dom (hG g.val g.property)
    · exact (hd g T hg).1)
  refine ⟨P,hp,fun T ht => h T (Or.inl ht),?_⟩
  intro g hg
  let j : G := ⟨g,hg⟩
  refine ⟨h g.1 (Or.inr (mem_iUnion.mpr ⟨j,Or.inl rfl⟩)),?_⟩
  intro C hc sub
  obtain ⟨F,hF⟩ := (part hp).2.2.2 C hc
  obtain ⟨x,hx⟩ := (cellTopology o hF).2.1
  obtain ⟨U,hu,hxu⟩ := mem_sUnion.mp (hsub j (sub hx))
  have hu' := h U (Or.inr (mem_iUnion.mpr ⟨j,Or.inr hu⟩))
  exact (hd j U hu).2.mono (inside hp hc hu' hx hxu)

end JointFoundations.FND03
