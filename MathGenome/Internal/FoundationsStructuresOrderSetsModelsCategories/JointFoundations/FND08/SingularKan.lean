import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Simplicial
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.Lattice

noncomputable section
open CategoryTheory Simplicial Convexity
namespace JointFoundations.FND08
universe u
namespace SingularHorn

variable {n : ℕ}
abbrev D (n : ℕ) := StdSimplex ℝ (Fin (n+1))

lemma coord (j : Fin (n+1)) : Continuous (fun t : D n => t.weights j) :=
  (continuous_apply j).comp (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous

def OnHorn (i : Fin (n+1)) (t : D n) : Prop :=
  ∃ j, j ≠ i ∧ t.weights j = 0

theorem retract (i : Fin (n+2)) :
    ∃ r : C(D (n+1), D (n+1)), (∀ t, OnHorn i (r t)) ∧
      ∀ t, OnHorn i t → r t = t := by
  let S := Finset.univ.erase i
  have hs : S.Nonempty := by
    rw [Finset.erase_nonempty (Finset.mem_univ _), ← Finset.one_lt_card_iff_nontrivial]
    simp
  let c (t : D (n+1)) := S.inf' hs (fun j => t.weights j)
  have hc (t) : 0 ≤ c t := Finset.le_inf' hs _ fun j _ => t.nonneg j
  have cc : Continuous c :=
    Continuous.finset_inf'_apply (f := fun j (t : D (n+1)) => t.weights j) hs fun j _ => coord j
  let a (j : Fin (n+2)) (t : D (n+1)) := if j = i then 0 else c t
  have ca (j) : Continuous (a j) := by
    by_cases h : j = i
    · simpa [a, h] using (continuous_const (X := D (n+1)) (y := (0 : ℝ)))
    · simpa [a, h] using cc
  let w (t : D (n+1)) (j : Fin (n+2)) :=
    t.weights j - a j t + if j = i then ∑ k, a k t else 0
  have hw (t) (j) : 0 ≤ w t j := by
    apply add_nonneg
    · apply sub_nonneg.mpr
      unfold a
      split
      · exact t.nonneg j
      · exact Finset.inf'_le (fun k => t.weights k) (show j ∈ S by simp [S, *])
    · split
      · exact Finset.sum_nonneg fun k _ => by unfold a; split <;> simp [hc]
      · exact le_rfl
  have total (t) : ∑ j, w t j = 1 := by
    simp [w, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  let r (t : D (n+1)) : D (n+1) :=
    { weights := Finsupp.equivFunOnFinite.symm (w t)
      nonneg := fun j => by simpa using hw t j
      total := by simpa [Finsupp.sum_fintype] using total t }
  have hr (t j) : (r t).weights j = w t j := by simp [r]
  have cr : Continuous r := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    apply continuous_pi
    intro j
    simp only [Function.comp_apply, hr, w]
    apply ((coord j).sub (ca j)).add
    by_cases h : j = i
    · simp only [ite_eq_left h]
      exact continuous_finsetSum _ fun k _ => ca k
    · simp only [ite_eq_right h]
      exact continuous_const
  refine ⟨⟨r, cr⟩, fun t => ?_, fun t ht => ?_⟩
  · obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_inf' hs (fun j => t.weights j)
    have h := (Finset.mem_erase.mp hj).1
    refine ⟨j,h,?_⟩
    change (r t).weights j = 0
    simp [hr, w, a, h, c, he]
  · obtain ⟨j,hj,hz⟩ := ht
    have h0 : c t = 0 := le_antisymm
      ((Finset.inf'_le (fun k => t.weights k) (show j ∈ S by simp [S,hj])).trans_eq hz) (hc t)
    change r t = t
    ext k
    simp [hr,w,a,h0]

/-- Round down to the last allowed vertex, defaulting to the first. -/
lemma project (S : Finset (Fin (n+1))) (hs : S.Nonempty) :
    ∃ p : ⦋n⦌ ⟶ ⦋n⦌, (∀ x, p x ∈ S) ∧ ∀ x ∈ S, p x = x := by
  let A (x : Fin (n+1)) := insert (S.min' hs) (S.filter (· ≤ x))
  have ha (x) : (A x).Nonempty := Finset.insert_nonempty ..
  let p (x) := (A x).max' (ha x)
  have hp (x) : p x ∈ A x := Finset.max'_mem _ _
  have hm : Monotone p := by
    intro x y h
    apply Finset.le_max'
    have hx := hp x
    simp only [A, Finset.mem_insert, Finset.mem_filter] at hx ⊢
    exact hx.imp_right fun hz => ⟨hz.1,hz.2.trans h⟩
  refine ⟨SimplexCategory.Hom.mk ⟨p,hm⟩, fun x => ?_, fun x hx => ?_⟩
  · change p x ∈ S
    rcases Finset.mem_insert.mp (hp x) with he|he
    · rw [he]; exact Finset.min'_mem _ _
    · exact (Finset.mem_filter.mp he).1
  · change p x = x
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact Finset.min'_le _ _ hx
      · exact (Finset.mem_filter.mp hy).2
    · exact Finset.le_max' _ _ (by simp [A,hx])

variable {T : TopCat.{u}} {i : Fin (n+1)}
abbrev H (i : Fin (n+1)) := (Λ[n,i] : SSet.{u})
variable (f : H i ⟶ Singular.obj T)
def ev {m : ℕ} (x : (H.{u} i) _⦋m⦌) : C(D m,T) :=
  T.toSSetObjEquiv _ (f.app _ x)

lemma ev_map {m d : ℕ} (x : (H.{u} i) _⦋m⦌) (g : ⦋d⦌ ⟶ ⦋m⦌) (t : D d) :
    ev f ((H i).map g.op x) t = ev f x (t.map g) := by
  unfold ev
  rw [CategoryTheory.NatTrans.naturality_apply]
  rfl

abbrev J (i : Fin (n+1)) := {j : Fin (n+1) // j ≠ i}

lemma faceProjection (j : J i) :
    ∃ x : (H.{u} i) _⦋n⦌, ∀ k, k ≠ j.val → x.val k = k := by
  obtain ⟨p,hp,hfix⟩ := project (n := n) (Finset.univ.erase j.val)
    ⟨i, by simp [Ne.symm j.property]⟩
  let y : Δ[n] _⦋n⦌ := SSet.stdSimplex.objEquiv.{u}.symm p
  have hy : y ∈ (Λ[n,i]).obj _ := by
    apply (SSet.mem_horn_iff_notMem_range y i).2
    exact ⟨j.val,j.property,fun ⟨k,hk⟩ => (Finset.mem_erase.mp (hp k)).1 hk⟩
  exact ⟨⟨y,hy⟩, fun k hk => hfix k (by simp [hk])⟩

def face (j : J i) := (faceProjection.{u} j).choose

lemma restrictFace (j : J i) {m : ℕ} (x : (H.{u} i) _⦋m⦌)
    (h : j.val ∉ Set.range x.val) (t : D m) :
    ev f (face j) (t.map x.val) = ev f x t := by
  let g : ⦋m⦌ ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv x.val
  have he : (H i).map g.op (face.{u} j) = x := by
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro k
    exact (faceProjection j).choose_spec (x.val k) (fun hk => h ⟨k,hk⟩)
  exact (ev_map f (face j) g t).symm.trans (by rw [he])

lemma agree (j k : J i) (t : D n) (hj : t.weights j.val = 0) (hk : t.weights k.val = 0) :
    ev f (face j) t = ev f (face k) t := by
  let S := (Finset.univ.erase j.val).erase k.val
  obtain ⟨p,hp,hfix⟩ := project (n := n) S ⟨i, by simp [S,Ne.symm j.property,Ne.symm k.property]⟩
  obtain ⟨s,rfl⟩ : t ∈ Set.range (StdSimplex.map p) := by
    apply (StdSimplex.mem_range_map_iff _ _).2
    intro a ha
    by_cases h : a = j.val
    · exact h.symm ▸ hj
    by_cases h' : a = k.val
    · exact h'.symm ▸ hk
    exact (ha ⟨a,hfix a (by simp [S,h,h'])⟩).elim
  let y : Δ[n] _⦋n⦌ := SSet.stdSimplex.objEquiv.{u}.symm p
  have aj : j.val ∉ Set.range y :=
    fun ⟨a,ha⟩ => (Finset.mem_erase.mp (Finset.mem_erase.mp (hp a)).2).1 ha
  have ak : k.val ∉ Set.range y :=
    fun ⟨a,ha⟩ => (Finset.mem_erase.mp (hp a)).1 ha
  let x : (H.{u} i) _⦋n⦌ :=
    ⟨y,(SSet.mem_horn_iff_notMem_range y i).2 ⟨j.val,j.property,aj⟩⟩
  exact (restrictFace f j x aj s).trans (restrictFace f k x ak s).symm

/-- Glue on the closed inverse images of the affine faces under the retraction. -/
lemma extend (r : C(D n,D n)) (hr : ∀ t, OnHorn i (r t))
    (hfix : ∀ t, OnHorn i t → r t = t) :
    ∃ F : C(D n,T), ∀ m (x : (H.{u} i) _⦋m⦌) (t : D m),
      F (t.map x.val) = ev f x t := by
  let A (j : J i) : Set (D n) := fun t => (r t).weights j.val = 0
  have cover (t : D n) : ∃ j, t ∈ A j := by
    obtain ⟨j,hj,h⟩ := hr t
    exact ⟨⟨j,hj⟩,h⟩
  choose index hi using cover
  let F (t : D n) := ev f (face (index t)) (r t)
  have eq (j : J i) (t) (ht : t ∈ A j) : F t = ev f (face j) (r t) :=
    agree f _ _ _ (hi t) ht
  have cf : Continuous F := by
    apply (locallyFinite_of_finite A).continuous
    · exact Set.eq_univ_iff_forall.mpr fun t => Set.mem_iUnion.mpr ⟨index t,hi t⟩
    · intro j
      exact isClosed_eq ((coord j.val).comp r.continuous) continuous_const
    · intro j
      exact ((ev f (face j)).continuous.comp r.continuous).continuousOn.congr (eq j)
  refine ⟨⟨F,cf⟩, fun m x t => ?_⟩
  obtain ⟨j,hj,h⟩ := (SSet.mem_horn_iff_notMem_range x.val i).1 x.property
  have hz := (StdSimplex.mem_range_map_iff x.val (t.map x.val)).1 ⟨t,rfl⟩ j h
  have he := hfix (t.map x.val) ⟨j,hj,hz⟩
  have ht : t.map x.val ∈ A ⟨j,hj⟩ := by
    change (r _).weights j = 0
    rw [he,hz]
  exact (eq ⟨j,hj⟩ _ ht).trans (by rw [he]; exact restrictFace f ⟨j,hj⟩ x h t)

lemma fill {i : Fin (n+2)} (σ : H i ⟶ Singular.obj T) :
    ∃ φ : Δ[n+1] ⟶ Singular.obj T, Λ[n+1,i].ι ≫ φ = σ := by
  obtain ⟨r,hr,hfix⟩ := retract i
  obtain ⟨F,hF⟩ := extend σ r hr hfix
  let y : (Singular.obj T) _⦋n+1⦌ := (T.toSSetObjEquiv _).symm F
  refine ⟨SSet.yonedaEquiv.symm y, SSet.horn.hom_ext _ _ ?_⟩
  intro j hj
  apply (T.toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro t
  exact hF n (SSet.horn.face i j hj) t

end SingularHorn

theorem singularKan (T : TopCat.{u}) : IsKanComplex (Singular.obj T) := by
  apply SSet.KanComplex.iff.mpr
  intro n i f hf
  obtain ⟨φ,hφ⟩ := SingularHorn.fill hf.desc
  refine ⟨φ, fun j hj => ?_⟩
  rw [← SSet.horn.ι_ι i j hj, Category.assoc, hφ, hf.ι_desc]

end JointFoundations.FND08
