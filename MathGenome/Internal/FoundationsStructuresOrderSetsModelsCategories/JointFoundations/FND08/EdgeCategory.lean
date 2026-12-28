import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.EdgeCategory

open CategoryTheory SSet Specs.JointFoundations.FND08
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08
universe u
namespace EdgeProof
open Blocks
variable {X Y : SSet.{u}} {x y z : X _⦋0⦌} {n : ℕ}

lemma left_eq (n : ℕ) : left ⦋n⦌ ⦋0⦌ = SimplexCategory.δ (Fin.last (n+1)) := by
  ext j : 3
  change j.castSucc = (Fin.last (n+1)).succAbove j
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last j)]

lemma block_eq (i : Fin (n+2)) :
    block (SimplexCategory.δ i) (𝟙 ⦋0⦌) = SimplexCategory.δ i.castSucc := by
  apply both
  · rw [left_block]
    ext j : 3
    change (i.succAbove j).castSucc = i.castSucc.succAbove j.castSucc
    simp [Fin.castSucc_succAbove_castSucc]
  · rw [right_block, Category.id_comp]
    ext j : 3
    fin_cases j
    change Fin.last (n+2) = i.castSucc.succAbove (Fin.last (n+1))
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))]
    rfl

def raw (a : (MapR x y) _⦋n⦌) : Δ[n+1] ⟶ X := a.val

lemma base (a : (MapR x y) _⦋n⦌) :
    stdSimplex.δ (Fin.last (n+1)) ≫ raw a = SSet.const x := by
  exact (congrArg (fun h => stdSimplex.map h ≫ raw a) (left_eq n)).symm.trans a.property.1

lemma tip (a : (MapR x y) _⦋n⦌) :
    stdSimplex.map (right ⦋n⦌ ⦋0⦌) ≫ raw a = SSet.const y := a.property.2

lemma face (a : (MapR x y) _⦋n+1⦌) (i : Fin (n+2)) :
    raw ((MapR x y).δ i a) = stdSimplex.δ i.castSucc ≫ raw a := by
  exact congrArg (fun h => stdSimplex.map h ≫ raw a) (block_eq i)

lemma raw_inj : Function.Injective (raw (x := x) (y := y) (n := n)) :=
  fun _ _ e => Subtype.ext e

lemma right_zero : right ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by ext j : 3; fin_cases j; rfl

def points (x y : X _⦋0⦌) : Edge x y ≃ (MapR x y) _⦋0⦌ where
  toFun f := ⟨yonedaEquiv.symm f.edge, by
    constructor
    · rw [left_eq]
      change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge = SSet.const x
      simp
    · rw [right_zero]
      change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge = SSet.const y
      simp⟩
  invFun a := Edge.mk (yonedaEquiv (raw a)) (by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
    simpa using base a) (by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
    have e := tip a
    rw [right_zero] at e
    simpa using! e)
  left_inv f := Edge.ext (Equiv.apply_symm_apply _ _)
  right_inv a := raw_inj (Equiv.symm_apply_apply _ _)

lemma makePoint (a : Δ[n+1] ⟶ X) (h : stdSimplex.δ (Fin.last (n+1)) ≫ a = SSet.const x)
    (e : stdSimplex.map (right ⦋n⦌ ⦋0⦌) ≫ a = SSet.const y) :
    ∃ t : (MapR x y) _⦋n⦌, raw t = a := by
  exact ⟨⟨a, (congrArg (fun k => stdSimplex.map k ≫ a) (left_eq n)).trans h, e⟩, rfl⟩

lemma tip_of_face (a : Δ[n+2] ⟶ X) (i : Fin (n+2)) (t : (MapR x y) _⦋n⦌)
    (e : stdSimplex.δ i.castSucc ≫ a = raw t) :
    stdSimplex.map (right ⦋n+1⦌ ⦋0⦌) ≫ a = SSet.const y := by
  have h := tip t
  rw [← e, ← Category.assoc] at h
  have q : right ⦋n⦌ ⦋0⦌ ≫ SimplexCategory.δ i.castSucc = right ⦋n+1⦌ ⦋0⦌ := by
    rw [← block_eq, right_block, Category.id_comp]
  rw [← q, Functor.map_comp, Category.assoc]
  exact h

lemma paths (f g : Edge x y) :
    π₀Rel (points x y f) (points x y g) ↔ Nonempty (Edge.CompStruct (.id x) g f) := by
  constructor
  · rintro ⟨p⟩
    refine ⟨Edge.CompStruct.mk (SSet.yonedaEquiv (raw p.edge)) ?_ ?_ ?_⟩
    all_goals
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
    · rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm]
      simpa using! base p.edge
    · exact (face p.edge 0).symm.trans (congrArg raw p.tgt_eq)
    · exact (face p.edge 1).symm.trans (congrArg raw p.src_eq)
  · rintro ⟨c⟩
    let a := SSet.yonedaEquiv.symm c.simplex
    have h₀ : stdSimplex.δ (0 : Fin 3) ≫ a = raw (points x y g) := by
      unfold a
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀]
      rfl
    have h₂ : stdSimplex.δ (2 : Fin 3) ≫ a = SSet.const x := by
      unfold a
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂, Edge.id_edge,
        ← stdSimplex.σ_comp_yonedaEquiv_symm]
      simp
    obtain ⟨t, ht⟩ := makePoint (n := 1) a h₂ (tip_of_face a 0 _ h₀)
    refine ⟨Edge.mk t (raw_inj ?_) (raw_inj ?_)⟩
    · rw [face, ht]
      change stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm c.simplex = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁]
      rfl
    · rw [face, ht]
      exact h₀

variable {i : Fin (n+2)} (a : (Λ[n+1,i] : SSet) ⟶ MapR x y)

def side (j : Fin (n+2)) (hj : j ≠ i) : (MapR x y) _⦋n⦌ :=
  SSet.yonedaEquiv (horn.ι i j hj ≫ a)

def fan (j : Fin (n+3)) (hj : j ≠ i.castSucc) : Δ[n+1] ⟶ X :=
  if h : j = Fin.last (n+2) then SSet.const x else
    raw (side a (j.castPred h) (by intro e; apply hj; rw [← e, Fin.castSucc_castPred]))

lemma fan_cast (j : Fin (n+2)) (hj : j.castSucc ≠ i.castSucc) :
    fan a j.castSucc hj = raw (side a j (by simpa using hj)) := by
  simp [fan]

lemma compatible : horn.IsCompatible (fan a) := by
  rw [horn.isCompatible_iff]
  intro j k hj hk h
  obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt h)
  rw [fan_cast]
  by_cases e : k = Fin.last (n+2)
  · subst k
    rw [show fan a (Fin.last (n+2)) hk = SSet.const x by simp [fan], comp_const]
    exact base _
  obtain ⟨k, rfl⟩ := k.eq_castSucc_of_ne_last e
  rw [fan_cast]
  have lt := Fin.castSucc_lt_castSucc_iff.mp h
  cases n with
  | zero => simp at hj hk; omega
  | succ n =>
    have c := (horn.isCompatible_iff _).mp (horn.IsCompatible.of_hom a) j k
      (by simpa using hj) (by simpa using hk) lt
    apply_fun SSet.yonedaEquiv at c
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at c
    have d := congrArg raw c
    rw [face, face] at d
    exact d

end EdgeProof
open EdgeProof

theorem mapR_rightHorns : RightHorns.{u} := by
  intro X inst x y n i hi a
  obtain ⟨φ, hφ⟩ := (compatible a).exists_desc
  obtain ⟨b, rfl⟩ := Quasicategory.hornFilling (show 0 < i.castSucc from hi)
    (Fin.castSucc_lt_last i) φ
  have faces (j : Fin (n+2)) (hj : j ≠ i) :
      stdSimplex.δ j.castSucc ≫ b = raw (side a j hj) := by
    have e := hφ j.castSucc (by simpa using hj)
    rw [fan_cast, ← Category.assoc, horn.ι_ι] at e
    exact e
  have h := hφ (Fin.last (n+2)) (Fin.castSucc_lt_last i).ne'
  rw [← Category.assoc, horn.ι_ι, fan, dite_eq_left rfl] at h
  obtain ⟨t, ht⟩ := makePoint b h (tip_of_face b 0 _ (faces 0 hi.ne))
  refine ⟨SSet.yonedaEquiv.symm t, horn.hom_ext' ?_⟩
  intro j hj
  rw [← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply raw_inj
  rw [face, ht, faces j hj]
  rfl

namespace EdgeProof
variable {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] {x y z : X _⦋0⦌}

lemma triangle (f : Edge x y) (g : Edge y z) (h : Edge x z) :
    Nonempty (Edge.CompStruct f g h) ↔ edgeClass f ≫ edgeClass g = edgeClass h :=
  Truncated.Edge.CompStruct.nonempty_iff (f := f.toTruncated) (g := g.toTruncated)
    (h := h.toTruncated)

lemma path_eq (f g : Edge x y) :
    π₀Rel (points x y f) (points x y g) ↔ edgeClass f = edgeClass g := by
  rw [paths, triangle, show edgeClass (Edge.id x) = 𝟙 (vertex x) from rfl, Category.id_comp,
    eq_comm]

lemma surj : Function.Surjective (edgeClass (x := x) (y := y)) := by
  intro f
  obtain ⟨g, rfl⟩ := Truncated.HomotopyCategory₂.homMk_surjective
    (A := (truncation 2).obj X) (x := x) (y := y) f
  exact ⟨Edge.ofTruncated g, rfl⟩

def descend (x y : X _⦋0⦌) : π₀ (MapR x y) → (vertex x ⟶ vertex y) :=
  π₀.lift (fun t => edgeClass ((points x y).symm t)) (by
    intro a b e
    apply (path_eq _ _).mp
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ⟨e⟩)

lemma rep (f : Edge x y) : descend x y (π₀.mk (points x y f)) = edgeClass f := by
  simp [descend]

omit [Quasicategory X] in
lemma reps : Function.Surjective (fun f : Edge x y => π₀.mk (points x y f)) :=
  π₀.mk_surjective.comp (points x y).surjective

def components (x y : X _⦋0⦌) : π₀ (MapR x y) ≃ (vertex x ⟶ vertex y) :=
  Equiv.ofBijective (descend x y) (by
    constructor
    · intro a b
      obtain ⟨f, rfl⟩ := reps a
      obtain ⟨g, rfl⟩ := reps b
      dsimp only
      rw [rep, rep]
      intro h
      exact π₀.sound ((path_eq f g).mpr h).some
    · intro a
      obtain ⟨f, rfl⟩ := surj a
      exact ⟨_, rep f⟩)

def push (p : X ⟶ Y) (f : vertex x ⟶ vertex y) :
    vertex (p.app _ x) ⟶ vertex (p.app _ y) :=
  components _ _ (mapπ₀ (MapRPost x y p) ((components x y).symm f))

lemma push_class (p : X ⟶ Y) (f : Edge x y) :
    push p (edgeClass f) = edgeClass (f.map p) := by
  have h : components x y (π₀.mk (points x y f)) = edgeClass f := rep _
  unfold push
  rw [← h, Equiv.symm_apply_apply, mapπ₀_mk]
  have e : (MapRPost x y p).app _ (points x y f) = points _ _ (f.map p) := by
    apply raw_inj
    change 𝟙 _ ≫ SSet.yonedaEquiv.symm f.edge ≫ p =
      SSet.yonedaEquiv.symm (p.app _ f.edge)
    rw [Category.id_comp]
    rw [SSet.yonedaEquiv_symm_comp]
  rw [e]
  exact rep _

lemma push_comp (p : X ⟶ Y) (a : vertex x ⟶ vertex y) (b : vertex y ⟶ vertex z) :
    push p (a ≫ b) = push p a ≫ push p b := by
  obtain ⟨f, rfl⟩ := surj a
  obtain ⟨g, rfl⟩ := surj b
  obtain ⟨h, e⟩ := surj (edgeClass f ≫ edgeClass g)
  have c := ((triangle f g h).mpr e.symm).some
  rw [← e, push_class, push_class, push_class]
  exact ((triangle _ _ _).mp ⟨c.map p⟩).symm

end EdgeProof
namespace EdgeProof
variable {X : SSet.{u}} {x y : X _⦋0⦌}

lemma outer (f : Edge x y)
    (fill : ∀ a : (Λ[2,2] : SSet) ⟶ X, ∃ b : Δ[2] ⟶ X, a = Λ[2,2].ι ≫ b) :
    ∃ g : Edge y x, Nonempty (Edge.CompStruct g f (.id y)) := by
  obtain ⟨a, h₁, h₀⟩ := horn₂₂.isPushout.exists_desc
    (SSet.yonedaEquiv.symm (Edge.id y).edge) (SSet.yonedaEquiv.symm f.edge)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
      Edge.tgt_eq, Edge.tgt_eq])
  obtain ⟨b, rfl⟩ := fill a
  have e₁ : stdSimplex.δ (1 : Fin 3) ≫ b = SSet.yonedaEquiv.symm (Edge.id y).edge := by
    simpa [horn₂₂.ι₀₂, ← Category.assoc] using h₁
  have e₀ : stdSimplex.δ (0 : Fin 3) ≫ b = SSet.yonedaEquiv.symm f.edge := by
    simpa [horn₂₂.ι₁₂, ← Category.assoc] using h₀
  let t := SSet.yonedaEquiv b
  have d₀ : X.δ 0 t = f.edge := by
    unfold t
    rw [← stdSimplex.yonedaEquiv_δ_comp, e₀, Equiv.apply_symm_apply]
  have d₁ : X.δ 1 t = (Edge.id y).edge := by
    unfold t
    rw [← stdSimplex.yonedaEquiv_δ_comp, e₁, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (X.δ 2 t) ?_ ?_, ⟨Edge.CompStruct.mk t rfl d₀ d₁⟩⟩
  · have e : X.δ 1 (X.δ 2 t) = X.δ 1 (X.δ 1 t) :=
      ConcreteCategory.congr_hom (X.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl) t
    rw [e, d₁, Edge.src_eq]
  · have e : X.δ 0 (X.δ 2 t) = X.δ 1 (X.δ 0 t) :=
      ConcreteCategory.congr_hom (X.δ_comp_δ (n := 0) (i := 0) (j := 1) (by decide)) t
    rw [e, d₀, Edge.src_eq]

lemma leftInverse [KanComplex X] (a : vertex x ⟶ vertex y) :
    ∃ b : vertex y ⟶ vertex x, b ≫ a = 𝟙 _ := by
  obtain ⟨f, rfl⟩ := surj a
  obtain ⟨g, h⟩ := outer f (fun t => KanComplex.hornFilling t)
  exact ⟨edgeClass g, (triangle _ _ _).mp h⟩

lemma invertible [KanComplex X] (a : vertex x ⟶ vertex y) : IsIso a := by
  obtain ⟨b, h⟩ := leftInverse a
  obtain ⟨c, k⟩ := leftInverse b
  have e : c = a := by
    calc
      c = c ≫ (b ≫ a) := by rw [h, Category.comp_id]
      _ = a := by rw [← Category.assoc, k, Category.id_comp]
  exact ⟨b, e ▸ k, h⟩
end EdgeProof

def edgeTheory : EdgeTheory.{u} where
  points := points
  points_val _ := rfl
  paths := paths
  reverse := by
    intro X inst x y a b r
    obtain ⟨g, _⟩ := outer r.some (mapR_rightHorns x y (n := 1) (i := 2) (by decide))
    exact ⟨g⟩
  components := components
  represents := rep
  unit _ := rfl
  triangle := triangle
  groupoid := by
    rintro X inst ⟨x⟩ ⟨y⟩ f
    exact invertible (x := x) (y := y) f
  push := by intro X Y i j p x y; exact push p
  push_class := by intro X Y i j p x y; exact push_class p
  push_id := by
    intro X Y i j p x
    change push p (edgeClass (Edge.id x)) = _
    rw [push_class, Edge.map_id]
    rfl
  push_comp := by intro X Y i j p x y z; exact push_comp p
  identity := by
    intro X inst x y a
    obtain ⟨f, rfl⟩ := surj a
    rw [push_class]
    exact congrArg (edgeClass (x := x) (y := y)) (Edge.ext rfl)
  composite := by
    intro X Y Z i j k p q x y a
    obtain ⟨f, rfl⟩ := surj a
    rw [push_class, push_class, push_class]
    rfl

theorem edgeResult : EdgeResult.{u} := ⟨edgeTheory⟩
end JointFoundations.FND08
