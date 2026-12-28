import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.FiniteTensor
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup

/-!
Choose a full tree for each finite type using `presentation`. Its `obj` and
`map` give the tensor on families. A label denotes an input position, so
distinct labels may carry equal objects.

* For a bijection e from I to J, put b i = leaf (e i). Given full trees s
  and t on I and J, use `relabel` and `comparison` to get p from s.bind b
  to t. The reindexing iso on X is (s.blocks b X).symm ≪≫ p.iso X.
* For dependent blocks, use `partition` to get the full graft on the total
  space. Compare any flat presentation to the graft, then apply `blocks`.
  A nil block evaluates to the tensor unit and a leaf to the object itself.
* Work in the common total label type. The equations `inner`, `substitution`
  and `nested` flatten comparisons at inner, outer and successive levels.
  Now `coherent` compares any two paths, including composites with the
  identity, swaps and unitors. The empty total space is included.
-/

open CategoryTheory MonoidalCategory BraidedCategory
open Specs.JointFoundations.FND08.FiniteTensor
open Specs.JointFoundations.FND08.FiniteTensor.Tree
noncomputable section
namespace JointFoundations.FND08.FiniteTensor
universe w w' z v u
variable {I : Type w} {J : Type w'} {K : Type z}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {s t : Tree I}

private def word : List I → Tree I
  | [] => nil
  | i :: l => pair (leaf i) (word l)

private lemma inputs_word (l : List I) : (word l).inputs = l := by
  induction l <;> simp_all [word, inputs]

theorem presentation : Presentation := by
  intro I h
  let := Fintype.ofFinite I
  exact ⟨word Finset.univ.toList, by simp [Full, inputs_word, Finset.nodup_toList]⟩

private theorem perm (p : Path s t) : s.inputs.Perm t.inputs := by
  induction p with
  | refl => exact .refl _
  | rev _ h => exact h.symm
  | seq _ _ h k => exact h.trans k
  | both _ _ h k => exact h.append k
  | unit => exact .refl _
  | assoc => simp [inputs]
  | swap => exact List.perm_append_comm

private def appendWord (l k : List I) : Path (pair (word l) (word k)) (word (l ++ k)) :=
  match l with
  | [] => .unit _
  | _ :: l => .seq (.assoc _ _ _) (.both (.refl _) (appendWord l k))

private def normal (t : Tree I) : Path t (word t.inputs) :=
  match t with
  | nil => .refl _
  | leaf _ => .rev (.seq (.swap _ _) (.unit _))
  | pair a b => .seq (.both (normal a) (normal b)) (appendWord _ _)

theorem reachable : Reachable := by
  intro I s t
  refine ⟨fun h => ?_, fun ⟨p⟩ => perm p⟩
  suffices ∀ {l k : List I}, l.Perm k → Nonempty (Path (word l) (word k)) by
    obtain ⟨p⟩ := this h
    exact ⟨.seq (normal s) (.seq p (.rev (normal t)))⟩
  intro l k e
  induction e with
  | nil => exact ⟨.refl _⟩
  | cons i _ h => exact ⟨.both (.refl (leaf i)) h.some⟩
  | trans _ _ h k => exact ⟨.seq h.some k.some⟩
  | swap i j l => exact ⟨.seq (.rev (.assoc _ _ _)) (.seq (.both (.swap _ _) (.refl _)) (.assoc _ _ _))⟩

private lemma renameInputs (f : I → J) (s : Tree I) :
    (s.bind (leaf ∘ f)).inputs = s.inputs.map f := by
  induction s <;> simp_all [Tree.bind, inputs]

theorem relabel : Relabel := by
  intro I J s e h
  rw [Full, renameInputs]
  exact ⟨h.1.map e.injective, fun j => List.mem_map.mpr ⟨_, h.2 (e.symm j), e.apply_symm_apply j⟩⟩

private lemma bindInputs (b : I → Tree J) (s : Tree I) :
    (s.bind b).inputs = s.inputs.flatMap (fun i => (b i).inputs) := by
  induction s <;> simp_all [Tree.bind, inputs]

theorem partition : Partition := by
  intro I s B b h k
  simp only [Full, bindInputs (fun i => (b i).bind (leaf ∘ Sigma.mk i)), renameInputs]
  refine ⟨List.nodup_flatMap.mpr ⟨fun i _ => (k i).1.map (by
    intro a b e
    exact eq_of_heq (Sigma.mk.inj e).2), h.1.imp ?_⟩, ?_⟩
  · intro i j hij x hx hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨c, _, he⟩ := List.mem_map.mp hy
    exact hij (congrArg Sigma.fst he.symm)
  · rintro ⟨i,a⟩
    exact List.mem_flatMap.mpr ⟨i, h.2 i, List.mem_map.mpr ⟨a,(k i).2 a,rfl⟩⟩

theorem functorial : Functorial := by
  intro I C _ _ t X Y Z f g
  induction t <;> simp_all [Tree.map, obj, tensorHom_comp_tensorHom]

theorem blockMaps : BlockMaps := by
  intro I J C _ _ s b X Y f
  induction s with
  | nil | leaf => simp [obj, Tree.bind, Tree.map, blocks]
  | pair l r hl hr =>
    simp only [obj, Tree.bind, Tree.map, blocks, tensorIso_hom, tensorHom_comp_tensorHom, hl, hr]

theorem natural : Natural := by
  intro I C _ _ _ s t p X Y f
  induction p with
  | refl => simp [Path.iso]
  | rev p h =>
    change _ ≫ (p.iso Y).inv = (p.iso X).inv ≫ _
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  | seq p q h k => simp only [Path.iso, Iso.trans_hom]; rw [← Category.assoc, h, Category.assoc, k, Category.assoc]
  | both p q h k =>
    simp only [obj, Tree.map, Path.iso, tensorIso_hom, tensorHom_comp_tensorHom, h, k]
  | unit => simp [obj, Path.iso, Tree.map]
  | assoc => exact associator_naturality _ _ _
  | swap => exact braiding_naturality _ _

theorem substitution : Substitution := by
  intro I J C _ _ _ s t p b X
  apply Iso.ext
  simp only [Iso.trans_hom]
  induction p with
  | refl => simp [Path.bind, Path.iso]
  | rev p h =>
    simp only [Path.bind, Path.iso, Iso.symm_hom]
    rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  | seq p q h k =>
    simp only [Path.bind, Path.iso, Iso.trans_hom]; rw [Category.assoc, k, ← Category.assoc, h, Category.assoc]
  | both p q h k =>
    simp only [obj, Tree.bind, Path.bind, blocks, Path.iso, tensorIso_hom, tensorHom_comp_tensorHom, h, k]
  | unit => simp [obj, Tree.bind, Path.bind, Path.iso, blocks]
  | assoc => exact (associator_naturality _ _ _).symm
  | swap => exact (braiding_naturality _ _).symm

omit [SymmetricCategory C] in
private lemma tensorEq {A B D E : C} (h : A = B) (k : D = E) :
    (eqToHom h ⊗ₘ eqToHom k) = eqToHom (congrArg₂ (· ⊗ ·) h k) := by
  subst B E
  simp

theorem nested : Nested := by
  intro I J K C _ _ s b d X
  induction s with
  | nil | leaf => exact ⟨rfl, by erw [eqToHom_refl, Category.id_comp]; simp [Tree.bind, Tree.map, blocks, obj]⟩
  | pair l r hl hr =>
    obtain ⟨h,hl⟩ := hl
    obtain ⟨k,hr⟩ := hr
    refine ⟨congrArg₂ pair h k, ?_⟩
    simp only [Tree.bind, Tree.map, blocks, obj, tensorIso_hom, tensorHom_comp_tensorHom, hl, hr]
    rw [← tensorHom_comp_tensorHom, tensorEq]

/- To prove independence, move a distinguished input to the front and
replace its old occurrence by nil. A right branch requires sliding that
input past the whole left branch. The following squares handle one move
at a time, using the hexagon for crossing a composite branch. -/
private def slide (A B D : C) : B ⊗ (A ⊗ D) ≅ A ⊗ (B ⊗ D) :=
  (α_ B A D).symm ≪≫ ((β_ B A) ⊗ᵢ Iso.refl D) ≪≫ α_ A B D

private lemma slide_nat {A B D B' D' : C} (f : B ⟶ B') (g : D ⟶ D') :
    (f ⊗ₘ A ◁ g) ≫ (slide A B' D').hom =
    (slide A B D).hom ≫ A ◁ (f ⊗ₘ g) := by
  simp only [slide, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, ← id_tensorHom]
  simp only [Category.assoc, associator_inv_naturality_assoc, ← associator_naturality, tensorHom_comp_tensorHom_assoc, braiding_naturality, Category.comp_id, Category.id_comp]

private lemma slide_unit (A B : C) :
    (slide A (𝟙_ C) B).hom ≫ A ◁ (λ_ B).hom = (λ_ (A ⊗ B)).hom := by
  simp [slide]

private lemma slide_mid (A B D E : C) :
    (slide A B D).hom ▷ E ≫ (α_ A (B ⊗ D) E).hom ≫ A ◁ (α_ B D E).hom =
    (α_ B (A ⊗ D) E).hom ≫ B ◁ (α_ A D E).hom ≫ (slide A B (D ⊗ E)).hom := by
  simp only [slide, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id]
  monoidal

private lemma slide_end (A B D E : C) :
    (slide A (B ⊗ D) E).hom ≫ A ◁ (α_ B D E).hom =
    (α_ B D (A ⊗ E)).hom ≫ B ◁ (slide A D E).hom ≫ (slide A B (D ⊗ E)).hom := by
  simp only [slide, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
    braiding_tensor_left_hom]
  monoidal

private lemma slide_swap (A B D : C) :
    (slide A B D).hom ≫ A ◁ (β_ B D).hom =
    (β_ B (A ⊗ D)).hom ≫ (α_ A D B).hom := by
  simp [slide, braiding_tensor_right_hom]

section Extraction
variable [DecidableEq I] (i : I) (X : I → C)

private def erase (j : I) : Tree I := if i = j then nil else leaf j

private def keep : (t : Tree I) → i ∉ t.inputs → (t.obj X ≅ (t.bind (erase i)).obj X)
  | nil, _ => Iso.refl _
  | leaf j, h => eqToIso (by simp [Tree.bind, erase, show i ≠ j from fun e => h (by simp [inputs,e])])
  | pair a b, h => keep a (fun e => h (List.mem_append_left _ e)) ⊗ᵢ
      keep b (fun e => h (List.mem_append_right _ e))

private def pull : (t : Tree I) → t.inputs.Nodup → i ∈ t.inputs →
    (t.obj X ≅ X i ⊗ (t.bind (erase i)).obj X)
  | nil, _, h => False.elim (List.not_mem_nil h)
  | leaf j, _, h => eqToIso (by
      have : i = j := by simpa [inputs] using h
      simp [obj, this] : obj X (leaf j) = X i) ≪≫
      (ρ_ (X i)).symm ≪≫ eqToIso (by
        have : i = j := by simpa [inputs] using h
        simp [Tree.bind, obj, erase, this])
  | pair a b, n, h =>
    have k := List.nodup_append.mp (show (a.inputs ++ b.inputs).Nodup from n)
    if ha : i ∈ a.inputs then
      (pull a k.1 ha ⊗ᵢ keep i X b (fun hb => k.2.2 i ha i hb rfl)) ≪≫ α_ _ _ _
    else
      (keep i X a ha ⊗ᵢ pull b k.2.1 ((List.mem_append.mp h).resolve_left ha)) ≪≫
        slide _ _ _

private lemma absent (p : Path s t) (h : i ∉ s.inputs) (h' : i ∉ t.inputs) :
    (keep i X s h).hom ≫ ((p.bind (erase i)).iso X).hom =
      (p.iso X).hom ≫ (keep i X t h').hom := by
  induction p with
  | refl => simp [Path.bind, Path.iso]
  | rev p ih =>
    simp only [Path.bind, Path.iso, Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc, ih h' h, Iso.inv_hom_id_assoc]
  | seq p q ih jh =>
    have m := mt (perm p).mem_iff.mpr h
    simp only [Path.bind, Path.iso, Iso.trans_hom]
    rw [← Category.assoc, ih h m, Category.assoc, jh m h', Category.assoc]
  | both p q ih jh =>
    simp only [Path.bind, Path.iso, keep, obj, Tree.bind, tensorIso_hom, tensorHom_comp_tensorHom]
    rw [ih, jh]
  | unit => simp [Path.bind, Path.iso, keep, obj, Tree.bind]
  | assoc => exact associator_naturality _ _ _
  | swap => exact braiding_naturality _ _

private lemma slide_swap' (A B D : C) :
    (α_ A D B).hom ≫ A ◁ (β_ D B).hom =
    (β_ (A ⊗ D) B).hom ≫ (slide A B D).hom := by
  rw [← cancel_epi (β_ B (A ⊗ D)).hom, ← Category.assoc, ← slide_swap]
  rw [Category.assoc, ← whiskerLeft_comp, SymmetricCategory.symmetry, whiskerLeft_id, Category.comp_id, SymmetricCategory.symmetry_assoc]

private lemma extract (p : Path s t) (n : s.inputs.Nodup) (m : t.inputs.Nodup)
    (h : i ∈ s.inputs) (k : i ∈ t.inputs) :
    (pull i X s n h).hom ≫ X i ◁ ((p.bind (erase i)).iso X).hom =
      (p.iso X).hom ≫ (pull i X t m k).hom := by
  induction p with
  | refl => simp [Path.bind, Path.iso]
  | rev p ih =>
    simp only [Path.bind, Path.iso, Iso.symm_hom]
    symm
    rw [Iso.inv_comp_eq, ← Category.assoc, ← ih m n k h, Category.assoc, ← whiskerLeft_comp]
    simp
  | seq p q ih jh =>
    have u := (perm p).nodup_iff.mp n
    have v := (perm p).mem_iff.mp h
    simp only [Path.bind, Path.iso, Iso.trans_hom, whiskerLeft_comp]
    rw [← Category.assoc, ih n u h v, Category.assoc, jh u m v k, Category.assoc]
  | unit a =>
    simp [pull, inputs, keep, Path.bind, Path.iso, obj, Tree.bind, slide_unit]
  | @both a b c d p q ih jh =>
    by_cases ha : i ∈ a.inputs
    · have hb := (perm p).mem_iff.mp ha
      simp only [pull, dite_eq_left ha, dite_eq_left hb, Path.bind, Path.iso, obj, Tree.bind,
        Iso.trans_hom, tensorIso_hom, Category.assoc]
      rw [← id_tensorHom, ← associator_naturality, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc, id_tensorHom, ih, absent]
    · have hb := mt (perm p).mem_iff.mpr ha
      simp only [pull, dite_eq_right ha, dite_eq_right hb, Path.bind, Path.iso, obj, Tree.bind,
        Iso.trans_hom, tensorIso_hom, Category.assoc]
      rw [← slide_nat, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, jh, absent]
  | swap a b =>
    by_cases ha : i ∈ a.inputs
    · have hb : i ∉ b.inputs := fun e => (List.nodup_append.mp n).2.2 i ha i e rfl
      simp only [pull, dite_eq_left ha, dite_eq_right hb, Path.bind, Path.iso, obj, Tree.bind,
        Iso.trans_hom, tensorIso_hom, Category.assoc, slide_swap', braiding_naturality_assoc]
    · have hb := (List.mem_append.mp h).resolve_left ha
      simp only [pull, dite_eq_right ha, dite_eq_left hb, Path.bind, Path.iso, obj, Tree.bind,
        Iso.trans_hom, tensorIso_hom, Category.assoc, slide_swap, braiding_naturality_assoc]
  | assoc a b c =>
    by_cases ha : i ∈ a.inputs
    · have hab : i ∈ (pair a b).inputs := List.mem_append_left _ ha
      simp only [pull, dite_eq_left ha, dite_eq_left hab, keep, Path.bind, Path.iso, obj, Tree.bind,
        Iso.trans_hom, tensorIso_hom, Category.assoc, ← tensorHom_comp_whiskerRight, pentagon, associator_naturality_assoc]
    · by_cases hb : i ∈ b.inputs
      · have hab : i ∈ (pair a b).inputs := List.mem_append_right _ hb
        simp only [pull, dite_eq_right ha, dite_eq_left hb, dite_eq_left hab, keep, Path.bind, Path.iso, obj, Tree.bind,
          Iso.trans_hom, tensorIso_hom, Category.assoc, ← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft, slide_mid, associator_naturality_assoc]
      · have hab : i ∉ (pair a b).inputs := by simp [inputs, ha, hb]
        simp only [pull, dite_eq_right ha, dite_eq_right hb, dite_eq_right hab, keep, Path.bind, Path.iso, obj, Tree.bind,
          Iso.trans_hom, tensorIso_hom, Category.assoc, ← tensorHom_comp_whiskerLeft, slide_end, associator_naturality_assoc]

private lemma erase_inputs (t : Tree I) :
    (t.bind (erase i)).inputs = t.inputs.filter (· != i) := by
  induction t with
  | nil => rfl
  | leaf j => by_cases h : i = j <;> simp [inputs, Tree.bind, erase, h, Ne.symm]
  | pair a b ha hb => simp [Tree.bind, inputs, ha, hb]

end Extraction

private def collapse (X : I → C) : (t : Tree I) → t.inputs = [] → (t.obj X ≅ 𝟙_ C)
  | nil, _ => Iso.refl _
  | leaf i, h => False.elim (by simp [inputs] at h)
  | pair a b, h =>
    have k := List.append_eq_nil_iff.mp (show a.inputs ++ b.inputs = [] from h)
    (collapse X a k.1 ⊗ᵢ collapse X b k.2) ≪≫ λ_ _

private lemma emptyPath (X : I → C) (p : Path s t) (n : s.inputs = []) (m : t.inputs = []) :
    (p.iso X).hom ≫ (collapse X t m).hom = (collapse X s n).hom := by
  induction p with
  | refl => simp [Path.iso]
  | rev p ih =>
    simp only [Path.iso, Iso.symm_hom]
    rw [Iso.inv_comp_eq, ih m n]
  | seq p q ih jh =>
    have e : _ := (perm p).symm
    rw [n] at e
    simp only [Path.iso, Iso.trans_hom, Category.assoc, jh e.eq_nil m, ih n e.eq_nil]
  | both p q ih jh =>
    simp only [Path.iso, collapse, obj, Iso.trans_hom, tensorIso_hom, tensorHom_comp_tensorHom_assoc]
    rw [ih, jh]
  | unit => simp [Path.iso, collapse, obj]
  | swap => simp only [Path.iso, collapse, obj, Iso.trans_hom, tensorIso_hom, ← braiding_naturality_assoc]
            simp; monoidal
  | assoc =>
    simp only [Path.iso, collapse, obj, Iso.trans_hom, tensorIso_hom, ← tensorHom_comp_whiskerLeft,
      ← tensorHom_comp_whiskerRight, Category.assoc]
    monoidal

private lemma uniqueIso {s t : Tree I} (X : I → C) (p q : Path s t) (n : s.inputs.Nodup) :
    p.iso X = q.iso X := by
  classical
  cases e : s.inputs with
  | nil =>
    have he := (perm p).symm
    rw [e] at he
    apply Iso.ext
    rw [← cancel_mono (collapse X t he.eq_nil).hom, emptyPath X p e, emptyPath X q e]
  | cons i l =>
    have h : i ∈ s.inputs := by simp [e]
    have k := (perm p).mem_iff.mp h
    have m := (perm p).nodup_iff.mp n
    have hn : (s.bind (erase i)).inputs.Nodup := by rw [erase_inputs]; exact n.filter _
    have ih := uniqueIso X (p.bind (erase i)) (q.bind (erase i)) hn
    apply Iso.ext
    rw [← cancel_mono (pull i X t m k).hom, ← extract i X p n m h, ← extract i X q n m h, ih]
termination_by s.inputs.length
decreasing_by
  classical
  rw [erase_inputs, e]
  simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem coherent : Coherent := by
  intro I C _ _ _ s t p q X n
  exact uniqueIso X p q n

theorem comparison : Comparison := by
  intro I s t h k
  exact (reachable I).mp ((List.perm_ext_iff_of_nodup h.1 k.1).mpr
    (fun i => iff_of_true (h.2 i) (k.2 i)))

theorem inner : Inner := by
  intro I J C _ _ _ s b d p
  induction s with
  | nil => exact ⟨.refl _, by intro X; simp [obj, Tree.bind, blocks, Path.iso, Tree.map]⟩
  | leaf i => exact ⟨p i, by intro X; simp [obj, Tree.bind, blocks, Tree.map]⟩
  | pair l r hl hr =>
    obtain ⟨a,ha⟩ := hl
    obtain ⟨c,hc⟩ := hr
    refine ⟨.both a c, fun X => ?_⟩
    simp only [obj, Tree.bind, Tree.map, blocks, Path.iso, tensorIso_hom, tensorHom_comp_tensorHom, ha, hc]

theorem rightUnit : RightUnit := by
  intro I C _ _ _ t X
  exact Iso.ext (braiding_leftUnitor _)

end JointFoundations.FND08.FiniteTensor
