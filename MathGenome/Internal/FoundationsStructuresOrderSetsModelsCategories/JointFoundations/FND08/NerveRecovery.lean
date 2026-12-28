import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.NerveRecovery
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

open CategoryTheory SSet Opposite
open scoped Simplicial
open Specs.JointFoundations.FND08 (EdgeComposition)
noncomputable section
namespace JointFoundations.FND08
namespace Recovery
universe u
variable {X Y : SSet.{u}}

def UniqueInner (X : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (i : Fin (n+1)), 0 < i → i < Fin.last n →
    ∀ f : (Λ[n,i] : SSet) ⟶ X, ∃! g : Δ[n] ⟶ X, Λ[n,i].ι ≫ g = f

lemma diagonal (h : UniqueInner X) {a b c : X _⦋0⦌} {f : Edge a b} {g : Edge b c}
    {k l : Edge a c} (s : Edge.CompStruct f g k) (t : Edge.CompStruct f g l) : k = l := by
  have eq : Λ[2,1].ι ≫ yonedaEquiv.symm s.simplex =
      Λ[2,1].ι ≫ yonedaEquiv.symm t.simplex := by
    apply horn₂₁.isPushout.hom_ext <;> simp
  have e := (h 2 1 (by decide) (by decide) _).unique eq rfl
  apply Edge.ext
  rw [← s.d₁, ← t.d₁, yonedaEquiv.symm.injective e]

def composition (h : UniqueInner X) : EdgeComposition X := by
  letI : Quasicategory X := ⟨fun _ _ f i j => by
    obtain ⟨g,hg,_⟩ := h _ _ i j f
    exact ⟨g,hg.symm⟩⟩
  let mul {a b c : X _⦋0⦌} (f : Edge a b) (g : Edge b c) : Edge a c :=
    Edge.ofTruncated (f.toTruncated.comp g.toTruncated)
  have tri {a b c : X _⦋0⦌} (f : Edge a b) (g : Edge b c) :
      Edge.CompStruct f g (mul f g) :=
    Edge.CompStruct.ofTruncated (f.toTruncated.compStruct g.toTruncated)
  refine ⟨mul, fun f g => ⟨tri f g⟩, fun f => diagonal h (tri _ _) (.idComp f),
    fun f => diagonal h (tri _ _) (.compId f), ?_⟩
  intro a b c d f g k
  exact diagonal h (tri _ _) (Edge.CompStruct.ofTruncated
    (Truncated.Quasicategory₂.fill31 (tri f g).toTruncated (tri g k).toTruncated
      (tri f (mul g k)).toTruncated).some)

lemma horn_inj [Y.IsStrictSegal] {n : ℕ} {i : Fin (n+3)}
    (hi : 0 < i) (hi' : i < Fin.last (n+2))
    {a b : Δ[n+2] ⟶ Y} (e : Λ[n+2,i].ι ≫ a = Λ[n+2,i].ι ≫ b) : a = b := by
  apply yonedaEquiv.injective
  apply (IsStrictSegal.segal _).injective
  ext j
  have eq := congrArg (fun f : (Λ[n+2,i] : SSet) ⟶ Y =>
    f.app _ ((horn.spineId i hi hi').arrow j)) e
  change a.app _ ((stdSimplex.spineId _).arrow j) =
    b.app _ ((stdSimplex.spineId _).arrow j) at eq
  simp only [stdSimplex.spineId, spine_arrow, NatTrans.naturality_apply] at eq
  exact eq

def Post (f : X ⟶ Y) (n : ℕ) := fun a : Δ[n] ⟶ X => a ≫ f

lemma step [Y.IsStrictSegal] (h : UniqueInner X) (f : X ⟶ Y) (n : ℕ)
    (h₀ : Function.Bijective (Post f n)) (h₁ : Function.Bijective (Post f (n+1))) :
    Function.Bijective (Post f (n+2)) := by
  let i : Fin (n+3) := 1
  have hi : 0 < i := by simp [i]
  have hi' : i < Fin.last (n+2) := by simp [i, Fin.lt_def]
  constructor
  · intro a b e
    change a ≫ f = b ≫ f at e
    apply (h _ i hi hi' (Λ[n+2,i].ι ≫ b)).unique _ rfl
    apply horn.hom_ext'
    intro j hj
    apply h₁.injective
    simp only [Post, Category.assoc, e]
  · intro b
    let r := Λ[n+2,i].ι ≫ b
    choose g hg using fun j hj => h₁.surjective (horn.ι i j hj ≫ r)
    unfold Post at hg
    have hg' : horn.IsCompatible (i := i) g := by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      apply h₀.injective
      simp only [Post, Category.assoc, hg]
      exact ((horn.isCompatible_iff _).mp (horn.IsCompatible.of_hom r)) j k hj hk hjk
    obtain ⟨s, hs⟩ := hg'.exists_desc
    obtain ⟨a, ha, _⟩ := h _ i hi hi' s
    refine ⟨a, horn_inj hi hi' ?_⟩
    change Λ[n+2,i].ι ≫ a ≫ f = r
    rw [← Category.assoc, ha]
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hs, hg]

lemma post_iff (f : X ⟶ Y) (n : ℕ) :
    Function.Bijective (Post f n) ↔ Function.Bijective (f.app (op ⦋n⦌)) := by
  have eq : Post f n = yonedaEquiv.symm ∘ (f.app (op ⦋n⦌)) ∘ yonedaEquiv := by
    funext a
    apply yonedaEquiv.injective
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    rfl
  rw [eq, Equiv.comp_bijective, Equiv.bijective_comp]

lemma iso_of_low [Y.IsStrictSegal] (h : UniqueInner X) (f : X ⟶ Y)
    (h₀ : Function.Bijective (f.app (op ⦋0⦌))) (h₁ : Function.Bijective (f.app (op ⦋1⦌))) :
    IsIso f := by
  let rec all : ∀ n, Function.Bijective (Post f n)
    | 0 => (post_iff f 0).mpr h₀
    | 1 => (post_iff f 1).mpr h₁
    | n+2 => step h f n (all n) (all (n+1))
  have : ∀ d, IsIso (f.app d) := by
    rintro ⟨⟨n⟩⟩
    exact (isIso_iff_bijective _).mpr ((post_iff f n).mp (all n))
  exact NatIso.isIso_of_isIso_app f

lemma extend [SimplicialObject.IsCoskeletal Y 2]
    (g : (truncation 2).obj X ⟶ (truncation 2).obj Y) :
    ∃ f : X ⟶ Y, (truncation 2).map f = g := by
  let L := (SimplexCategory.Truncated.inclusion 2).op
  refine ⟨Y.liftOfIsRightKanExtension (𝟙 (L ⋙ Y)) X g, ?_⟩
  exact (Category.comp_id _).symm.trans
    (Y.liftOfIsRightKanExtension_fac (𝟙 (L ⋙ Y)) X g)

open SSet.Truncated.HomotopyCategory in
lemma comparison (h : UniqueInner X) (m : EdgeComposition X) :
    letI := m.cat
    ∃ f : X ⟶ nerve (X _⦋0⦌),
      (∀ a : X _⦋0⦌, f.app _ a = ComposableArrows.mk₀ a) ∧
      (∀ {a b : X _⦋0⦌} (e : Edge a b), f.app _ e.edge =
        ComposableArrows.mk₁ (C := X _⦋0⦌) (X₀ := a) (X₁ := b) e) := by
  let _ := m.cat
  let F : ((truncation 2).obj X).HomotopyCategory ⥤ X _⦋0⦌ :=
    lift (V := (truncation 2).obj X) (D := X _⦋0⦌) (fun a => a)
      (fun e => Edge.ofTruncated e) (fun _ => rfl)
      (fun {a b c f g k} s => diagonal h
        (m.triangle (Edge.ofTruncated f) (Edge.ofTruncated g)).some
        (Edge.CompStruct.ofTruncated s))
  obtain ⟨f,hf⟩ := extend (X := X) (Y := nerve (X _⦋0⦌)) (homToNerveMk F)
  refine ⟨f, fun a => ?_, fun {a b} e => ?_⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⟨⦋0⦌, by decide⟩)) a
  · have eq := ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⟨⦋1⦌, by decide⟩)) e.toTruncated.edge
    rw [homToNerveMk_app_edge, show F.map (homMk e.toTruncated) =
      (show a ⟶ b from e) from lift_map_homMk _ _ _ _ _] at eq
    exact eq

end Recovery

open Recovery in
theorem nerveRecovery : Specs.JointFoundations.FND08.NerveRecovery.{u} := by
  intro X h
  let m := composition h
  let _ := m.cat
  obtain ⟨f,h₀,h₁⟩ := comparison h m
  have hzero : Function.Bijective (f.app (op ⦋0⦌)) := by
    have e : (⇑(f.app (op ⦋0⦌))) = (nerveEquiv (C := X _⦋0⦌)).symm := funext h₀
    rw [e]
    exact Equiv.bijective _
  have hone : Function.Bijective (f.app (op ⦋1⦌)) := by
    let r : ComposableArrows (X _⦋0⦌) 1 → X _⦋1⦌ :=
      fun T => Edge.edge (X := X) (x₀ := T.left) (x₁ := T.right) T.hom
    constructor
    · apply Function.LeftInverse.injective (g := r)
      intro s
      exact congrArg r (h₁ (Edge.mk' s))
    · intro T
      change ∃ s, f.app _ s = (T : ComposableArrows (X _⦋0⦌) 1)
      exact ⟨r T, (h₁ (a := T.left) (b := T.right) T.hom).trans (ComposableArrows.mk₁_hom T)⟩
  have := iso_of_low h f hzero hone
  exact ⟨m, asIso f, h₀, h₁⟩

end JointFoundations.FND08
