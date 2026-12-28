import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.NerveRecovery
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory SSet Opposite
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08
universe v u
namespace Ordinary
variable {A B : Type u} [Category.{v} A] [Category.{v} B]
set_option backward.isDefEq.respectTransparency false

lemma inner (A : Type u) [Category.{v} A] : Recovery.UniqueInner (nerve A) := by
  intro n i hi hj f
  obtain _ | _ | n := n
  · omega
  · omega
  obtain ⟨g,hg⟩ := Quasicategory.hornFilling hi hj f
  exact ⟨g,hg.symm,fun y hy => Recovery.horn_inj hi hj (hy.trans hg)⟩

lemma extEdges {X : SSet.{max u v}} {f g : X ⟶ nerve A}
    (h : ∀ s : X _⦋1⦌, f.app _ s = g.app _ s) : f = g := by
  have e : f.app (op ⦋1⦌) = g.app (op ⦋1⦌) := ConcreteCategory.hom_ext _ _ h
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro s
  obtain ⟨⟨_ | n⟩⟩ := d
  · have eq := h (X.σ 0 s)
    simp only [SimplicialObject.σ, NatTrans.naturality_apply] at eq
    exact (show Function.Injective ((nerve A).σ (0 : Fin 1)) from
      Function.LeftInverse.injective (g := (nerve A).δ 0) (fun t => δ_comp_σ_self_apply 0 t)) eq
  · apply (IsStrictSegal.segal _).injective
    ext j
    simp only [spine_arrow, ← NatTrans.naturality_apply, e]

def recover (φ : nerve A ⟶ nerve B) : A ⥤ B where
  obj x := nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm x))
  map f := nerve.homEquiv ((nerve.edgeMk f).map φ)
  map_id x := by
    rw [nerve.edgeMk_id, Edge.map_id]
    exact nerve.homEquiv_id _
  map_comp f g := by
    obtain ⟨h⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
    exact (nerve.homEquiv_comp (h.map φ)).symm

lemma bij : Function.Bijective (nerveMap (C := A) (D := B)) := by
  constructor
  · apply Function.LeftInverse.injective (g := recover)
    intro F
    exact CategoryTheory.Functor.ext (fun x => by cat_disch) (fun x y f => by cat_disch)
  · intro φ
    refine ⟨recover φ, extEdges fun s => ?_⟩
    obtain ⟨x,y,f,rfl⟩ := ComposableArrows.mk₁_surjective s
    exact (nerveMap_app_mk₁ _ _).trans ((nerve.mk₁_homEquiv_apply ((nerve.edgeMk f).map φ)).trans (ComposableArrows.mk₁_hom _))


lemma split [KanComplex (nerve A)] {x y : A} (f : x ⟶ y) :
    ∃ g : y ⟶ x, f ≫ g = 𝟙 x := by
  let a := nerve.edgeMk f
  let b := nerve.edgeMk (𝟙 x)
  let p := SSet.yonedaEquiv.symm a.edge
  let q := SSet.yonedaEquiv.symm b.edge
  have w : stdSimplex.δ 1 ≫ p = stdSimplex.δ 1 ≫ q := by
    simp [p,q]
  obtain ⟨s, hs⟩ := KanComplex.hornFilling (horn₂₀.isPushout.desc p q w)
  let t := SSet.yonedaEquiv s
  have d₂ : (nerve A).δ 2 t = a.edge := by
    have e := horn₂₀.isPushout.inl_desc p q w
    rw [hs] at e
    simpa [stdSimplex.yonedaEquiv_δ_comp,t,p,horn₂₀.ι₀₁] using congrArg SSet.yonedaEquiv e
  have d₁ : (nerve A).δ 1 t = b.edge := by
    have e := horn₂₀.isPushout.inr_desc p q w
    rw [hs] at e
    simpa [stdSimplex.yonedaEquiv_δ_comp,t,q,horn₂₀.ι₀₂] using congrArg SSet.yonedaEquiv e
  let c : (nerve A).Edge (nerveEquiv.symm y) (nerveEquiv.symm x) :=
    Edge.mk ((nerve A).δ 0 t)
      ((δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by decide) t).symm.trans ((congrArg ((nerve A).δ 0) d₂).trans a.tgt_eq))
      ((δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) t).symm.trans ((congrArg ((nerve A).δ 0) d₁).trans b.tgt_eq))
  have e := nerve.homEquiv_comp (Edge.CompStruct.mk (e₀₁ := a) (e₁₂ := c)
    (e₀₂ := b) t d₂ rfl d₁)
  exact ⟨nerve.homEquiv c, by simpa only [a,b,nerve.homEquiv_edgeMk] using e⟩

lemma iso [KanComplex (nerve A)] {x y : A} (f : x ⟶ y) : IsIso f := by
  obtain ⟨g,h⟩ := split f
  obtain ⟨k,l⟩ := split g
  have e : f = k := by rw [← Category.id_comp k, ← h, Category.assoc,l, Category.comp_id]
  exact ⟨g,h,e.symm ▸ l⟩

variable {n : ℕ} {i : Fin (n+3)}
universe w
abbrev H (i : Fin (n+3)) := (Λ[n+2,i] : SSet.{w})
def vertex (i : Fin (n+3)) (a : Fin (n+3)) : H.{w} i _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm a, by rw [horn_obj_zero]; trivial⟩

def Present (i a b : Fin (n+3)) := ∃ j, j ≠ i ∧ j ≠ a ∧ j ≠ b

def edge {a b : Fin (n+3)} (h : a ≤ b) (p : Present i a b) :
    Edge (vertex.{w} i a) (vertex i b) :=
  Edge.mk ⟨stdSimplex.edge _ a b h, by
    obtain ⟨j,hj,ha,hb⟩ := p
    refine (mem_horn_iff_notMem_range _ _).mpr ⟨j,hj,?_⟩
    rintro ⟨k,hk⟩
    fin_cases k
    · exact ha hk.symm
    · exact hb hk.symm⟩
    (by apply Subtype.ext; apply stdSimplex.ext; intro k; fin_cases k; rfl)
    (by apply Subtype.ext; apply stdSimplex.ext; intro k; fin_cases k; rfl)

variable (φ : H i ⟶ nerve A)
def obj (a : Fin (n+3)) := nerveEquiv (φ.app _ (vertex i a))
def arr {a b : Fin (n+3)} (h : a ≤ b) (p : Present i a b) :
    obj φ a ⟶ obj φ b := nerve.homEquiv ((edge h p).map φ)

lemma triangle {a b c : Fin (n+3)} (h : a ≤ b) (k : b ≤ c)
    (p : Present i a b) (q : Present i b c) (r : Present i a c)
    (witness : ∃ j, j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c) :
    arr φ h p ≫ arr φ k q = arr φ (h.trans k) r := by
  have t : Edge.CompStruct (edge.{max u v} h p) (edge k q) (edge (h.trans k) r) :=
    Edge.CompStruct.mk ⟨stdSimplex.triangle a b c h k, by
      obtain ⟨j,hj,ha,hb,hc⟩ := witness
      refine (mem_horn_iff_notMem_range _ _).mpr ⟨j,hj,?_⟩
      rintro ⟨l,hl⟩
      fin_cases l
      · exact ha hl.symm
      · exact hb hl.symm
      · exact hc hl.symm⟩
      (by apply Subtype.ext; apply stdSimplex.ext; intro l; fin_cases l <;> rfl)
      (by apply Subtype.ext; apply stdSimplex.ext; intro l; fin_cases l <;> rfl)
      (by apply Subtype.ext; apply stdSimplex.ext; intro l; fin_cases l <;> rfl)
  exact nerve.homEquiv_comp (t.map φ)


lemma allEdges (s : H.{w} i _⦋1⦌) :
    ∃ (a b : Fin (n+3)) (h : a ≤ b) (p : Present i a b), s = (edge h p).edge := by
  have h := stdSimplex.monotone_apply s.val (show (0 : Fin 2) ≤ 1 by decide)
  obtain ⟨j,hj,hk⟩ := (mem_horn_iff_notMem_range _ _).mp s.property
  refine ⟨_,_,h,⟨j,hj,fun e => hk ⟨0,e.symm⟩,fun e => hk ⟨1,e.symm⟩⟩,?_⟩
  apply Subtype.ext
  apply stdSimplex.ext
  intro k
  fin_cases k <;> rfl

lemma fill (T : ∀ a, obj φ i ≅ obj φ a)
    (fac : ∀ {a b} (h : a ≤ b) (p : Present i a b),
      (T a).inv ≫ (T b).hom = arr φ h p) :
    ∃ g : Δ[n+2] ⟶ nerve A, Λ[n+2,i].ι ≫ g = φ := by
  let F : Fin (n+3) ⥤ A :=
    { obj := obj φ
      map := fun {a b} _ => (T a).inv ≫ (T b).hom
      map_id := by intro; simp
      map_comp := by intros; simp }
  refine ⟨SSet.yonedaEquiv.symm (show (nerve A) _⦋n+2⦌ from F),extEdges ?_⟩
  intro s
  obtain ⟨a,b,h,p,rfl⟩ := allEdges s
  simp only [NatTrans.comp_app, types_comp_apply, SSet.yonedaEquiv_symm_app]
  refine (ComposableArrows.mk₁_hom _).symm.trans ?_
  change ComposableArrows.mk₁ ((T a).inv ≫ (T b).hom) = _
  rw [fac h p]
  exact (nerve.mk₁_homEquiv_apply ((edge h p).map φ)).trans (ComposableArrows.mk₁_hom _)

lemma spare (i a : Fin (n+3)) : ∃ j, j ≠ i ∧ j ≠ a := by
  by_cases h : (⟨0,by omega⟩ : Fin (n+3)) ≠ i ∧ (⟨0,by omega⟩ : Fin (n+3)) ≠ a
  · exact ⟨0,h⟩
  by_cases k : (⟨1,by omega⟩ : Fin (n+3)) ≠ i ∧ (⟨1,by omega⟩ : Fin (n+3)) ≠ a
  · exact ⟨⟨1,by omega⟩,k⟩
  refine ⟨⟨2,by omega⟩,?_⟩
  simp only [ne_eq, Fin.ext_iff] at *
  omega

lemma outer (group : ∀ ⦃x y : A⦄ (f : x ⟶ y), IsIso f)
    (hi : i = 0 ∨ i = Fin.last (n+2)) :
    ∃ g : Δ[n+2] ⟶ nerve A, Λ[n+2,i].ι ≫ g = φ := by
  let : ∀ {x y : A} (f : x ⟶ y), IsIso f := @group
  rcases hi with e | e
  · have l (a : Fin (n+3)) : i ≤ a := e ▸ Fin.zero_le _
    have p (a) : Present i i a := by
      obtain ⟨j,h,k⟩ := spare i a
      exact ⟨j,h,h,k⟩
    apply fill φ (fun a => asIso (arr φ (l a) (p a)))
    intro a b h q
    obtain ⟨j,hj,ha,hb⟩ := q
    have eq := triangle φ (l a) h (p a) ⟨j,hj,ha,hb⟩ (p b) ⟨j,hj,hj,ha,hb⟩
    change inv (arr φ (l a) (p a)) ≫ arr φ (l b) (p b) = _
    rw [← eq, IsIso.inv_hom_id_assoc]
  · have l (a : Fin (n+3)) : a ≤ i := e ▸ Fin.le_last _
    have p (a) : Present i a i := by
      obtain ⟨j,h,k⟩ := spare i a
      exact ⟨j,h,k,h⟩
    apply fill φ (fun a => (asIso (arr φ (l a) (p a))).symm)
    intro a b h q
    obtain ⟨j,hj,ha,hb⟩ := q
    have eq := triangle φ h (l b) ⟨j,hj,ha,hb⟩ (p b) (p a) ⟨j,hj,ha,hb,hj⟩
    change arr φ (l a) (p a) ≫ inv (arr φ (l b) (p b)) = _
    rw [← eq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]


lemma kan (group : ∀ ⦃x y : A⦄ (f : x ⟶ y), IsIso f) : KanComplex (nerve A) := by
  rw [KanComplex.iff]
  intro m j f hf
  cases m with
  | zero =>
    obtain ⟨k,hk⟩ : ∃ k, k ≠ j := by
      fin_cases j
      · exact ⟨1,by decide⟩
      · exact ⟨0,by decide⟩
    refine ⟨stdSimplex.σ 0 ≫ f k hk, ?_⟩
    intro l hl
    have e : l = k := by omega
    subst l
    rw [← Category.assoc, show stdSimplex.{max u v}.δ k ≫ stdSimplex.σ 0 = 𝟙 _ by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro; omega, Category.id_comp]
  | succ m =>
    obtain ⟨ψ,hψ⟩ := hf.exists_desc
    have ex : ∃ g : Δ[m+2] ⟶ nerve A, Λ[m+2,j].ι ≫ g = ψ := by
      by_cases h : j = 0 ∨ j = Fin.last (m+2)
      · exact outer ψ group h
      obtain ⟨g,hg,_⟩ := inner A _ j (lt_of_le_of_ne (Fin.zero_le _) (fun e => h (.inl e.symm))) (lt_of_le_of_ne (Fin.le_last _) (fun e => h (.inr e))) ψ
      exact ⟨g,hg⟩
    obtain ⟨g,rfl⟩ := ex
    exact ⟨g,fun l hl => by simpa using hψ l hl⟩
end Ordinary

theorem ordinaryNerves : Specs.JointFoundations.FND08.OrdinaryNerves.{v,u} := by
  refine ⟨fun A _ => Ordinary.inner A, nerveRecovery, fun A B _ _ => Ordinary.bij, ?_⟩
  intro A inst
  exact ⟨fun _ _ _ f => Ordinary.iso f, fun h => Ordinary.kan h⟩

end JointFoundations.FND08



