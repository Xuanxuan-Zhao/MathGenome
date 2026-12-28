import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanContract
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanProduct
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cells
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.BasedTests

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial
namespace JointFoundations.FND08
universe u
namespace KanContract
variable {A B K : SSet.{u}}
set_option backward.isDefEq.respectTransparency false

def Extends (i : A ⟶ B) (f : A ⟶ K) := ∃ g : B ⟶ K, i ≫ g = f

lemma extend (i : A ⟶ B) (f : A ⟶ K) (h : HasLiftingProperty i (terminal.from K)) :
    Extends i f := by
  have sq : CommSq f i (terminal.from K) (terminal.from _) := ⟨by simp⟩
  exact ⟨sq.lift, sq.fac_left⟩

def endAt (X : SSet.{u}) (k : Fin 2) : X ⟶ X ⊗ Δ[1] :=
  lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X ≫ stdSimplex.δ k)

lemma hep [KanComplex K] (i : A ⟶ B) [Mono i] (f : B ⟶ K)
    (H : A ⊗ Δ[1] ⟶ K) (k : Fin 2) (h : endAt A k ≫ H = i ≫ f) :
    ∃ G : B ⊗ Δ[1] ⟶ K, endAt B k ≫ G = f ∧ i ▷ Δ[1] ≫ G = H := by
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i (stdSimplex.δ k)
  have w : i ▷ Δ[0] ≫ fst _ _ ≫ f = A ◁ stdSimplex.δ k ≫ H := by
    have e : A ◁ stdSimplex.δ k = fst A Δ[0] ≫ endAt A k := by
      have e' : snd A Δ[0] = fst _ _ ≫ stdSimplex.isTerminalObj₀.from A := stdSimplex.ext₀
      apply CartesianMonoidalCategory.hom_ext
      · rfl
      · exact congrArg (fun t => t ≫ stdSimplex.δ k) e'
    rw [e, Category.assoc, h]
    rfl
  obtain ⟨G,hG⟩ := extend s.ι (s.isPushout.desc _ _ w)
    (kanHomotopyExtension i _ ((kanFibration_iff_fibration _).2 inferInstance) k s)
  have a := congrArg (fun t => s.inl ≫ t) hG
  have b := congrArg (fun t => s.inr ≫ t) hG
  rw [← Category.assoc, s.inl_ι, s.isPushout.inl_desc] at a
  rw [← Category.assoc, s.inr_ι, s.isPushout.inr_desc] at b
  exact ⟨G, congrArg (fun t => lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ t) a, b⟩

lemma transport [KanComplex K] (i : A ⟶ B) [Mono i] (H : A ⊗ Δ[1] ⟶ K) :
    Extends i (ι₀ ≫ H) ↔ Extends i (ι₁ ≫ H) := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨G,_,e⟩ := hep i f H 1 hf.symm
    exact ⟨ι₁ ≫ G, by rw [← e, ι₁_comp_assoc]⟩
  · rintro ⟨f,hf⟩
    obtain ⟨G,_,e⟩ := hep i f H 0 hf.symm
    exact ⟨ι₀ ≫ G, by rw [← e, ι₀_comp_assoc]⟩

def cone (n : ℕ) : Δ[n] ⊗ Δ[1] ⟶ (Δ[n] : SSet.{u}) where
  app m := ↾fun x => stdSimplex.objMk ⟨fun j =>
    if stdSimplex.asOrderHom x.2 j = 0 then stdSimplex.asOrderHom x.1 j else Fin.last n, by
      intro a b h
      have ht := (stdSimplex.asOrderHom x.2).monotone h
      dsimp only
      split_ifs
      · exact (stdSimplex.asOrderHom x.1).monotone h
      · exact Fin.le_last _
      · rename_i ha hb
        exact (ha (le_antisymm (ht.trans_eq hb) (Fin.zero_le _))).elim
      · exact le_rfl⟩
  naturality _ _ _ := rfl

variable (n : ℕ)
abbrev L := horn.{u} (n+1) (Fin.last (n+1))
lemma pre : (horn.{u} (n+1) (Fin.last (n+1))).preimage (stdSimplex.δ (Fin.last (n+1))) =
    ∂Δ[n] := by
  ext ⟨⟨m⟩⟩ x
  change (stdSimplex.δ (Fin.last (n+1))).app _ x ∈ (L n).obj _ ↔ _
  rw [mem_horn_iff_notMem_range, mem_boundary_iff_notMem_range]
  have e (a : Fin (m+1)) : (stdSimplex.δ (Fin.last (n+1))).app _ x a = (x a).castSucc :=
    Fin.succAbove_last_apply _
  constructor
  · rintro ⟨j,hj,h⟩
    induction j using Fin.lastCases with
    | last => contradiction
    | cast j =>
      exact ⟨j, by rintro ⟨a,rfl⟩; exact h ⟨a,e a⟩⟩
  · rintro ⟨j,h⟩
    refine ⟨j.castSucc,Fin.castSucc_ne_last _,?_⟩
    rintro ⟨a,ha⟩
    exact h ⟨a, Fin.castSucc_injective _ ((e a).symm.trans ha)⟩

abbrev d := stdSimplex.δ.{u} (Fin.last (n+1))
abbrev j := boundary.ι.{u} (Fin.last (n+1))
def l : (L n : SSet.{u}) ⟶ ∂Δ[n+1] :=
  Subcomplex.homOfLE (by
    unfold L
    rw [horn_eq_iSup]
    exact iSup_le fun _ => face_singleton_compl_le_boundary _)

instance : Mono (l.{u} n) := by unfold l; infer_instance

def t : (∂Δ[n] : SSet.{u}) ⟶ L n :=
  Subcomplex.lift (∂Δ[n].ι ≫ d n)
    (by simp [Subcomplex.range_comp, Subcomplex.image_le_iff, L, d, pre])

lemma square : IsPushout (t.{u} n) ∂Δ[n].ι (l n) (j n) := by
  have w : t.{u} n ≫ l n = ∂Δ[n].ι ≫ j n := rfl
  have pb : IsPullback (t.{u} n) ∂Δ[n].ι (l n) (j n) := by
    refine ⟨⟨w⟩, ⟨evaluationJointlyReflectsLimits _ (fun ⟨⟨k⟩⟩ => ?_)⟩⟩
    refine (isLimitMapConePullbackConeEquiv _ _).2 (IsPullback.isLimit ?_)
    dsimp
    rw [Types.isPullback_iff]
    refine ⟨congr($(w).app _), fun x y h => Subtype.ext h.2, ?_⟩
    rintro ⟨x,hx⟩ y h
    rw [Subtype.ext_iff] at h
    change x = (d n).app _ y at h
    subst x
    have hy : y ∈ ((L n).preimage (d n)).obj _ := hx
    rw [show (L n).preimage (d n) = ∂Δ[n] from pre n] at hy
    exact ⟨⟨y,hy⟩,rfl,rfl⟩
  refine ⟨⟨w⟩,⟨evaluationJointlyReflectsColimits _ (fun ⟨⟨k⟩⟩ => ?_)⟩⟩
  refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
  refine Types.isPushout_of_isPullback_of_mono' (pb.map ((evaluation _ _).obj _)) ?_ ?_
  · ext ⟨x,hx⟩
    refine iff_of_true ?_ trivial
    obtain ⟨i,hi⟩ := (mem_boundary_iff_notMem_range x).mp hx
    by_cases e : i = Fin.last (n+1)
    · subst i
      have hh : x ∈ (Subcomplex.range (d n)).obj _ := by
        rw [d, stdSimplex.range_δ, stdSimplex.mem_face_iff]
        intro a
        simp only [Finset.mem_compl, Finset.mem_singleton]
        exact fun he => hi ⟨a,he⟩
      obtain ⟨y,hy⟩ := hh
      exact Or.inr ⟨y,Subtype.ext hy⟩
    · exact Or.inl ⟨⟨x,(mem_horn_iff_notMem_range _ _).mpr ⟨i,e,hi⟩⟩,rfl⟩
  · intro x y _ _ h
    exact (mono_iff_injective ((d.{u} n).app (Opposite.op ⦋k⦌))).mp inferInstance (congrArg Subtype.val h)

lemma cone₀ : ι₀ ≫ cone.{u} n = 𝟙 _ := by
  ext ⟨⟨m⟩⟩ x
  rfl
lemma cone₁ : ι₁ ≫ cone.{u} n = SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  ext ⟨⟨m⟩⟩ x
  rfl

variable {n} (v : K _⦋0⦌)
abbrev Face (v : K _⦋0⦌) (n : ℕ) :=
  {a : Δ[n] ⟶ K // ∂Δ[n].ι ≫ a = SSet.const v}

def paste (a : Face v n) : (∂Δ[n+1] : SSet) ⟶ K :=
  (square n).desc (SSet.const v) a.val (by rw [comp_const, a.property])

lemma pasteL (a : Face v n) : l n ≫ paste v a = SSet.const v :=
  (square n).inl_desc _ _ _
lemma pasteJ (a : Face v n) : j n ≫ paste v a = a.val :=
  (square n).inr_desc _ _ _

variable [KanComplex K]

lemma move (a b : Face v n) (h : ElementaryHomotopyRel ∂Δ[n] a.val b.val) :
    Extends ∂Δ[n+1].ι (paste v a) ↔ Extends ∂Δ[n+1].ι (paste v b) := by
  obtain ⟨H,h₀,h₁,hc⟩ := h
  have p : IsPushout (t.{u} n ▷ Δ[1]) (∂Δ[n].ι ▷ Δ[1]) (l n ▷ Δ[1]) (j n ▷ Δ[1]) :=
    (tensorRight Δ[1]).map_isPushout (square n)
  have w : t n ▷ Δ[1] ≫ SSet.const v = ∂Δ[n].ι ▷ Δ[1] ≫ H := by
    rw [hc,a.property,comp_const,comp_const]
  let G := p.desc _ _ w
  have gl : l n ▷ Δ[1] ≫ G = SSet.const v := p.inl_desc _ _ _
  have gj : j n ▷ Δ[1] ≫ G = H := p.inr_desc _ _ _
  have e₀ : ι₀ ≫ G = paste v a := by
    apply (square n).hom_ext
    · rw [← ι₀_comp_assoc, gl, comp_const, pasteL]
    · rw [← ι₀_comp_assoc, gj, h₀, pasteJ]
  have e₁ : ι₁ ≫ G = paste v b := by
    apply (square n).hom_ext
    · rw [← ι₁_comp_assoc, gl, comp_const, pasteL]
    · rw [← ι₁_comp_assoc, gj, h₁, pasteJ]
  rw [← e₀, ← e₁]
  exact transport _ G

lemma across {X : Type u} {R : X → X → Prop} (P : X → Prop)
    (h : ∀ x y, R x y → (P x ↔ P y)) {x y : X} (e : Relation.EqvGen R x y) :
    P x ↔ P y := by
  induction e with
  | rel x y r => exact h x y r
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

omit [KanComplex K] in
lemma trivialPaste (n : ℕ) :
    Extends ∂Δ[n+1].ι (paste v (n := n) ⟨SSet.const v,rfl⟩) := by
  refine ⟨SSet.const v,(square n).hom_ext ?_ ?_⟩
  · rw [pasteL,comp_const,comp_const]
  · rw [pasteJ]; rfl

def vertexFace (x : K _⦋0⦌) : Face v 0 :=
  ⟨SSet.const x,boundary.hom_ext₀⟩

omit [KanComplex K] in
lemma edgeMove (x y : K _⦋0⦌) (e : π₀Rel x y) :
    ElementaryHomotopyRel ∂Δ[0] (vertexFace v x).val (vertexFace v y).val := by
  obtain ⟨e⟩ := e
  refine ⟨snd _ _ ≫ yonedaEquiv.symm e.edge, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ι₀_snd, ← stdSimplex.δ_one_eq_const,
      stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, yonedaEquiv_symm_zero]; rfl
  · rw [← Category.assoc, ι₁_snd, ← stdSimplex.δ_zero_eq_const,
      stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, yonedaEquiv_symm_zero]; rfl
  · ext m x
    have hx := x.1.property
    exact False.elim (boundary_zero.le m hx)

lemma fillPaste (h₀ : Subsingleton (π₀ K))
    (hp : ∀ (v : K _⦋0⦌) (n : ℕ), Subsingleton (BasedClasses v (n+1)))
    (a : Face v n) : Extends ∂Δ[n+1].ι (paste v a) := by
  cases n with
  | zero =>
    have e : a = vertexFace v (yonedaEquiv a.val) := by
      apply Subtype.ext
      exact (yonedaEquiv.symm_apply_apply a.val).symm.trans (yonedaEquiv_symm_zero _)
    have r := (π₀.mk_eq_mk_iff (yonedaEquiv a.val) v).mp (Subsingleton.elim _ _)
    have w := across (fun x => Extends ∂Δ[1].ι (paste v (vertexFace v x)))
      (fun x y h => move v _ _ (edgeMove v x y h)) r
    rw [e]
    exact w.mpr (trivialPaste v 0)
  | succ n =>
    let b : Face v (n+1) := ⟨SSet.const v,rfl⟩
    have r := (basedClass_eq_iff v (n := n) a b).mp ((hp v n).elim _ _)
    exact (across (fun x : Face v (n+1) => Extends ∂Δ[n+2].ι (paste v x))
      (fun x y h => move v x y h) r).mpr (trivialPaste v _)

lemma fill (h₀ : Subsingleton (π₀ K))
    (hp : ∀ (v : K _⦋0⦌) (n : ℕ), Subsingleton (BasedClasses v (n+1)))
    (f : (∂Δ[n+1] : SSet) ⟶ K) : Extends ∂Δ[n+1].ι f := by
  obtain ⟨σ,hσ⟩ := KanComplex.hornFilling (l n ≫ f)
  let H := (L n).ι ▷ Δ[1] ≫ cone (n+1) ≫ σ
  have h : ι₀ ≫ H = l n ≫ f := by
    unfold H
    rw [ι₀_comp_assoc, ← Category.assoc (ι₀ : Δ[n+1] ⟶ _), cone₀, Category.id_comp]
    exact hσ.symm
  obtain ⟨G,g₀,g⟩ := hep (l n) f H 1 h
  change ι₀ ≫ G = f at g₀
  let w := σ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n+1)))
  have hl : l n ≫ ι₁ ≫ G = SSet.const w := by
    rw [← ι₁_comp_assoc,g]
    unfold H
    rw [ι₁_comp_assoc, ← Category.assoc (ι₁ : Δ[n+1] ⟶ _),cone₁,const_comp,comp_const]
  let a : Face w n := ⟨j n ≫ ι₁ ≫ G, by
    rw [← Category.assoc, ← (square n).w, Category.assoc, hl, comp_const]⟩
  have e : ι₁ ≫ G = paste w a := (square n).hom_ext
    (hl.trans (pasteL w a).symm) (pasteJ w a).symm
  rw [← g₀, transport _ G, e]
  exact fillPaste w h₀ hp a

omit [KanComplex K] in
lemma ofExtends (i : A ⟶ B) (h : ∀ f : A ⟶ K, Extends i f) :
    HasLiftingProperty i (terminal.from K) := by
  constructor
  intro f g sq
  obtain ⟨x,hx⟩ := h f
  exact ⟨⟨⟨x,hx,terminalIsTerminal.hom_ext _ _⟩⟩⟩

lemma contractFill (h : SimpliciallyHomotopic (𝟙 K) (SSet.const v)) :
    IsTrivialKanFibration (terminal.from K) := by
  intro n
  apply ofExtends
  intro f
  have e := across (R := fun a b : K ⟶ K => Nonempty (SSet.Homotopy a b))
    (fun a => Extends ∂Δ[n].ι (f ≫ a)) (by
      rintro a b ⟨H⟩
      have w := transport ∂Δ[n].ι (f ▷ Δ[1] ≫ H.h)
      rw [ι₀_comp_assoc,ι₁_comp_assoc,H.h₀,H.h₁] at w
      exact w) h
  rw [Category.comp_id,comp_const] at e
  exact e.mpr ⟨SSet.const v,rfl⟩

lemma boundaryTime {m : SimplexCategoryᵒᵖ} (x : (∂Δ[1] : SSet.{u}).obj m)
    (i j : Fin (m.unop.len+1)) :
    stdSimplex.asOrderHom x.val i = stdSimplex.asOrderHom x.val j := by
  have hx : ¬ Function.Surjective (stdSimplex.asOrderHom x.val) := x.property
  by_contra h
  apply hx
  intro y
  have e : stdSimplex.asOrderHom x.val i = y ∨ stdSimplex.asOrderHom x.val j = y := by omega
  exact e.elim (fun a => ⟨i,a⟩) (fun a => ⟨j,a⟩)

def ends (f g : A ⟶ K) : A ⊗ (∂Δ[1] : SSet) ⟶ K where
  app m := ↾fun x => if stdSimplex.asOrderHom x.2.val 0 = 0 then f.app m x.1 else g.app m x.1
  naturality := by
    intro m n a
    ext x
    change (if stdSimplex.asOrderHom x.2.val (a.unop.toOrderHom 0) = 0 then
      f.app n (A.map a x.1) else g.app n (A.map a x.1)) =
      K.map a (if stdSimplex.asOrderHom x.2.val 0 = 0 then f.app m x.1 else g.app m x.1)
    rw [boundaryTime x.2 _ 0]
    split
    · exact congr($(f.naturality a) x.1)
    · exact congr($(g.naturality a) x.1)

def atEnd (A : SSet.{u}) (k : Fin 2) : A ⟶ A ⊗ (∂Δ[1] : SSet) :=
  lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A ≫ boundary.ι k)

omit [KanComplex K] in
lemma relative (h : IsTrivialKanFibration (terminal.from K)) (S : A.Subcomplex)
    (f g : A ⟶ K) (he : S.ι ≫ f = S.ι ≫ g) : ElementaryHomotopyRel S f g := by
  have p := Subcomplex.unionProd.isPushout S ∂Δ[1]
  have w : S.ι ▷ (∂Δ[1] : SSet) ≫ ends f g =
      (S : SSet) ◁ ∂Δ[1].ι ≫ fst _ _ ≫ S.ι ≫ f := by
    ext m x
    change (if stdSimplex.asOrderHom x.2.val 0 = 0 then (S.ι ≫ f).app m x.1 else
      (S.ι ≫ g).app m x.1) = (S.ι ≫ f).app m x.1
    rw [he,ite_self]
  obtain ⟨G,e⟩ := extend (S.unionProd ∂Δ[1]).ι (p.desc _ _ w) (liftsAllMonos _ h _)
  have a : A ◁ ∂Δ[1].ι ≫ G = ends f g := by
    rw [← Subcomplex.unionProd.ι₁_ι S, Category.assoc,e,p.inl_desc]
  refine ⟨G,?_,?_,?_⟩
  · exact congrArg (fun t => atEnd A 1 ≫ t) a
  · exact congrArg (fun t => atEnd A 0 ≫ t) a
  · rw [← Subcomplex.unionProd.ι₂_ι S ∂Δ[1], Category.assoc,e,p.inr_desc]

omit [KanComplex K] in
lemma hom (h : IsTrivialKanFibration (terminal.from K)) (f g : A ⟶ K) :
    ∃ G : A ⊗ Δ[1] ⟶ K, ι₀ ≫ G = f ∧ ι₁ ≫ G = g := by
  obtain ⟨G,a,b,_⟩ := relative h ⊥ f g (Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨G,a,b⟩

omit [KanComplex K] in
lemma connected (h : IsTrivialKanFibration (terminal.from K)) : Subsingleton (π₀ K) := by
  constructor
  intro a b
  obtain ⟨x,rfl⟩ := π₀.mk_surjective a
  obtain ⟨y,rfl⟩ := π₀.mk_surjective b
  obtain ⟨G,hx,hy⟩ := hom h (A := Δ[0]) (SSet.const x) (SSet.const y)
  let r : Δ[1] ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1] :=
    lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have e₀ : stdSimplex.δ 1 ≫ r = ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.ext₀
    · exact stdSimplex.δ_one_eq_const
  have e₁ : stdSimplex.δ 0 ≫ r = ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.ext₀
    · exact stdSimplex.δ_zero_eq_const
  apply π₀.sound
  refine Edge.mk (yonedaEquiv (r ≫ G)) ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,e₀,hx,yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,e₁,hy,yonedaEquiv_const]

omit [KanComplex K] in
lemma based (h : IsTrivialKanFibration (terminal.from K)) (n : ℕ) :
    Subsingleton (BasedClasses v (n+1)) := by
  constructor
  intro a b
  obtain ⟨x,rfl⟩ := basedClass_surjective v n a
  obtain ⟨y,rfl⟩ := basedClass_surjective v n b
  exact (basedClass_eq_iff v x y).mpr (.rel _ _
    (relative h ∂Δ[n+1] x.val y.val (x.property.trans y.property.symm)))

end KanContract
open KanContract

theorem kanContract : Specs.JointFoundations.FND08.kanContractType.{u} := by
  intro K hK
  constructor
  · rintro ⟨⟨v⟩,h₀,hp⟩
    have h : IsTrivialKanFibration (terminal.from K) := by
      intro n
      apply ofExtends
      cases n with
      | zero => exact fun _ => ⟨SSet.const v,boundary.hom_ext₀⟩
      | succ n => exact fill h₀ hp
    exact ⟨h,v,KanContract.hom h _ _⟩
  · rintro ⟨v,hv⟩
    have h := contractFill v hv
    exact ⟨h,⟨v⟩,connected h,fun w => based w h⟩

end JointFoundations.FND08
