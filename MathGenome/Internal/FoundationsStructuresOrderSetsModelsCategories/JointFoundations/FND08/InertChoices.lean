import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.InertChoices
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.WideComposition

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Limits Opposite
open scoped Simplicial
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.WideComposition
open Specs.JointFoundations.FND08.Operadic Specs.JointFoundations.FND08.Choices
namespace JointFoundations.FND08.Choices
open WideKan WideComposition
noncomputable section
universe u
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {E T U : SSet.{u}} {x y z w : E _⦋0⦌}

local instance expQC [Quasicategory E] : Quasicategory (SimplicialExponential T E) where
  hornFilling' n i f l r := by
    let e := exponentialIso T E
    obtain ⟨g,h⟩ := Quasicategory.hornFilling l r (f ≫ e.inv)
    exact ⟨g ≫ e.hom, by rw [← Category.assoc, ← h]; simp⟩

abbrev obj (T : SSet.{u}) (x : E _⦋0⦌) : (SimplicialExponential T E) _⦋0⦌ :=
  SSet.const x

def fam (f : T ⟶ WideMap x y) : Edge (obj T x) (obj T y) :=
  Edge.mk (f ▷ Δ[1] ≫ ev x y) (by
    change T ◁ stdSimplex.δ (1 : Fin 2) ≫ f ▷ Δ[1] ≫ ev x y = SSet.const x
    rw [stdSimplex.δ_one_eq_const]
    change fst _ _ ≫ ι₀ ≫ f ▷ Δ[1] ≫ ev x y = _
    rw [ι₀_comp_assoc,ev_zero,comp_const,comp_const]) (by
    change T ◁ stdSimplex.δ (0 : Fin 2) ≫ f ▷ Δ[1] ≫ ev x y = SSet.const y
    rw [stdSimplex.δ_zero_eq_const]
    change fst _ _ ≫ ι₁ ≫ f ▷ Δ[1] ≫ ev x y = _
    rw [ι₁_comp_assoc,ev_one,comp_const,comp_const])

abbrev cls [Quasicategory E] (f : T ⟶ WideMap x y) := edgeClass (fam f)

lemma readFam (f : T ⟶ WideMap x y) {i : SimplexCategory} (s : T.obj (op i)) :
    yonedaEquiv.symm s ▷ Δ[1] ≫ f ▷ Δ[1] ≫ ev x y = (f.app _ s).val := by
  rw [← Category.assoc, ← comp_whiskerRight,yonedaEquiv_symm_comp,ev_simplex]

lemma calcTri [Quasicategory E] (f : T ⟶ WideMap x y) (g : T ⟶ WideMap y z)
    (h : T ⟶ WideMap x z) : composite f g h ↔ cls f ≫ cls g = cls h := by
  unfold cls
  rw [← EdgeProof.triangle]
  constructor
  · rintro ⟨d,hd,rfl⟩
    have l : d ≫ short x y z ≫ fst _ _ = f := by rw [← Category.assoc,hd,lift_fst]
    have r : d ≫ short x y z ≫ snd _ _ = g := by rw [← Category.assoc,hd,lift_snd]
    refine ⟨Edge.CompStruct.mk (d ▷ Δ[2] ≫ evalTri x y z) ?_ ?_ rfl⟩
    · rw [← l]; rfl
    · rw [← r]; rfl
  · rintro ⟨c⟩
    let D : T ⊗ Δ[2] ⟶ E := c.simplex
    have l : side 2 D = f ▷ Δ[1] ≫ ev x y := c.d₂
    have r : side 0 D = g ▷ Δ[1] ≫ ev y z := c.d₀
    have m : side 1 D = h ▷ Δ[1] ≫ ev x z := c.d₁
    have row {a b : E _⦋0⦌} (k : T ⟶ WideMap a b) (j : Fin 3)
        (e : side j D = k ▷ Δ[1] ≫ ev a b) {i : SimplexCategory} (s : T.obj (op i)) :
        side j (yonedaEquiv.symm s ▷ Δ[2] ≫ D) = (k.app _ s).val := by
      rw [← readFam, ← e]
      unfold side
      rw [whisker_exchange_assoc]
    let d : T ⟶ Tri x y z := {
      app i := TypeCat.ofHom fun s => ⟨yonedaEquiv.symm s ▷ Δ[2] ≫ D,
        (row f 2 l s).symm ▸ (f.app _ s).property,
        (row g 0 r s).symm ▸ (g.app _ s).property,
        (row h 1 m s).symm ▸ (h.app _ s).property⟩
      naturality i j a := by
        apply ConcreteCategory.hom_ext
        intro s
        apply Subtype.ext
        change yonedaEquiv.symm (T.map a s) ▷ Δ[2] ≫ D =
          stdSimplex.map a.unop ▷ Δ[2] ≫ yonedaEquiv.symm s ▷ Δ[2] ≫ D
        rw [← Category.assoc,← comp_whiskerRight,SSet.yonedaEquiv_symm_naturality_left]; rfl }
    refine ⟨d,?_,?_⟩
    · ext ⟨i⟩ s
      · apply Subtype.ext; exact row f 2 l s
      · apply Subtype.ext; exact row g 0 r s
    · ext ⟨i⟩ s
      apply Subtype.ext; exact row h 1 m s

abbrev K (T : SSet.{u}) (e : Edge x y) : T ⟶ WideMap x y := SSet.const (point x y e)

lemma fixedK (e : Edge x y) : fixes e (K T e) := ⟨_,pt_val e,rfl⟩

lemma eqK (e : Edge x y) {g : T ⟶ WideMap x y} (h : fixes e g) : g = K T e := by
  obtain ⟨v,hv,rfl⟩ := h
  exact congrArg SSet.const (Subtype.ext (hv.trans (pt_val e).symm))

lemma famK (e : Edge x y) : (fam (K T e)).edge =
    (snd T Δ[1] ≫ yonedaEquiv.symm e.edge : T ⊗ Δ[1] ⟶ E) := by
  change K T e ▷ Δ[1] ≫ ev x y = _
  ext i s
  change (pt e).val.app i (_,s.2) = _
  rw [pt_val]
  rfl

lemma clsId [Quasicategory E] (T : SSet.{u}) (x : E _⦋0⦌) :
    cls (K T (.id x)) = 𝟙 (vertex (obj T x)) := by
  change edgeClass _ = edgeClass (Edge.id (obj T x))
  congr 1
  apply Edge.ext
  rw [famK,Edge.id_edge,← stdSimplex.σ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,
    comp_const,comp_const]
  change SSet.const x = T ◁ stdSimplex.σ (0 : Fin 1) ≫ SSet.const x
  rw [comp_const]

lemma path {a b : T ⟶ U} (H : T ⊗ Δ[1] ⟶ U) (l : ι₀ ≫ H = a) (r : ι₁ ≫ H = b) :
    SimpliciallyHomotopic a b :=
  .rel _ _ ⟨{ h := H, h₀ := l, h₁ := r, rel := by ext i s; exact False.elim s.1.property }⟩

variable [Quasicategory E]

lemma uniqueComp {f : T ⟶ WideMap x y} {g : T ⟶ WideMap y z}
    {h : T ⟶ WideMap x z} (e : composite f g h) :
    SimpliciallyHomotopic (lift f g ≫ theory.compose x y z) h := by
  obtain ⟨d,l,rfl⟩ := e
  obtain ⟨H,a,b,_⟩ := theory.leftInv x y z
  apply path (d ▷ Δ[1] ≫ H ≫ long x y z)
  · rw [ι₀_comp_assoc,← Category.assoc ι₀,a,← l]; simp [Theory.compose]
  · rw [ι₁_comp_assoc,← Category.assoc ι₁,b]; simp

lemma same {f g : T ⟶ WideMap x y} (h : cls f = cls g) :
    SimpliciallyHomotopic f g := by
  have a := uniqueComp ((calcTri (K T (.id x)) f f).mpr (by rw [clsId,Category.id_comp]))
  have b := uniqueComp ((calcTri (K T (.id x)) f g).mpr (by rw [clsId,Category.id_comp,h]))
  exact .trans _ _ _ (.symm _ _ a) b

theorem units : Specs.JointFoundations.FND08.Choices.units.{u} := by
  rintro E T _ x y f h (⟨i,hi,c⟩|⟨i,hi,c⟩)
  · apply same
    rw [← (calcTri _ _ _).mp c,eqK _ hi,clsId,Category.id_comp]
  · apply same
    rw [← (calcTri _ _ _).mp c,eqK _ hi,clsId,Category.comp_id]

theorem associativity : Specs.JointFoundations.FND08.Choices.associativity.{u} := by
  intro E T _ x y z w f g h u v l r a b c d
  apply same
  rw [← (calcTri _ _ _).mp c,← (calcTri _ _ _).mp d,← (calcTri _ _ _).mp a,
    ← (calcTri _ _ _).mp b,Category.assoc]

attribute [local instance] uliftCategory
variable {p : E ⟶ Base} {m n : FinStar} {a : m ⟶ n}

omit [Quasicategory E] in
lemma byVertices (f : T ⟶ WideMap x y)
    (h : ∀ t : T _⦋0⦌, (f.app _ t).val ≫ p = snd _ _ ≫ line a) :
    f ▷ Δ[1] ≫ ev x y ≫ p = snd _ _ ≫ line a := by
  let F := f ▷ Δ[1] ≫ ev x y ≫ p
  let G := snd T Δ[1] ≫ line a
  have column (t : T _⦋0⦌) : yonedaEquiv.symm t ▷ Δ[1] ≫ F =
      yonedaEquiv.symm t ▷ Δ[1] ≫ G := by
    unfold F G
    rw [← Category.assoc (f ▷ _),← Category.assoc,
      readFam,h]; simp
  change F = G
  apply Ordinary.extEdges
  rintro ⟨s,d⟩
  let b := yonedaEquiv.symm s
  let k := yonedaEquiv.symm d
  let q := b ⊗ₘ k
  have e : half 1 0 ≫ q ≫ F = half 1 0 ≫ q ≫ G := by
    apply Recovery.horn_inj (i := (1 : Fin 3)) (by decide) (by decide)
    apply horn₂₁.isPushout.hom_ext
    · rw [horn.ι_ι_assoc,horn.ι_ι_assoc,← Category.assoc,← Category.assoc _ _ (q ≫ G),halves.1]
      let v := k.app _ (stdSimplex.obj₀Equiv.symm 0)
      have vk : ι₀ ≫ q = b ≫ lift (𝟙 T) (SSet.const v) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [q,v]
      rw [← Category.assoc,← Category.assoc _ q G,vk]
      obtain ⟨i,hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      rw [← hi]
      have eq := column (T.δ 1 s)
      fin_cases i
      · have l : ι₀ ≫ F = SSet.const (p.app _ x) := by
          unfold F; rw [ι₀_comp_assoc,← Category.assoc ι₀,ev_zero]; simp
        have r : ι₀ ≫ G = SSet.const ((line a).app _ (stdSimplex.obj₀Equiv.symm 0)) := by
          simp [G]
        have u := congrArg (fun g => ι₀ ≫ g) eq
        rw [ι₀_comp_assoc _ F,ι₀_comp_assoc _ G,l,r,comp_const,comp_const] at u
        change (b ≫ ι₀) ≫ F = (b ≫ ι₀) ≫ G
        rw [Category.assoc,Category.assoc,l,r,comp_const,comp_const]
        exact congrArg (fun g => stdSimplex.isTerminalObj₀.from Δ[1] ≫ g) u
      · have l : ι₁ ≫ F = SSet.const (p.app _ y) := by
          unfold F; rw [ι₁_comp_assoc,← Category.assoc ι₁,ev_one]; simp
        have r : ι₁ ≫ G = SSet.const ((line a).app _ (stdSimplex.obj₀Equiv.symm 1)) := by
          simp [G]
        have u := congrArg (fun g => ι₁ ≫ g) eq
        rw [ι₁_comp_assoc _ F,ι₁_comp_assoc _ G,l,r,comp_const,comp_const] at u
        change (b ≫ ι₁) ≫ F = (b ≫ ι₁) ≫ G
        rw [Category.assoc,Category.assoc,l,r,comp_const,comp_const]
        exact congrArg (fun g => stdSimplex.isTerminalObj₀.from Δ[1] ≫ g) u
    · rw [horn.ι_ι_assoc,horn.ι_ι_assoc,← Category.assoc,← Category.assoc _ _ (q ≫ G),halves.2.1]
      have cq : col 0 ≫ q = (insert Δ[1] ≫ (Δ[0] : SSet.{u}) ◁ k) ≫
          yonedaEquiv.symm (T.δ 0 s) ▷ Δ[1] := by
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm]
        unfold col q b
        simp [tensorHom_def,comp_whiskerRight,whisker_exchange_assoc]
        rw [← whisker_exchange]
      rw [← Category.assoc,← Category.assoc _ q G,cq,Category.assoc,Category.assoc,column]; simp only [Category.assoc]
  have r := congrArg (fun g => stdSimplex.δ (1 : Fin 3) ≫ g) e
  rw [← Category.assoc,← Category.assoc _ _ (q ≫ G),halves.2.2.1] at r
  have j : diag ≫ q = (SSet.yonedaEquiv (X := T ⊗ Δ[1]) (n := ⦋1⦌)).symm (s,d) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [WideComposition.diag,q,b,k] <;> rfl
  rw [← Category.assoc,← Category.assoc _ q G,j,SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp] at r
  exact yonedaEquiv.symm.injective r

omit [Quasicategory E] in
lemma restrict (f : T ⟶ WideMap x y)
    (h : ∀ t : T _⦋0⦌, (f.app _ t).val ≫ p = snd _ _ ≫ line a) :
    ∃ g : T ⟶ M p x y a, g ≫ (relative p x y a).ι = f := by
  refine ⟨Subcomplex.lift f ?_,rfl⟩
  rintro ⟨i⟩ _ ⟨s,rfl⟩
  change (f.app _ s).val ≫ p = _
  rw [← readFam,Category.assoc,Category.assoc,byVertices f h]
  simp

abbrev Over (p : E ⟶ Base) (a : m ⟶ n) (e : Edge x y) :=
  yonedaEquiv.symm e.edge ≫ p = line a

omit [Quasicategory E] in
lemma mem (e : Edge x y) :
    (point x y e).val ≫ p = snd _ _ ≫ line a ↔ Over p a e := by
  change (pt e).val ≫ p = _ ↔ _
  rw [pt_val,Category.assoc]
  constructor
  · intro h
    have r := congrArg (fun g => WideComposition.insert Δ[1] ≫ g) h
    simpa only [← Category.assoc,insert_snd,Category.id_comp] using r
  · intro h; rw [h]

omit [Quasicategory E] in
lemma canonical (p : E ⟶ Base) (e : Edge x y) : Over p (arrow p e) e := by
  unfold Over line arrow
  rw [SSet.yonedaEquiv_symm_comp]
  suffices ∀ {b c : Base.{u} _⦋0⦌} (d : Edge b c), d.edge =
      (nerve.edgeMk (nerve.homEquiv d)).edge from congrArg _ (this (e.map p))
  intro b c d
  obtain ⟨b,rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨c,rfl⟩ := nerveEquiv.symm.surjective c
  obtain ⟨v,rfl⟩ := nerve.edgeMk_surjective d
  rw [nerve.homEquiv_edgeMk]

omit [Quasicategory E] in
lemma ends {e : Edge x y} (h : Over p a (x := x) (y := y) e) : arity p x = m ∧ arity p y = n := by
  unfold Over line at h
  rw [SSet.yonedaEquiv_symm_comp] at h
  have eq := SSet.yonedaEquiv.symm.injective h
  have u := congrArg (Base.δ 1) eq
  have v := congrArg (Base.δ 0) eq
  change Base.δ 1 (e.map p).edge = _ at u
  change Base.δ 0 (e.map p).edge = _ at v
  rw [Edge.src_eq,Edge.src_eq] at u
  rw [Edge.tgt_eq,Edge.tgt_eq] at v
  unfold arity
  rw [u,v]
  simp

lemma constantTri (T : SSet.{u}) {e : Edge x y} {d : Edge y z} {c : Edge x z}
    (h : Nonempty (Edge.CompStruct e d c)) :
    cls (K T e) ≫ cls (K T d) = cls (K T c) := by
  obtain ⟨r⟩ := h
  apply (EdgeProof.triangle _ _ _).mp
  refine ⟨Edge.CompStruct.mk (snd T Δ[2] ≫ yonedaEquiv.symm r.simplex) ?_ ?_ ?_⟩
  all_goals
    rw [famK]
    change T ◁ stdSimplex.δ _ ≫ snd T Δ[2] ≫ _ = _
    simp

omit [Quasicategory E] in
lemma preTri {f : T ⟶ WideMap x y} {g : T ⟶ WideMap y z} {h : T ⟶ WideMap x z}
    (q : composite f g h) (k : U ⟶ T) : composite (k ≫ f) (k ≫ g) (k ≫ h) := by
  obtain ⟨d,l,r⟩ := q
  exact ⟨k ≫ d,by rw [Category.assoc,l]; simp,by rw [Category.assoc,r]⟩

lemma atPoint {f : T ⟶ WideMap x y} {g : T ⟶ WideMap y z} {h : T ⟶ WideMap x z}
    (q : composite f g h) (s : T _⦋0⦌) {e : Edge x y} {d : Edge y z} {c : Edge x z}
    (l : f.app _ s = point x y e) (r : g.app _ s = point y z d)
    (v : h.app _ s = point x z c) : Nonempty (Edge.CompStruct e d c) := by
  obtain ⟨b,u,w⟩ := q
  have t := theory.triangle (b.app _ s)
  change theory.classes x z (π₀.mk ((b ≫ long x y z).app _ s)) =
    theory.classes x y (π₀.mk ((b ≫ short x y z).app _ s).1) ≫
    theory.classes y z (π₀.mk ((b ≫ short x y z).app _ s).2) at t
  rw [w,u,v] at t
  change theory.classes x z (π₀.mk (theory.point x z c)) =
    theory.classes x y (π₀.mk (f.app _ s)) ≫ theory.classes y z (π₀.mk (g.app _ s)) at t
  rw [l,r] at t
  exact (EdgeProof.triangle _ _ _).mpr (by
    rw [← theory.represents e,← theory.represents d,← theory.represents c]; exact t.symm)

omit [Quasicategory E] in
lemma follow {k : FinStar} {b : n ⟶ k} {e : Edge x y} {d : Edge y z} {c : Edge x z}
    (he : Over p a e) (hd : Over p b d) (hc : Nonempty (Edge.CompStruct e d c)) :
    Over p (a ≫ b) c := by
  obtain ⟨r⟩ := hc
  let s := r.map p
  let t := ((nerve.nonempty_compStruct_iff (x₀ := ULift.up.{u} m)
    (x₁ := ULift.up n) (x₂ := ULift.up k) a b (a ≫ b)).mpr rfl).some
  have eq : yonedaEquiv.symm s.simplex = yonedaEquiv.symm t.simplex := by
    apply Recovery.horn_inj (i := (1 : Fin 3)) (by decide) (by decide)
    apply horn₂₁.isPushout.hom_ext
    · rw [horn.ι_ι_assoc,horn.ι_ι_assoc]
      simp only [stdSimplex.δ_comp_yonedaEquiv_symm,s.d₂,t.d₂]
      unfold Over at he; rw [SSet.yonedaEquiv_symm_comp] at he
      exact he
    · rw [horn.ι_ι_assoc,horn.ι_ι_assoc]
      simp only [stdSimplex.δ_comp_yonedaEquiv_symm,s.d₀,t.d₀]
      unfold Over at hd; rw [SSet.yonedaEquiv_symm_comp] at hd
      exact hd
  unfold Over line
  rw [SSet.yonedaEquiv_symm_comp]
  exact congrArg yonedaEquiv.symm (s.d₁.symm.trans
    ((congrArg (Base.δ 1) (yonedaEquiv.symm.injective eq)).trans t.d₁))

omit [Quasicategory E] in
lemma idOver (p : E ⟶ Base) (x : E _⦋0⦌) : Over p (𝟙 (arity p x)) (.id x) := by
  have h := canonical p (.id x)
  unfold arrow at h
  rw [Edge.map_id,nerve.homEquiv_id] at h
  exact h

lemma existsComp (e : Edge x y) (d : Edge y z) :
    ∃ c : Edge x z, Nonempty (Edge.CompStruct e d c) := by
  obtain ⟨c,h⟩ := EdgeProof.surj (edgeClass e ≫ edgeClass d)
  exact ⟨c,(EdgeProof.triangle _ _ _).mpr h.symm⟩

lemma vertTrans {e : Edge x y} {d : Edge y z} (he : vertical p n e) (hd : vertical p n d) :
    ∃ c : Edge x z, vertical p n c := by
  obtain ⟨u,i,v,⟨l⟩,⟨r⟩⟩ := he
  obtain ⟨w,j,t,⟨s⟩,⟨q⟩⟩ := hd
  obtain ⟨c,hc⟩ := existsComp e d
  obtain ⟨b,hb⟩ := existsComp j i
  refine ⟨c,follow u w hc,b,follow t v hb,?_,?_⟩
  all_goals
    apply (EdgeProof.triangle _ _ _).mpr
    rw [← (EdgeProof.triangle _ _ _).mp hc,← (EdgeProof.triangle _ _ _).mp hb,Category.assoc]
  · rw [← Category.assoc (edgeClass d),(EdgeProof.triangle _ _ _).mp ⟨s⟩,edgeTheory.unit,Category.id_comp]
    exact (EdgeProof.triangle _ _ _).mp ⟨l⟩
  · rw [← Category.assoc (edgeClass i),(EdgeProof.triangle _ _ _).mp ⟨r⟩,edgeTheory.unit,Category.id_comp]
    exact (EdgeProof.triangle _ _ _).mp ⟨q⟩

omit [Quasicategory E] in
lemma components {f g : T ⟶ U} (h : SimpliciallyHomotopic f g) (s : π₀ T) :
    mapπ₀ f s = mapπ₀ g s := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik
  | rel f g h =>
    obtain ⟨t,rfl⟩ := π₀.mk_surjective s
    obtain ⟨H⟩ := h
    rw [mapπ₀_mk,mapπ₀_mk]
    obtain ⟨e,_⟩ := edgeOf (a := f.app _ t) (b := g.app _ t)
      (lift (SSet.const t) (𝟙 Δ[1]) ≫ H.h)
      (by rw [stdSimplex.δ_one_eq_const]
          change SSet.const t ≫ ι₀ ≫ H.h = _
          rw [H.h₀]; simp)
      (by rw [stdSimplex.δ_zero_eq_const]
          change SSet.const t ≫ ι₁ ≫ H.h = _
          rw [H.h₁]; simp)
    exact π₀.sound e

omit [Quasicategory E] in
lemma bijective {f : T ⟶ U} (h : SimplicialHomotopyEquivalence f) : Function.Bijective (mapπ₀ f) := by
  obtain ⟨g,l,r⟩ := h
  exact Function.bijective_iff_has_inverse.mpr ⟨mapπ₀ g,
    fun t => by rw [← mapπ₀_comp_apply,components l,mapπ₀_id_apply],
    fun t => by rw [← mapπ₀_comp_apply,components r,mapπ₀_id_apply]⟩

abbrev rp {e : Edge x y} (h : Over p a e) : (M p x y a) _⦋0⦌ :=
  ⟨point x y e,(mem e).mpr h⟩

omit [Quasicategory E] in
lemma unpack (t : (M p x y a) _⦋0⦌) : ∃ e : Edge x y, ∃ h : Over p a e, t = rp h := by
  obtain ⟨e,he⟩ := (point x y).surjective t.val
  refine ⟨e,(mem _).mp ?_,Subtype.ext he.symm⟩
  rw [he]; exact t.property

lemma rpEq {e d : Edge x y} (h : Over p a e) (k : Over p a d) :
    π₀.mk (rp h) = π₀.mk (rp k) ↔ edgeClass e = edgeClass d := by
  constructor
  · intro q
    rw [← rep e,← rep d]
    exact congrArg (fun s => desc x y (mapπ₀ (relative p x y a).ι s)) q
  · intro q
    obtain ⟨r⟩ := (WideComposition.rel e d).mpr q
    have s : r.edge ∈ (relative p x y a).obj (op ⦋1⦌) := by
      obtain ⟨g,hg⟩ := restrict (p := p) (a := a) (yonedaEquiv.symm r.edge) (by
        intro t
        obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
        fin_cases i
        · have u := stdSimplex.δ_comp_yonedaEquiv_symm r.edge (1 : Fin 2)
          rw [stdSimplex.δ_one_eq_const,r.src_eq] at u
          rw [← yonedaEquiv_symm_zero,SSet.yonedaEquiv_symm_comp] at u
          exact (show _ from (congrArg (fun t : (WideMap x y) _⦋0⦌ => t.val ≫ p) (SSet.yonedaEquiv.symm.injective u)).trans ((mem _).mpr h))
        · have u := stdSimplex.δ_comp_yonedaEquiv_symm r.edge (0 : Fin 2)
          rw [stdSimplex.δ_zero_eq_const,r.tgt_eq] at u
          rw [← yonedaEquiv_symm_zero,SSet.yonedaEquiv_symm_comp] at u
          exact (congrArg (fun t : (WideMap x y) _⦋0⦌ => t.val ≫ p) (SSet.yonedaEquiv.symm.injective u)).trans ((mem _).mpr k))
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv r.edge,← hg]
      exact (yonedaEquiv g).property
    exact π₀.sound (Edge.mk ⟨r.edge,s⟩ (Subtype.ext r.src_eq) (Subtype.ext r.tgt_eq) :
      Edge (rp h) (rp k))

lemma divide {e : Edge x y} (he : CoCartesian p e) (b : arity p y ⟶ arity p z)
    (f : Edge x z) (hf : Over p (arrow p e ≫ b) f) :
    ∃ c : Edge y z, Over p b c ∧ Nonempty (Edge.CompStruct e c f) := by
  obtain ⟨i,h,hi,q,hh⟩ := he z b
  rw [eqK e hi] at q
  obtain ⟨t,ht⟩ := (bijective hh).2 (π₀.mk (rp hf))
  obtain ⟨s,rfl⟩ := π₀.mk_surjective t
  obtain ⟨c,hc,rfl⟩ := unpack s
  obtain ⟨d,hd,w⟩ := unpack (h.app _ (rp hc))
  rw [mapπ₀_mk,w] at ht
  refine ⟨c,hc,(EdgeProof.triangle _ _ _).mpr ?_⟩
  rw [← (rpEq hd hf).mp ht]
  exact (EdgeProof.triangle _ _ _).mp (atPoint q (rp hc) (by simp [K]) rfl (congrArg Subtype.val w))

lemma cancelPre {e : Edge x y} (he : CoCartesian p e) {c d : Edge y z}
    {b : arity p y ⟶ arity p z} (hc : Over p b c) (hd : Over p b d)
    (eq : edgeClass e ≫ edgeClass c = edgeClass e ≫ edgeClass d) : edgeClass c = edgeClass d := by
  obtain ⟨i,h,hi,q,hh⟩ := he z b
  rw [eqK e hi] at q
  apply (rpEq hc hd).mp
  apply (bijective hh).1
  obtain ⟨u,hu,l⟩ := unpack (h.app _ (rp hc))
  obtain ⟨v,hv,r⟩ := unpack (h.app _ (rp hd))
  rw [mapπ₀_mk,mapπ₀_mk,l,r,rpEq]
  have a := atPoint q (rp hc) (e := e) (d := c) (c := u) (by simp [K]) rfl (congrArg Subtype.val l)
  have b' := atPoint q (rp hd) (e := e) (d := d) (c := v) (by simp [K]) rfl (congrArg Subtype.val r)
  rw [← (EdgeProof.triangle _ _ _).mp a,← (EdgeProof.triangle _ _ _).mp b',eq]

omit [Quasicategory E] in
lemma transportLine {m n k : FinStar} (a : m ⟶ n) (r : n = k) :
    line.{u} (a ≫ eqToHom r) = line a := by subst k; rfl

omit [Quasicategory E] in
lemma transportId {m n k : FinStar} (r : m = k) (s : n = k) :
    line.{u} (eqToHom (r.trans s.symm)) = line (𝟙 k) := by subst m; subst n; rfl

lemma comparisonOne {e : Edge x y} {f : Edge x z}
    (h : Over p a e) (k : Over p a f) (he : CoCartesian p e) :
    ∃ c : Edge y z, Over p (𝟙 n) c ∧ edgeClass e ≫ edgeClass c = edgeClass f := by
  let r := (ends h).2
  let s := (ends k).2
  obtain ⟨c,hc,t⟩ := divide he (eqToHom (r.trans s.symm)) f (by
    unfold Over
    rw [transportLine,← canonical p e,h,k])
  unfold Over at hc
  rw [transportId r s] at hc
  exact ⟨c,hc,(EdgeProof.triangle _ _ _).mp t⟩

lemma inverseLaw {e : Edge x y} {f : Edge x z} {c : Edge y z} {d : Edge z y}
    (he : CoCartesian p e) (hc : Over p (𝟙 n) c) (hd : Over p (𝟙 n) d)
    (l : edgeClass e ≫ edgeClass c = edgeClass f)
    (r : edgeClass f ≫ edgeClass d = edgeClass e) :
    Nonempty (Edge.CompStruct c d (.id y)) := by
  obtain ⟨b,t⟩ := existsComp c d
  have u : Over p (𝟙 n) b := follow hc hd t
  have v := (EdgeProof.triangle _ _ _).mp t
  have w : Over p (𝟙 (arity p y)) b := by rw [(ends hc).1]; exact u
  apply (EdgeProof.triangle _ _ _).mpr
  rw [v]
  apply cancelPre he w (idOver p y)
  rw [← v,← Category.assoc,l,r,edgeTheory.unit,Category.comp_id]

theorem comparison : Specs.JointFoundations.FND08.Choices.comparison.{u} := by
  intro E _ p x y z m n a e f h k he hf
  obtain ⟨c,hc,l⟩ := comparisonOne h k he
  obtain ⟨d,hd,r⟩ := comparisonOne k h hf
  exact ⟨c,⟨hc,d,hd,inverseLaw he hc hd l r,inverseLaw hf hd hc r l⟩,
    (EdgeProof.triangle _ _ _).mpr l⟩

open private pairEnds ends_mono from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cells

lemma direct {f g : T ⟶ WideMap x y} (eq : cls f = cls g) :
    ∃ H : T ⊗ Δ[1] ⟶ WideMap x y, ι₀ ≫ H = f ∧ ι₁ ≫ H = g := by
  obtain ⟨d,l,u⟩ := (calcTri (K T (.id x)) f f).mpr (by rw [clsId,Category.id_comp])
  obtain ⟨e,r,v⟩ := (calcTri (K T (.id x)) f g).mpr (by rw [clsId,Category.id_comp,eq])
  have := ends_mono T
  have := liftsAllMonos _ (theory.trivial x x y) (pairEnds (ι₀ : T ⟶ _) ι₁)
  have sq : CommSq (pairEnds d e) (pairEnds ι₀ ι₁) (short x x y)
      (fst _ _ ≫ lift (K T (.id x)) f) := by
    constructor
    apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro s
    all_goals
      cases s with
      | inl t => exact congr($(l).app i t)
      | inr t => exact congr($(r).app i t)
  have a : ι₀ ≫ sq.lift = d := by
    ext i s; exact congr($(sq.fac_left).app i (Sum.inl s))
  have b : ι₁ ≫ sq.lift = e := by
    ext i s; exact congr($(sq.fac_left).app i (Sum.inr s))
  exact ⟨sq.lift ≫ long x x y,by rw [← Category.assoc,a,u],by rw [← Category.assoc,b,v]⟩

lemma relativeDirect {f g : T ⟶ M p x y a}
    (eq : cls (f ≫ (relative p x y a).ι) = cls (g ≫ (relative p x y a).ι)) :
    ∃ H : T ⊗ Δ[1] ⟶ M p x y a, ι₀ ≫ H = f ∧ ι₁ ≫ H = g := by
  obtain ⟨H,l,r⟩ := direct eq
  obtain ⟨J,u⟩ := restrict (p := p) (a := a) H (by
    rintro ⟨s,t⟩
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · change ((ι₀ ≫ H).app _ s).val ≫ p = _
      rw [l]; exact (f.app _ s).property
    · change ((ι₁ ≫ H).app _ s).val ≫ p = _
      rw [r]; exact (g.app _ s).property)
  exact ⟨J,(cancel_mono (relative p x y a).ι).mp (by rw [Category.assoc,u,l]),
    (cancel_mono (relative p x y a).ι).mp (by rw [Category.assoc,u,r])⟩

lemma postExists {c : Edge y z} (hc : Over p (𝟙 n) c) (a : m ⟶ n) (x : E _⦋0⦌) :
    ∃ h : M p x y a ⟶ M p x z a,
      composite (relative p x y a).ι (K _ c) (h ≫ (relative p x z a).ι) := by
  let i := (relative p x y a).ι
  let d := lift i (K _ c) ≫ theory.sectionMap x y z
  let f := d ≫ long x y z
  have q : composite i (K _ c) f :=
    ⟨d,by unfold d; rw [Category.assoc,theory.rightInv,Category.comp_id],rfl⟩
  obtain ⟨h,r⟩ := restrict (p := p) (a := a) f (by
    intro t
    obtain ⟨e,he,rfl⟩ := unpack t
    obtain ⟨b,hb⟩ := (point x z).surjective (f.app _ (rp he))
    rw [← hb,mem]
    exact follow he hc (atPoint q (rp he) rfl (by simp [K]) hb.symm))
  exact ⟨h,by rw [r]; exact q⟩

def Ret {A B : SSet.{u}} (f : A ⟶ B) (g : B ⟶ A) : Prop :=
  ∃ H : A ⊗ Δ[1] ⟶ A, ι₀ ≫ H = f ≫ g ∧ ι₁ ≫ H = 𝟙 A

lemma postRet {c : Edge y z} {d : Edge z y} (t : Nonempty (Edge.CompStruct c d (.id y)))
    {h : M p x y a ⟶ M p x z a} {k : M p x z a ⟶ M p x y a}
    (l : composite (relative p x y a).ι (K _ c) (h ≫ (relative p x z a).ι))
    (r : composite (relative p x z a).ι (K _ d) (k ≫ (relative p x y a).ι)) :
    Ret h k := by
  apply relativeDirect (f := h ≫ k) (g := 𝟙 _)
  have hr := preTri r h
  have u : h ≫ K _ d = K _ d := comp_const _ _
  rw [u] at hr
  rw [Category.assoc,Category.id_comp,← (calcTri _ _ _).mp hr,← (calcTri _ _ _).mp l,
    Category.assoc,constantTri _ t,clsId,Category.comp_id]

lemma postInverse {c : Edge y z} (hc : vertical p n c) {a : m ⟶ n}
    {h : M p x y a ⟶ M p x z a}
    (l : composite (relative p x y a).ι (K _ c) (h ≫ (relative p x z a).ι)) :
    ∃ k, Ret h k ∧ Ret k h := by
  obtain ⟨_,d,hd,u,v⟩ := hc
  obtain ⟨k,r⟩ := postExists hd a x
  exact ⟨k,postRet u l r,postRet v r l⟩

lemma equivRet {f : T ⟶ U} {g : U ⟶ T} (l : Ret f g) (r : Ret g f) :
    SimplicialHomotopyEquivalence f := by
  obtain ⟨H,a,b⟩ := l
  obtain ⟨J,c,d⟩ := r
  exact ⟨g,path H a b,path J c d⟩

theorem postEquivalence : Specs.JointFoundations.FND08.Choices.postEquivalence.{u} := by
  intro E _ p x y z n c hc a
  obtain rfl := (ends (show Over p (𝟙 n) c from hc.1)).1
  obtain ⟨h,l⟩ := postExists (show Over p (𝟙 _) c from hc.1) a x
  refine ⟨⟨h,K _ c,fixedK _,l⟩,?_⟩
  rintro f ⟨i,hi,t⟩
  rw [eqK _ hi] at t
  obtain ⟨g,u,v⟩ := postInverse hc t
  exact equivRet u v

variable {I : Type} {A B : I → SSet.{u}}

abbrev productMap (f : ∀ i, A i ⟶ B i) : ∏ᶜ A ⟶ ∏ᶜ B :=
  Pi.lift (fun i => Pi.π A i ≫ f i)

lemma prodRet (f : ∀ i, A i ⟶ B i) (g : ∀ i, B i ⟶ A i) (h : ∀ i, Ret (f i) (g i)) :
    Ret (productMap f) (productMap g) := by
  unfold Ret at h
  choose H l r using h
  refine ⟨Pi.lift (fun i => Pi.π A i ▷ Δ[1] ≫ H i),?_,?_⟩
  · apply Pi.hom_ext; intro i
    simp only [Category.assoc,Pi.lift_comp_π,productMap,Pi.lift_comp_π_assoc,ι₀_comp_assoc,l]
  · apply Pi.hom_ext; intro i
    simp only [Category.assoc,Pi.lift_comp_π,ι₁_comp_assoc,r,Category.comp_id,Category.id_comp]

lemma whiskerHom {f g : T ⟶ U} (h : SimpliciallyHomotopic f g) {L R : SSet.{u}}
    (a : L ⟶ T) (b : U ⟶ R) : SimpliciallyHomotopic (a ≫ f ≫ b) (a ≫ g ≫ b) := by
  induction h with
  | rel f g t =>
    obtain ⟨H⟩ := t
    apply path (a ▷ Δ[1] ≫ H.h ≫ b)
    · rw [ι₀_comp_assoc,← Category.assoc ι₀,H.h₀]
    · rw [ι₁_comp_assoc,← Category.assoc ι₁,H.h₁]
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik

lemma equivComp {V : SSet.{u}} {f : T ⟶ U} {g : U ⟶ V}
    (l : SimplicialHomotopyEquivalence f) (r : SimplicialHomotopyEquivalence g) :
    SimplicialHomotopyEquivalence (f ≫ g) := by
  obtain ⟨a,u,v⟩ := l
  obtain ⟨b,s,t⟩ := r
  refine ⟨b ≫ a,.trans _ _ _ ?_ u,.trans _ _ _ ?_ t⟩
  · simpa only [Category.assoc,Category.id_comp] using whiskerHom s f a
  · simpa only [Category.assoc,Category.id_comp] using whiskerHom v b g

lemma transfer {ys zs : Index p y → E _⦋0⦌} {e : ∀ j, Edge y (ys j)}
    {f : ∀ j, Edge y (zs j)} (he : projections p y ys e) (hf : projections p y zs f)
    (x : E _⦋0⦌) (a : arity p x ⟶ arity p y) :
    test p y ys e x a → test p y zs f x a := by
  let Y := fun j : Index p y => M p x (ys j) (a ≫ rho j)
  let Z := fun j : Index p y => M p x (zs j) (a ≫ rho j)
  rintro ⟨h,hh,hj⟩
  have step (j : Index p y) :
      ∃ (k : Y j ⟶ Z j) (l : Z j ⟶ Y j), Ret k l ∧ Ret l k ∧
        composite (relative p x y a).ι (K _ (f j))
          (h ≫ Pi.π Y j ≫ k ≫ (relative p x (zs j) (a ≫ rho j)).ι) := by
    obtain ⟨c,hc,t⟩ := comparison p (rho (n := arity p y) j) (e j) (f j)
      (he j).1 (hf j).1 (he j).2 (hf j).2
    obtain ⟨k,q⟩ := postExists (show Over p (𝟙 (FinStar.mk 1)) c from hc.1) (a ≫ rho j) x
    obtain ⟨l,u,v⟩ := postInverse hc q
    refine ⟨k,l,u,v,?_⟩
    obtain ⟨g,hg,r⟩ := hj j
    rw [eqK _ hg] at r
    have w := preTri q (h ≫ Pi.π Y j)
    have d : (h ≫ Pi.π Y j) ≫ K _ c = K _ c := comp_const _ _
    rw [d,Category.assoc,Category.assoc] at w
    apply (calcTri _ _ _).mpr
    rw [← (calcTri _ _ _).mp w,← (calcTri _ _ _).mp r,Category.assoc,constantTri _ t]
  choose k l u v w using step
  refine ⟨h ≫ productMap k,equivComp hh (equivRet (prodRet k l u) (prodRet l k v)),?_⟩
  intro j
  refine ⟨K _ (f j),fixedK _,?_⟩
  simpa only [productMap,Category.assoc,Pi.lift_comp_π_assoc] using w j

lemma transferTuple {ys zs : Index p y → E _⦋0⦌} {e : ∀ j, Edge y (ys j)}
    {f : ∀ j, Edge y (zs j)} (he : projections p y ys e) (hf : projections p y zs f)
    (ts : Index p y → E _⦋0⦌) : realizes p ys ts → realizes p zs ts := by
  intro h j
  obtain ⟨c,hc,_⟩ := comparison p (rho (n := arity p y) j) (f j) (e j)
    (hf j).1 (he j).1 (hf j).2 (he j).2
  obtain ⟨d,hd⟩ := h j
  exact vertTrans hc hd

theorem independence : Specs.JointFoundations.FND08.Choices.independence.{u} := by
  intro E _ p y ys zs e f he hf
  exact ⟨fun x a => ⟨transfer he hf x a,transfer hf he x a⟩,
    fun ts => ⟨transferTuple he hf ts,transferTuple hf he ts⟩⟩

end
end JointFoundations.FND08.Choices
