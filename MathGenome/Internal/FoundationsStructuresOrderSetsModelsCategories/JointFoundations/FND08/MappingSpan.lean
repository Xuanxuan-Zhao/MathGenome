import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.MappingSpan
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Prism
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.WideKan
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cells
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RealizationHomotopy
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_04

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits SSet Opposite
open scoped Simplicial
open Specs.JointFoundations.FND08 MappingSpan
namespace JointFoundations.FND08.MappingSpan
noncomputable section
universe u v
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {X Y T U : SSet.{u}} {x y : X _⦋0⦌} {n : ℕ}

lemma goodOfLift (p : X ⟶ Y) (h : IsTrivialKanFibration p) : Good p := by
  obtain ⟨s,e,H,h₀,h₁,_⟩ := sectionHomotopy p h
  refine ⟨h,homotopyEquivalenceWeak p ⟨s,.rel _ _ ⟨?_⟩,by rw [e]; exact .refl _⟩⟩
  exact ⟨H,h₀,h₁,by ext i z; exact False.elim z.1.property⟩

def transpose (g : T ⊗ Δ[1] ⟶ X) : T ⟶ (ihom Δ[1]).obj X :=
  curry ((β_ _ _).hom ≫ g)

lemma transPre (f : U ⟶ T) (g : T ⊗ Δ[1] ⟶ X) :
    f ≫ transpose g = transpose (f ▷ Δ[1] ≫ g) := by
  unfold transpose
  rw [← curry_natural_left]; rfl

lemma transInj {g h : T ⊗ Δ[1] ⟶ X} (e : transpose g = transpose h) : g = h :=
  (cancel_epi (β_ _ _).hom).mp (curry_injective e)

lemma transSurj (a : T ⟶ (ihom Δ[1]).obj X) : ∃ g, transpose g = a :=
  ⟨(β_ _ _).inv ≫ uncurry a,by simp [transpose]⟩

abbrev H (m : ℕ) : (Δ[m+1] : SSet.{u}).Subcomplex := Λ[m+1,Fin.last (m+1)]
abbrev faceH (i : Fin (n+1)) := horn.ι.{u} (Fin.last (n+1)) i.castSucc i.castSucc_lt_last.ne

def prismOf (s : (Apex x y) _⦋n⦌) : Δ[n+1] ⊗ Δ[1] ⟶ X := s.val

lemma faceA (s : (Apex x y) _⦋n+1⦌) (i : Fin (n+2)) :
    prismOf ((Apex x y).δ i s) = stdSimplex.δ i.castSucc ▷ Δ[1] ≫ prismOf s :=
  congrArg (fun f => SSet.stdSimplex.map f ▷ Δ[1] ≫ prismOf s) (EdgeProof.block_eq i)

def side (a : (∂Δ[n+1] : SSet) ⟶ Apex x y) (i : Fin (n+2)) :=
  yonedaEquiv (boundary.ι i ≫ a)

lemma sideCompat (a : (∂Δ[n+1] : SSet) ⟶ Apex x y) (j k : Fin (n+2)) (h : j < k) :
    stdSimplex.δ (k.castSucc.pred (Fin.ne_zero_of_lt (Fin.castSucc_lt_castSucc_iff.mpr h))) ▷ Δ[1] ≫ prismOf (side a j) =
    stdSimplex.δ j ▷ Δ[1] ≫ prismOf (side a k) := by
  cases n with
  | zero =>
    have ej : j = 0 := by fin_cases j <;> fin_cases k <;> first | rfl | contradiction
    have ek : k = 1 := by fin_cases j <;> fin_cases k <;> first | rfl | contradiction
    subst j k
    have e : stdSimplex.δ.{u} (0 : Fin 2) = tip ⦋0⦌ :=
      congrArg SSet.stdSimplex.map EdgeProof.right_zero.symm
    change stdSimplex.δ (0 : Fin 2) ▷ _ ≫ _ = stdSimplex.δ (0 : Fin 2) ▷ _ ≫ _
    rw [e]
    exact (side a 0).property.2.2.trans (side a 1).property.2.2.symm
  | succ n =>
    have e : stdSimplex.δ (k.pred (Fin.ne_zero_of_lt h)) ≫ boundary.ι j ≫ a =
        stdSimplex.δ (j.castPred (Fin.ne_last_of_lt h)) ≫ boundary.ι k ≫ a := by
      rw [← Category.assoc,← Category.assoc]
      congr 1
      obtain ⟨j,rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt h)
      obtain ⟨k,rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
      rw [← cancel_mono (∂Δ[_].ι),Category.assoc,Category.assoc,boundary.ι_ι,
        boundary.ι_ι,Fin.pred_succ,Fin.castPred_castSucc,stdSimplex.δ_comp_δ (by grind)]
    apply_fun yonedaEquiv at e
    rw [stdSimplex.yonedaEquiv_δ_comp,stdSimplex.yonedaEquiv_δ_comp] at e
    have d := congrArg prismOf e
    rw [faceA,faceA] at d
    exact d

lemma buildHorn (a : (∂Δ[n+1] : SSet) ⟶ Apex x y) :
    ∃ g : (H (n+1) : SSet) ⊗ Δ[1] ⟶ X,
      ∀ i : Fin (n+2), faceH i ▷ Δ[1] ≫ g = prismOf (side a i) := by
  let f := fun (j : Fin (n+3)) (h : j ≠ Fin.last _) =>
    transpose (prismOf (side a (j.castPred h)))
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk h
    obtain ⟨j,rfl⟩ := j.eq_castSucc_of_ne_last hj
    obtain ⟨k,rfl⟩ := k.eq_castSucc_of_ne_last hk
    simp only [f,Fin.castPred_castSucc,transPre]
    rw [sideCompat a j k (Fin.castSucc_lt_castSucc_iff.mp h)]
  obtain ⟨w,hw⟩ := hf.exists_desc
  obtain ⟨g,rfl⟩ := transSurj w
  refine ⟨g,fun i => transInj ?_⟩
  rw [← transPre,faceH,hw]
  simp [f]

lemma endConst {i : SimplexCategoryᵒᵖ} (t : (∂Δ[1] : SSet.{u}).obj i) :
    ∀ j, stdSimplex.asOrderHom t.val j = stdSimplex.asOrderHom t.val 0 := by
  obtain ⟨⟨m⟩⟩ := i
  obtain ⟨k,hk⟩ := (mem_boundary_iff_notMem_range t.val).mp t.property
  intro j
  have e : t.val j ≠ k := fun h => hk ⟨_,h⟩
  have d : t.val 0 ≠ k := fun h => hk ⟨_,h⟩
  change t.val j = t.val 0
  omega

def ends (b : T ⟶ X) (y : X _⦋0⦌) : T ⊗ (∂Δ[1] : SSet) ⟶ X where
  app i := TypeCat.ofHom fun z =>
    if stdSimplex.asOrderHom z.2.val 0 = 0 then b.app i z.1 else (SSet.const (X := T) y).app i z.1
  naturality i j f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨s,t⟩
    change (if stdSimplex.asOrderHom t.val (f.unop.toOrderHom 0) = 0 then
      b.app j (T.map f s) else (SSet.const (X := T) y).app j (T.map f s)) =
      X.map f (if stdSimplex.asOrderHom t.val 0 = 0 then _ else _)
    rw [endConst t]
    split <;> exact NatTrans.naturality_apply _ _ _

lemma fillRight [Quasicategory X] (g : (H n : SSet) ⊗ Δ[1] ⟶ X)
    (b : Δ[n+1] ⟶ X) (h₀ : ι₀ ≫ g = (H n).ι ≫ b) (h₁ : ι₁ ≫ g = SSet.const y) :
    ∃ z, (H n).ι ▷ Δ[1] ≫ z = g ∧ ι₀ ≫ z = b ∧ ι₁ ≫ z = SSet.const y := by
  have w : (H n : SSet) ◁ ∂Δ[1].ι ≫ g = (H n).ι ▷ _ ≫ ends b y := by
    ext i p
    rcases p with ⟨s,t⟩
    change g.app i (s,t.val) = if stdSimplex.asOrderHom t.val 0 = 0 then _ else _
    split
    next h =>
      have e : t.val = (ι₀.app i s).2 := by
        apply SSet.stdSimplex.ext
        intro j
        exact (endConst t j).trans h
      rw [e]
      exact congr($(h₀).app i s)
    next h =>
      have e : t.val = (ι₁.app i s).2 := by
        apply SSet.stdSimplex.ext
        intro j
        exact (endConst t j).trans (show stdSimplex.asOrderHom t.val 0 = 1 by revert h; generalize stdSimplex.asOrderHom t.val 0 = v; fin_cases v <;> decide)
      rw [e]
      exact congr($(h₁).app i s)
  obtain ⟨z,hz,he⟩ := fixedTarget n g (ends b y) y w (boundary.ι 0) (boundary.ι_ι _) rfl
  refine ⟨z,hz,?_,?_⟩
  · ext i s
    exact congr($(he).app i (s,(boundary.ι (1 : Fin 2)).app i (stdSimplex.isTerminalObj₀.from Δ[n+1] |>.app i <| s)))
  · ext i s
    exact congr($(he).app i (s,(boundary.ι (0 : Fin 2)).app i (stdSimplex.isTerminalObj₀.from Δ[n+1] |>.app i <| s)))

abbrev lastF (m : ℕ) := stdSimplex.δ.{u} (Fin.last (m+1))
lemma frontEq (m : ℕ) : front.{u} ⦋m⦌ = lastF m :=
  congrArg SSet.stdSimplex.map (EdgeProof.left_eq m)

def piece {m : ℕ} (a : (∂Δ[m] : SSet) ⟶ Apex x y) (i : Fin (m+1)) : Δ[m] ⊗ Δ[1] ⟶ X := by
  cases m with
  | zero => exact SSet.const y
  | succ m => exact prismOf (side a i)

lemma hornData (a : (∂Δ[n] : SSet) ⟶ Apex x y) :
    ∃ g : (H n : SSet) ⊗ Δ[1] ⟶ X, ∀ i : Fin (n+1), faceH i ▷ Δ[1] ≫ g = piece a i := by
  cases n with
  | zero => exact ⟨SSet.const y,fun _ => comp_const _ _⟩
  | succ n => exact buildHorn a

lemma hornExt {a b : (H n : SSet.{u}) ⟶ X}
    (e : ∀ i : Fin (n+1), faceH i ≫ a = faceH i ≫ b) : a = b := by
  apply horn.hom_ext'
  intro i hi
  obtain ⟨i,rfl⟩ := i.eq_castSucc_of_ne_last hi
  exact e i

lemma topData {a : (∂Δ[n] : SSet) ⟶ Apex x y} {g : (H n : SSet) ⊗ Δ[1] ⟶ X}
    (e : ∀ i : Fin (n+1), faceH i ▷ Δ[1] ≫ g = piece a i) : ι₁ ≫ g = SSet.const y := by
  apply hornExt
  intro i
  rw [← ι₁_comp_assoc,e,comp_const]
  cases n with
  | zero => exact comp_const _ _
  | succ n => exact (side a i).property.2.1

lemma tipData {a : (∂Δ[n] : SSet) ⟶ Apex x y} {z : Δ[n+1] ⊗ Δ[1] ⟶ X}
    (e : ∀ i : Fin (n+1), stdSimplex.δ i.castSucc ▷ Δ[1] ≫ z = piece a i) :
    tip ⦋n⦌ ▷ Δ[1] ≫ z = SSet.const y := by
  cases n with
  | zero =>
    rw [show tip.{u} ⦋0⦌ = stdSimplex.δ (0 : Fin 2) from
      congrArg SSet.stdSimplex.map EdgeProof.right_zero]
    exact e 0
  | succ n =>
    let i : Fin (n+2) := 0
    have q : tip.{u} ⦋n⦌ ≫ stdSimplex.δ i.castSucc = tip ⦋n+1⦌ := by
      change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map (SimplexCategory.δ _) = _
      rw [← Functor.map_comp,← EdgeProof.block_eq,Blocks.right_block,Category.id_comp]
    rw [← q,comp_whiskerRight,Category.assoc,e]
    exact (side a i).property.2.2

lemma boundaryData {a : (∂Δ[n] : SSet) ⟶ Apex x y} (z : (Apex x y) _⦋n⦌)
    (e : ∀ i : Fin (n+1), stdSimplex.δ i.castSucc ▷ Δ[1] ≫ prismOf z = piece a i) :
    ∂Δ[n].ι ≫ yonedaEquiv.symm z = a := by
  cases n with
  | zero => exact boundary.hom_ext₀
  | succ n =>
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc,boundary.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact (faceA z i).trans (e i)

lemma rightLift [Quasicategory X] : IsTrivialKanFibration (rightMap x y) := by
  intro n
  constructor
  intro a b sq
  let s := yonedaEquiv b
  obtain ⟨g,hg⟩ := hornData a
  have low : ι₀ ≫ g = (H n).ι ≫ EdgeProof.raw s := by
    apply hornExt
    intro i
    rw [← ι₀_comp_assoc,hg,faceH,horn.ι_ι_assoc]
    cases n with
    | zero =>
      rw [show stdSimplex.δ.{u} (Fin.castSucc i) = tip ⦋0⦌ by
        fin_cases i; exact congrArg SSet.stdSimplex.map EdgeProof.right_zero.symm,
        EdgeProof.tip]
      exact comp_const _ _
    | succ n =>
      have h := congrArg (fun f => yonedaEquiv (boundary.ι i ≫ f)) sq.w
      change yonedaEquiv (boundary.ι i ≫ a ≫ rightMap x y) =
        yonedaEquiv (boundary.ι i ≫ ∂Δ[n+1].ι ≫ b) at h
      rw [← Category.assoc,yonedaEquiv_comp,boundary.ι_ι_assoc,
        stdSimplex.yonedaEquiv_δ_comp] at h
      rw [← EdgeProof.face]
      exact congrArg EdgeProof.raw h
  obtain ⟨z,hz,hb,ht⟩ := fillRight g _ low (topData hg)
  have e (i : Fin (n+1)) : stdSimplex.δ i.castSucc ▷ Δ[1] ≫ z = piece a i := by
    rw [← horn.ι_ι (Fin.last _) _ i.castSucc_lt_last.ne,comp_whiskerRight,Category.assoc,hz]
    exact hg i
  let t : (Apex x y) _⦋n⦌ := ⟨z,by rw [hb]; exact s.property.1,ht,tipData e⟩
  refine CommSq.HasLift.mk' ⟨yonedaEquiv.symm t,boundaryData t e,?_⟩
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp,Equiv.apply_symm_apply]
  exact Subtype.ext hb

lemma hornPre (m : ℕ) : (H.{u} m).preimage (lastF m) = ∂Δ[m] := by
  rw [← frontEq]
  ext ⟨⟨k⟩⟩ s
  change (front ⦋m⦌).app _ s ∈ (H m).obj _ ↔ _
  rw [mem_horn_iff_notMem_range,mem_boundary_iff_notMem_range]
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨j,rfl⟩ := j.eq_castSucc_of_ne_last hj
    exact ⟨j,by rintro ⟨i,rfl⟩; exact h ⟨i,rfl⟩⟩
  · rintro ⟨j,h⟩
    refine ⟨j.castSucc,j.castSucc_lt_last.ne,?_⟩
    rintro ⟨i,hi⟩
    exact h ⟨i,Fin.castSucc_injective _ hi⟩

lemma hornUnion (m : ℕ) : (∂Δ[m+1] : (Δ[m+1] : SSet.{u}).Subcomplex) =
    H m ⊔ Subcomplex.range (lastF m) := by
  rw [lastF,stdSimplex.range_δ,boundary_eq_iSup,H,horn_eq_iSup]
  apply le_antisymm
  · apply iSup_le
    intro i
    by_cases e : i = Fin.last (m+1)
    · subst i; exact le_sup_right
    · exact le_sup_of_le_left (le_iSup (fun j : ({Fin.last (m+1)}ᶜ : Set _) =>
        stdSimplex.face {j.val}ᶜ) ⟨i,e⟩)
  · rw [← boundary_eq_iSup]; exact sup_le (iSup_le fun j => face_singleton_compl_le_boundary j.val) (face_singleton_compl_le_boundary _)

def rim (m : ℕ) : (∂Δ[m] : SSet.{u}) ⟶ H m :=
  Subcomplex.lift (∂Δ[m].ι ≫ lastF m) (by
    rw [Subcomplex.range_comp,Subcomplex.image_le_iff,hornPre]
    simp)

abbrev inclH (m : ℕ) := Subcomplex.homOfLE (show H.{u} m ≤ ∂Δ[m+1] by
  rw [hornUnion]; exact le_sup_left)

lemma assemble (a : (H n : SSet) ⟶ X) (b : Δ[n] ⟶ X)
    (h : rim n ≫ a = ∂Δ[n].ι ≫ b) :
    ∃ w : (∂Δ[n+1] : SSet) ⟶ X, inclH n ≫ w = a ∧ boundary.ι (Fin.last _) ≫ w = b := by
  open Subcomplex in
    have sq : Subcomplex.BicartSq (∂Δ[n].image (lastF n)) (H.{u} n)
        (Subcomplex.range (lastF n)) ∂Δ[n+1] := by
      refine ⟨(hornUnion n).symm,?_⟩
      rw [← hornPre]
      exact le_antisymm (by rintro i _ ⟨ha,s,rfl⟩; exact ⟨s,ha,rfl⟩)
        (le_inf (image_preimage_le _ _) (image_le_range _ _))
    let r := toRange.{u} (lastF n)
    let po := sq.isPushout
    have c : Subcomplex.homOfLE sq.le₁₂ ≫ a = Subcomplex.homOfLE sq.le₁₃ ≫ inv r ≫ b := by
      apply (cancel_epi (∂Δ[n].toImage (lastF n))).mp
      change rim n ≫ a = (∂Δ[n].ι ≫ r) ≫ inv r ≫ b
      simp [h]
    refine ⟨po.desc a (inv r ≫ b) c,po.inl_desc _ _ _,?_⟩
    change (r ≫ Subcomplex.homOfLE sq.le₃₄) ≫ _ = b
    rw [Category.assoc,po.inr_desc,IsIso.hom_inv_id_assoc]

lemma rimFace (i : Fin (n+2)) :
    boundary.ι.{u} i ≫ rim (n+1) = lastF n ≫ faceH i := by
  apply (cancel_mono (H _).ι).mp
  change boundary.ι i ≫ ∂Δ[n+1].ι ≫ lastF (n+1) = _
  rw [boundary.ι_ι_assoc,Category.assoc,faceH,horn.ι_ι]
  have e := SSet.stdSimplex.{u}.δ_comp_δ (Fin.le_last i)
  rw [Fin.succ_last] at e
  exact e

lemma wideBoundary (a : (∂Δ[n] : SSet) ⟶ Apex x y) (b : Δ[n] ⟶ WideMap x y)
    (h : a ≫ wide x y = ∂Δ[n].ι ≫ b) :
    ∃ w : (∂Δ[n+1] : SSet) ⊗ Δ[1] ⟶ X,
      (∀ i : Fin (n+1), boundary.ι i.castSucc ▷ Δ[1] ≫ w = piece a i) ∧
      boundary.ι (Fin.last _) ▷ Δ[1] ≫ w = (yonedaEquiv b).val ∧ ι₁ ≫ w = SSet.const y := by
  obtain ⟨g,hg⟩ := hornData a
  let s := yonedaEquiv b
  have c : rim n ≫ transpose g = ∂Δ[n].ι ≫ transpose s.val := by
    cases n with
    | zero => exact boundary.hom_ext₀
    | succ n =>
      apply boundary.hom_ext
      intro i
      rw [← Category.assoc,rimFace,Category.assoc,transPre,hg,boundary.ι_ι_assoc,
        transPre,transPre,← frontEq]
      have e := congrArg (fun f => yonedaEquiv (boundary.ι i ≫ f)) h
      rw [← Category.assoc,yonedaEquiv_comp,boundary.ι_ι_assoc,
        stdSimplex.yonedaEquiv_δ_comp] at e
      apply congrArg transpose
      exact congrArg (fun z : (WideMap x y) _⦋n⦌ => z.val) e
  obtain ⟨w,hw,hb⟩ := assemble _ _ c
  obtain ⟨z,rfl⟩ := transSurj w
  rw [transPre] at hw hb
  have hz := transInj hw
  have he := transInj hb
  have d (i : Fin (n+1)) : boundary.ι i.castSucc ▷ Δ[1] ≫ z = piece a i := by
    have r : boundary.ι i.castSucc = faceH i ≫ inclH.{u} n := by
      apply (cancel_mono ∂Δ[n+1].ι).mp
      simp [faceH,inclH]
    rw [r,comp_whiskerRight,Category.assoc,hz,hg]
  refine ⟨z,d,he,boundary.hom_ext ?_⟩
  intro i
  rw [← ι₁_comp_assoc,comp_const]
  by_cases hi : i = Fin.last _
  · subst i; rw [he]; exact s.property.2
  obtain ⟨i,rfl⟩ := i.eq_castSucc_of_ne_last hi
  rw [d,← hg,ι₁_comp_assoc,topData hg,comp_const]

open Prism
abbrev Stage (m : ℕ) := stage.{u} m true 0
def sideIn (m : ℕ) : (∂Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ Stage m :=
  Subcomplex.lift (∂Δ[m].ι ▷ Δ[1]) (by rintro i _ ⟨s,rfl⟩; exact Or.inl s.1.property)
def topIn (m : ℕ) : Δ[m] ⟶ (Stage.{u} m : SSet) :=
  Subcomplex.lift ι₁ (by rintro i _ ⟨s,rfl⟩; exact Or.inr (fun j h => (h rfl).elim))

lemma stageMap (w : (∂Δ[n] : SSet) ⊗ Δ[1] ⟶ X) (h : ι₁ ≫ w = SSet.const y) :
    ∃ a : (Stage n : SSet) ⟶ X, sideIn n ≫ a = w ∧ topIn n ≫ a = SSet.const y := by
  classical
  let f (i : SimplexCategoryᵒᵖ) (s : (Stage.{u} n : SSet).obj i) : X.obj i :=
    if e : s.val.1 ∈ (∂Δ[n]).obj i then w.app i (⟨s.val.1,e⟩,s.val.2)
    else (SSet.const (X := Δ[n]) y).app i s.val.1
  have low (i) (s : ((∂Δ[n] : SSet.{u}) ⊗ Δ[1]).obj i) :
      f i ((sideIn n).app i s) = w.app i s := dite_eq_left s.1.property
  have high (i) (s : (Δ[n] : SSet.{u}).obj i) :
      f i ((topIn n).app i s) = (SSet.const (X := Δ[n]) y).app i s := by
    unfold f
    split
    next e => exact congr($(h).app i ⟨s,e⟩)
    rfl
  refine ⟨{ app i := TypeCat.ofHom (f i)
            naturality := ?_ }, ?_, ?_⟩
  · intro i j l
    apply ConcreteCategory.hom_ext
    intro s
    change f j ((Stage n : SSet).map l s) = X.map l (f i s)
    rcases s with ⟨⟨r,t⟩,e|e⟩
    · let z : ((∂Δ[n] : SSet.{u}) ⊗ Δ[1]).obj i := (⟨r,e⟩,t)
      change f j ((sideIn n).app j (((∂Δ[n] : SSet) ⊗ Δ[1]).map l z)) =
        X.map l (f i ((sideIn n).app i z))
      rw [low,low,NatTrans.naturality_apply]
    · have et : t = ((topIn n).app i r).val.2 := by
        apply SSet.stdSimplex.ext
        intro k
        exact Classical.byContradiction fun ne => Nat.not_lt_zero _ (e k ne)
      subst t
      change f j ((topIn n).app j (Δ[n].map l r)) = X.map l (f i ((topIn n).app i r))
      rw [high,high,NatTrans.naturality_apply]
  · ext i s; exact low i s
  · ext i s; exact high i s

abbrev point (m : ℕ) := SSet.stdSimplex.{u}.map (SimplexCategory.Hom.mk (OrderHom.const _ (Fin.last m)) : ⦋0⦌ ⟶ ⦋m⦌)

lemma pointPiece (b : (∂Δ[n] : SSet) ⟶ Apex x y) (i : Fin (n+1)) :
    point n ▷ Δ[1] ≫ piece b i = SSet.const y := by
  cases n with
  | zero => exact comp_const _ _
  | succ n =>
    have h : point.{u} (n+1) = tip ⦋n⦌ := by
      unfold point tip
      congr 1
      ext j : 3
      fin_cases j; rfl
    rw [h]
    exact (side b i).property.2.2

lemma extendBoundary [Quasicategory X] (b : (∂Δ[n] : SSet) ⟶ Apex x y) (w : (∂Δ[n+1] : SSet) ⊗ Δ[1] ⟶ X)
    (h : ι₁ ≫ w = SSet.const y)
    (e : ∀ i : Fin (n+1), boundary.ι i.castSucc ▷ Δ[1] ≫ w = piece (x := x)
      (y := y) b i) :
    ∃ z, ∂Δ[n+1].ι ▷ Δ[1] ≫ z = w ∧ ι₁ ≫ z = SSet.const y := by
  obtain ⟨a,ha,ht⟩ := stageMap w h
  have := Outer.qcPoint (terminalIsTerminal (C := SSet.{u}))
  obtain ⟨z,hz,_⟩ := prismExtensions.1 (terminal.from X) inferInstance (n+1)
    (Nat.succ_pos _) true a (terminal.from _) (Subsingleton.elim _ _) (by
      let d := lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 Δ[1])
      let f := d ≫ point n ▷ Δ[1] ≫ boundary.ι (Fin.castSucc (0 : Fin (n+1))) ▷ Δ[1] ≫ sideIn (n+1)
      refine ⟨f,?_,?_⟩
      · have q : point.{u} n ≫ stdSimplex.δ (Fin.castSucc (0 : Fin (n+1))) = point (n+1) := by
          unfold point
          rw [show stdSimplex.δ.{u} (Fin.castSucc (0 : Fin (n+1))) = SSet.stdSimplex.map (SimplexCategory.δ _) from rfl,← Functor.map_comp]
          congr 1
        change d ≫ point n ▷ _ ≫ boundary.ι _ ▷ _ ≫ ∂Δ[n+1].ι ▷ _ = _
        rw [← comp_whiskerRight,boundary.ι_ι,← comp_whiskerRight,q]
        rfl
      · unfold f
        rw [Category.assoc,Category.assoc,Category.assoc,ha,e,pointPiece,comp_const]
        exact Fixed.invConst y)
  exact ⟨z,by rw [← ha,← hz]; rfl,by rw [← ht,← hz]; rfl⟩

lemma wideLift [Quasicategory X] : IsTrivialKanFibration (wide x y) := by
  intro n
  constructor
  intro a b sq
  obtain ⟨w,d,f,h⟩ := wideBoundary a b sq.w
  obtain ⟨z,hz,ht⟩ := extendBoundary a w h d
  have e (i : Fin (n+1)) : stdSimplex.δ i.castSucc ▷ Δ[1] ≫ z = piece a i := by
    rw [← boundary.ι_ι,comp_whiskerRight,Category.assoc,hz,d]
  have l : front ⦋n⦌ ▷ Δ[1] ≫ z = (yonedaEquiv b).val := by
    rw [frontEq,lastF,← boundary.ι_ι,comp_whiskerRight,Category.assoc,hz,f]
  let t : (Apex x y) _⦋n⦌ := ⟨z,by rw [← ι₀_comp_assoc,l]; exact (yonedaEquiv b).property.1,
    ht,tipData e⟩
  refine CommSq.HasLift.mk' ⟨yonedaEquiv.symm t,boundaryData t e,?_⟩
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp,Equiv.apply_symm_apply]
  exact Subtype.ext l

theorem total : Specs.JointFoundations.FND08.MappingSpan.total.{u} := by
  constructor
  · intro X _ x y
    exact ⟨goodOfLift _ wideLift,goodOfLift _ rightLift⟩
  · intro X Y x y p
    constructor <;> ext i s <;> rfl

lemma restrictGood (f : X ⟶ Y) (hf : IsTrivialKanFibration f)
    (A : X.Subcomplex) (B : Y.Subcomplex) (e : A = B.preimage f) :
    ∃ l : (A : SSet) ⟶ B, l ≫ B.ι = A.ι ≫ f ∧ Good l := by
  subst A
  refine ⟨B.fromPreimage f,rfl,goodOfLift _ ?_⟩
  intro m
  constructor
  intro a b sq
  have := hf m
  let q : CommSq (a ≫ (B.preimage f).ι) ∂Δ[m].ι f (b ≫ B.ι) :=
    ⟨by rw [Category.assoc,← Subcomplex.fromPreimage_ι,← Category.assoc,sq.w];rfl⟩
  let z := Subcomplex.lift q.lift (show Subcomplex.range q.lift ≤ B.preimage f by
    rw [← Subcomplex.image_le_iff,← Subcomplex.range_comp,q.fac_right]
    rintro i _ ⟨s,rfl⟩; exact (b.app i s).property)
  refine CommSq.HasLift.mk' ⟨z,?_,?_⟩
  · apply (cancel_mono (B.preimage f).ι).mp
    exact q.fac_left
  · apply (cancel_mono B.ι).mp
    exact q.fac_right

lemma triangleExt [X.IsStrictSegal] {a b : Δ[2] ⟶ X}
    (e : stdSimplex.δ 2 ≫ a = stdSimplex.δ 2 ≫ b)
    (d : stdSimplex.δ 0 ≫ a = stdSimplex.δ 0 ≫ b) : a = b := by
  apply yonedaEquiv.injective
  apply (SSet.IsStrictSegal.segal 2).injective
  ext i
  fin_cases i
  · rw [SSet.spine_arrow,SSet.spine_arrow]
    have h : SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ 2 := by
      ext j : 3; fin_cases j <;> rfl
    apply_fun SSet.yonedaEquiv at e
    rw [stdSimplex.yonedaEquiv_δ_comp,stdSimplex.yonedaEquiv_δ_comp] at e
    rw [show ((fun i => i) (⟨0,by decide⟩ : Fin 2)) = 0 by rfl,h]
    exact e
  · rw [SSet.spine_arrow,SSet.spine_arrow]
    have h : SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ 0 := by
      ext j : 3; fin_cases j <;> rfl
    apply_fun SSet.yonedaEquiv at d
    rw [stdSimplex.yonedaEquiv_δ_comp,stdSimplex.yonedaEquiv_δ_comp] at d
    rw [show ((fun i => i) (⟨1,by decide⟩ : Fin 2)) = 1 by rfl,h]
    exact d

abbrev edgeAt (j : Fin 2) := vertical.{u} (m := 1) j

set_option maxHeartbeats 900000 in
lemma square [X.IsStrictSegal] (z : Δ[1] ⊗ Δ[1] ⟶ X)
    (t : ι₁ ≫ z = SSet.const y) (r : edgeAt 1 ≫ z = SSet.const y) :
    edgeAt 0 ≫ z = ι₀ ≫ z := by
  let corner := (SSet.const (X := Δ[1]) (stdSimplex.obj₀Equiv.{u} (n := 1) |>.symm 1))
  have diag (f : Δ[2] ⟶ Δ[1] ⊗ (Δ[1] : SSet.{u})) (a : Δ[1] ⟶ X)
      (h₀ : stdSimplex.δ 0 ≫ f ≫ z = SSet.const y)
      (h₁ : stdSimplex.δ 1 ≫ f = lift (𝟙 _) (𝟙 _))
      (ha : corner ≫ a = SSet.const y) (he : stdSimplex.δ 2 ≫ f ≫ z = a) :
      lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ z = a := by
    have eq : f ≫ z = stdSimplex.σ 1 ≫ a := by
      apply triangleExt
      · rw [he,← Category.assoc,show stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ 1 = 𝟙 _ by
          apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl,
          Category.id_comp]
      · rw [h₀,← Category.assoc,show stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ 1 = corner by
          apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl,ha]
    rw [← h₁,Category.assoc,eq,← Category.assoc,show stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ 1 = 𝟙 _ by
      apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl,Category.id_comp]
  have v : lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ z = edgeAt 0 ≫ z := by
    apply diag (lift (stdSimplex.σ 0) (stdSimplex.σ 1))
    · rw [← Category.assoc, show stdSimplex.δ.{u} (0 : Fin 3) ≫
        lift (stdSimplex.σ 0) (stdSimplex.σ 1) = ι₁ by
          apply SSet.yonedaEquiv.injective; apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl,t]
    · apply SSet.yonedaEquiv.injective; apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
    · rw [← Category.assoc,show corner ≫ edgeAt 0 = (edgeAt 0 ≫ fst _ _) ≫ ι₁ by
        apply SSet.yonedaEquiv.injective; apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl,
        Category.assoc,t,comp_const]
    · rw [← Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective; apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  rw [← v]
  apply diag (lift (stdSimplex.σ 1) (stdSimplex.σ 0))
  · rw [← Category.assoc, show stdSimplex.δ.{u} (0 : Fin 3) ≫
      lift (stdSimplex.σ 1) (stdSimplex.σ 0) = edgeAt 1 by
        apply SSet.yonedaEquiv.injective; apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl,r]
  · apply SSet.yonedaEquiv.injective; apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  · rw [← Category.assoc,show corner ≫ ι₀ = (ι₀ ≫ snd Δ[1] _) ≫ edgeAt 1 by
      apply SSet.yonedaEquiv.injective; apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl,
      Category.assoc,r,comp_const]
  · rw [← Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective; apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl

lemma label {C : Type u} [Category.{v} C] {E : SSet.{max u v}}
    {a b : E _⦋0⦌} (p : E ⟶ nerve C) (s : (Apex a b) _⦋0⦌) :
    wideEdge a b ((wide a b).app _ s) ≫ p =
      rightEdge a b ((rightMap a b).app _ s) ≫ p := by
  have t : ι₁ ≫ prismOf s ≫ p = SSet.const (p.app _ b) := by
    rw [← Category.assoc,show ι₁ ≫ prismOf s = SSet.const b from s.property.2.1,const_comp]
  have r : edgeAt 1 ≫ prismOf s ≫ p = SSet.const (p.app _ b) := by
    have e : edgeAt.{max u v} 1 = lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _) ≫
        tip ⦋0⦌ ▷ Δ[1] := by
      apply SSet.yonedaEquiv.injective
      apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
    rw [e,Category.assoc,← Category.assoc (tip _ ▷ _),
      show tip _ ▷ _ ≫ prismOf s = SSet.const b from s.property.2.2,const_comp,comp_const]
  exact square (prismOf s ≫ p) t r

theorem restricted : Specs.JointFoundations.FND08.MappingSpan.restricted.{u,v} := by
  intro C _ E _ x y p a W R D
  have e : D = R.preimage (rightMap x y) := by
    ext i s
    change (∀ f : ⦋0⦌ ⟶ i.unop, wideEdge x y ((WideMap x y).map f.op ((wide x y).app i s)) ≫ p = a) ↔
      (∀ f : ⦋0⦌ ⟶ i.unop, rightEdge x y ((MapR x y).map f.op ((rightMap x y).app i s)) ≫ p = a)
    apply forall_congr'
    intro f
    rw [← NatTrans.naturality_apply,← NatTrans.naturality_apply,label]
  obtain ⟨l,hl,gl⟩ := restrictGood (wide x y) wideLift D W rfl
  obtain ⟨r,hr,gr⟩ := restrictGood (rightMap x y) rightLift D R e
  exact ⟨e,l,r,hl,hr,gl,gr⟩


lemma postId (a b : X _⦋0⦌) : post a b (𝟙 X) = 𝟙 _ := by
  ext i s; rfl

lemma postComp {Z : SSet.{u}} (a b : X _⦋0⦌) (f : X ⟶ Y) (g : Y ⟶ Z) :
    post a b (f ≫ g) = post a b f ≫ post _ _ g := by
  ext i s; rfl

section
variable {C : Type u} [Category.{v} C] {E : SSet.{max u v}}
  {a b : E _⦋0⦌} (p : E ⟶ nerve C)

/-- The vertex test in the restricted right mapping space is constant on components. -/
lemma rightComponent {s t : (MapR a b) _⦋0⦌} (h : π₀.mk s = π₀.mk t) :
    rightEdge a b s ≫ p = rightEdge a b t ≫ p := by
  let M := MapR (p.app _ a) (p.app _ b)
  have k : ∀ ⦃x y : M _⦋0⦌⦄ (_ : M.Edge x y), id x = id y := by
    intro x y e
    obtain ⟨v,hv⟩ := (NerveRight.discrete (p.app _ a) (p.app _ b) 1).surjective e.edge
    rw [show toPoint ⦋1⦌ = SimplexCategory.σ (0 : Fin 1) by ext j : 3; fin_cases j <;> rfl] at hv
    change M.σ 0 v = e.edge at hv
    change x = y
    calc
      x = M.δ 1 e.edge := by simp
      _ = M.δ 0 e.edge := by rw [← hv]; exact (δ_comp_σ_succ_apply (S := M) 0 v).trans (δ_comp_σ_self_apply 0 v).symm
      _ = y := by simp
  have d := congrArg (π₀.lift id k) (congrArg (mapπ₀ (MapRPost a b p)) h)
  simp only [mapπ₀_mk,π₀.lift_mk,_root_.id_eq] at d
  exact congrArg (rightEdge _ _) d

/-- A section transports the same component test to wide mapping spaces. -/
lemma wideComponent [Quasicategory E] {s t : (WideMap a b) _⦋0⦌} (h : π₀.mk s = π₀.mk t) :
    wideEdge a b s ≫ p = wideEdge a b t ≫ p := by
  obtain ⟨j,hj,_⟩ := sectionHomotopy (wide a b) wideLift
  have eq (v : (WideMap a b) _⦋0⦌) := label p (j.app _ v)
  have ev (v : (WideMap a b) _⦋0⦌) : (wide a b).app _ (j.app _ v) = v :=
    congr($(hj).app _ v)
  simp only [ev] at eq
  rw [eq,eq]
  exact rightComponent p (congrArg (mapπ₀ (j ≫ rightMap a b)) h)
end

end
end JointFoundations.FND08.MappingSpan
