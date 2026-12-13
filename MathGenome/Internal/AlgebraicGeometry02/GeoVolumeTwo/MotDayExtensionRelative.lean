import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayExtensionRelative
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayRelativeMotion
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayExtensionModels
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayStrongTransitions
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalDiagrams

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayRelativeMotion
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction.Relative
open Mot Mot.Day MotYonedaFree.Transport SSet Transitions
variable {F G E : SymmetricMonoidal.{v}} {T : SSet.{v+1}}
  {j : Vertex (strong F G)} {b : T ⟶ strong F E}
  {h a : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}

lemma pull {U : SSet.{v+1}} (H : Family.{u,v} j b h) (i : U ⟶ T) :
    Family.{u,v} j (i ≫ b) (i ≫ h) := by
  refine ⟨by rw [Category.assoc,H.1,comp_const],by rw [Category.assoc,H.2.1,Category.assoc],?_⟩
  intro x
  rw [Category.assoc]
  exact H.2.2 (i.app _ x)

lemma onBoundary {n : ℕ} (hn : 0 < n) (x : Vertex (Δ[n] : SSet.{v})) :
    x ∈ (boundary n).obj _ := by
  rw [mem_boundary_iff_notMem_range]
  have : Nontrivial (Fin (n+1)) := ⟨0,Fin.last _,by intro e; have := congrArg Fin.val e; simp at this; omega⟩
  obtain ⟨i,hi⟩ := exists_ne (x 0)
  refine ⟨i,?_⟩
  rintro ⟨k,rfl⟩
  exact hi (congrArg x (show k = 0 by omega))

open MotMappingCore.Pointwise MotCategoriesComparison.Weighted MotCategoriesQuasi

section Triangles
variable {C U : SSet.{v}}

abbrev hornMap (C : SSet.{v}) := (pre Λ[2,0].ι).app C

lemma fixedFace {s t : U ⟶ Mapping Δ[2] C}
    (e : s ≫ hornMap C = t ≫ hornMap C) (i : Fin 3) (hi : i ≠ 0) :
    s ≫ edgeRestriction C i = t ≫ edgeRestriction C i := by
  have w := congrArg (fun q => q ≫ (pre (horn.ι 0 i hi)).app C) e
  dsimp only [hornMap] at w
  rw [Category.assoc,Category.assoc,← NatTrans.comp_app,← pre_map,horn.ι_ι] at w
  exact w

lemma goodTriangle [C.Quasicategory] (s : U ⟶ Mapping Δ[2] C)
    (l : ∀ x : U _⦋1⦌, Good ((s ≫ edgeRestriction C 2).app _ x))
    (r : ∀ x : U _⦋1⦌, Good ((s ≫ edgeRestriction C 1).app _ x)) :
    ∀ x : U _⦋1⦌, Good (s.app _ x) := by
  intro x
  apply detect
  intro j
  have aux (i : Fin 3) (y : Vertex (Δ[1] : SSet.{v})) (e : (stdSimplex.δ i).app _ y = j)
      (g : Good ((s ≫ edgeRestriction C i).app _ x)) :
      Good ((MappingCore.evaluate C j).app _ (s.app _ x)) := by
    rw [← e,← MotMappingCore.Pointwise.eval_pre]
    exact good_map (MappingCore.evaluate C y) g
  obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
  fin_cases i
  · exact aux 2 (stdSimplex.obj₀Equiv.symm 0) (by apply stdSimplex.obj₀Equiv.injective; rfl) (l x)
  · exact aux 2 (stdSimplex.obj₀Equiv.symm 1) (by apply stdSimplex.obj₀Equiv.injective; rfl) (l x)
  · exact aux 1 (stdSimplex.obj₀Equiv.symm 1) (by apply stdSimplex.obj₀Equiv.injective; rfl) (r x)

/-- A deformation on the boundary over the horn can be imposed strictly
by lifting a prism in the core of the functor category. -/
lemma glue [C.Quasicategory] (D : U.Subcomplex) (s : U ⟶ Mapping Δ[2] C)
    (hs : ∀ x : U _⦋1⦌, Good (s.app _ x))
    (K : D.toSSet ⊗ Δ[1] ⟶ Mapping Δ[2] C)
    (hK : ∀ x : (D.toSSet ⊗ Δ[1]) _⦋1⦌, Good (K.app _ x))
    (start : MotKan.endpoint _ 0 ≫ K = D.ι ≫ s)
    (fixed : K ≫ hornMap C = fst _ _ ≫ D.ι ≫ s ≫ hornMap C) :
    ∃ z : U ⟶ Mapping Δ[2] C, D.ι ≫ z = MotKan.endpoint _ 1 ≫ K ∧
      z ≫ hornMap C = s ≫ hornMap C := by
  let p := restrictAlong C Λ[2,0].ι
  have : HomotopicalAlgebra.Fibration p := MotCategoriesComparison.Reedy.subcomplex _
  let d := toCore s hs
  let k := toCore K hK
  have w : k ≫ p = (D.ι ▷ (Δ[1] : SSet)) ≫ fst _ _ ≫ d ≫ p := by
    rw [← cancel_mono (core (Mapping (Λ[2,0] : SSet) C)).ι]
    exact fixed
  have e : MotKan.endpoint _ 0 ≫ k = D.ι ≫ d := by
    rw [← cancel_mono (core (Mapping Δ[2] C)).ι]
    exact start
  obtain ⟨L,_,wall,base⟩ := MotKan.prism D p 0 d k (fst _ _ ≫ d ≫ p) rfl w e
  refine ⟨MotKan.endpoint _ 1 ≫ L ≫ (core _).ι,?_,?_⟩
  · exact congrArg (fun q => MotKan.endpoint _ 1 ≫ q ≫ (core _).ι) wall
  · exact congrArg (fun q => MotKan.endpoint _ 1 ≫ q ≫ (core _).ι) base

end Triangles

lemma hornEq {C U : SSet.{v}} {s t : U ⟶ Mapping Δ[2] C}
    (l : s ≫ edgeRestriction C 2 = t ≫ edgeRestriction C 2)
    (r : s ≫ edgeRestriction C 1 = t ≫ edgeRestriction C 1) :
    s ≫ hornMap C = t ≫ hornMap C := by
  suffices e : transpose (s ≫ hornMap C) = transpose (t ≫ hornMap C) by
    rw [← involution (s ≫ _),e,involution]
  rw [hornMap,transpose_pre,transpose_pre]
  apply horn.hom_ext
  intro i hi
  have e : s ≫ edgeRestriction C i = t ≫ edgeRestriction C i := by
    rcases ((show ∀ i : Fin 3, i ≠ 0 → i = 1 ∨ i = 2 by decide) i hi) with rfl|rfl
    · exact r
    · exact l
  have w := congrArg transpose e
  rw [edgeRestriction,transpose_pre,transpose_pre] at w
  rw [← horn.yonedaEquiv_ι,← SSet.yonedaEquiv_comp,← SSet.yonedaEquiv_comp,
    ← Category.assoc,← Category.assoc,horn.ι_ι]
  exact congrArg SSet.yonedaEquiv w

lemma goodFamily [Monoidal.Ambient.{v}.Quasicategory] (H : Family.{u,v} j b h) :
    ∀ x : T _⦋1⦌, Good (h.app _ x) := by
  apply goodTriangle
  · intro x
    rw [H.1]
    change Good (((Mapping Δ[1] Monoidal.Ambient).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) ((forgetEndpoints _ _).app _ j))
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
    exact goodConstant (Mapping Δ[1] Monoidal.Ambient) ((forgetEndpoints _ _).app _ j)
  · intro x
    rw [H.2.1]
    exact good_map (forgetEndpoints _ _) (map_good _ _ (b.app _ x))

/-- It is enough to deform the reference on the boundary, keeping only
the two specified faces fixed throughout the deformation. -/
lemma ofDeformation {n : ℕ} (hn : 0 < n) {b : Δ[n] ⟶ strong F E}
    {s : Δ[n] ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}
    {t : (∂Δ[n] : SSet) ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}
    (H : Family.{u,v} j b s) (A : Family.{u,v} j (∂Δ[n].ι ≫ b) t)
    (K : (∂Δ[n] : SSet) ⊗ Δ[1] ⟶ Mapping Δ[2] Monoidal.Ambient.{v})
    (start : MotKan.endpoint _ 0 ≫ K = ∂Δ[n].ι ≫ s)
    (stop : MotKan.endpoint _ 1 ≫ K = t)
    (l : K ≫ edgeRestriction _ 2 = SSet.const ((forgetEndpoints _ _).app _ j))
    (r : K ≫ edgeRestriction _ 1 = fst _ _ ≫ ∂Δ[n].ι ≫ b ≫ forgetEndpoints _ _) :
    ∃ z, Family.{u,v} j b z ∧ ∂Δ[n].ι ≫ z = t := by
  have : Categories.{v}.Quasicategory := MotCategoriesQuasi.quasi
  have : Monoidal.Ambient.{v}.Quasicategory := MotMappingCore.exponentials.2 _ _
  have fixed : K ≫ hornMap _ = (fst _ _ ≫ ∂Δ[n].ι ≫ s) ≫ hornMap _ := by
    apply hornEq
    · rw [l,Category.assoc,Category.assoc,H.1,comp_const,comp_const]
    · rw [r,Category.assoc,Category.assoc,H.2.1]
  have good : ∀ x : ((∂Δ[n] : SSet) ⊗ Δ[1]) _⦋1⦌, Good (K.app _ x) := by
    apply goodTriangle
    · rw [fixedFace fixed 2 (by decide)]
      exact fun x => good_map (edgeRestriction _ 2) (goodFamily H ((fst _ _ ≫ ∂Δ[n].ι).app _ x))
    · rw [fixedFace fixed 1 (by decide)]
      exact fun x => good_map (edgeRestriction _ 1) (goodFamily H ((fst _ _ ≫ ∂Δ[n].ι).app _ x))
  obtain ⟨z,w,p⟩ := glue ∂Δ[n] s (goodFamily H) K good start fixed
  rw [stop] at w
  refine ⟨z,⟨(fixedFace p 2 (by decide)).trans H.1,
    (fixedFace p 1 (by decide)).trans H.2.1,?_⟩,w⟩
  intro x
  have hx := A.2.2 ⟨x,onBoundary hn x⟩
  rw [← w,Category.assoc] at hx
  exact hx


open Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise.Comparison
open private preservesNatural from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayStrongTransitions

def square (a : T ⟶ strong G E) :=
  uncurry (a ≫ forgetEndpoints _ _) ≫ Monoidal.ev

lemma sqEnd (a : T ⟶ strong G E) (i : Fin 2) :
    MappingCore.atEnd i T ≫ square a =
      SSet.const (Monoidal.ev.app _ (if i = 0 then Named G.val else Named E.val)) := by
  rw [square,← Category.assoc,end_uncurry]
  fin_cases i
  · erw [(MappingUniversal.mem a).1,const_comp]; rfl
  · erw [(MappingUniversal.mem a).2,const_comp]; rfl

lemma sqAt (a : T ⟶ strong G E) (x : Vertex T) :
    (square a).app _ (intervalEdge,T.σ 0 x) =
      SSet.yonedaEquiv (unname ((forgetEndpoints _ _).app _ (a.app _ x)) ≫ Monoidal.ev) := by
  change _ = SSet.yonedaEquiv (unname ((a ≫ forgetEndpoints _ _).app _ x) ≫ _)
  rw [unname,← const_comp x,uncurry_natural_left]
  change (square a).app _ (intervalEdge,T.σ 0 x) =
    (square a).app _ (intervalEdge,T.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x)
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
  rfl

lemma across (a : T ⟶ strong G E) (t : T _⦋1⦌)
    {p q : value G.val 1 ⟶ value E.val 1}
    (hp : component (F := G) (G := E) (a.app _ (T.δ 1 t)) p)
    (hq : component (F := G) (G := E) (a.app _ (T.δ 0 t)) q) :
    NaturallyEquivalent p q := by
  let I : SSet.{v+1} := Δ[1]
  let X := I ⊗ T
  let w := intervalEdge.{v+1}
  let d : X _⦋1⦌ := (w,t)
  let D := (square a).app _ d
  have s (i : Fin 2) : Categories.δ i D =
      Monoidal.ev.app _ (if i.rev = 0 then Named G.val else Named E.val) := by
    unfold D
    rw [← δ_naturality_apply]
    have e : X.δ i d = (MappingCore.atEnd i.rev T).app _ (T.δ i t) :=
      Prod.ext (by ext k; fin_cases k; fin_cases i <;> rfl) rfl
    rw [e]
    change (MappingCore.atEnd i.rev T ≫ square a).app _ (T.δ i t) = _
    rw [sqEnd]
    change Categories.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (Monoidal.ev.app _ (if i.rev = 0 then Named G.val else Named E.val)) = _
    rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ from Subsingleton.elim _ _,CategoryTheory.Functor.map_id]
    rfl
  have l : (D.ob 0).val = value G.val 1 :=
    (congrArg underlying (s 1)).trans (congrArg underlying
      (MotYonedaFree.Contraction.evalNamed (Transitions.pt 1) G.val))
  have r : (D.ob 1).val = value E.val 1 :=
    (congrArg underlying (s 0)).trans (congrArg underlying
      (MotYonedaFree.Contraction.evalNamed (Transitions.pt 1) E.val))
  let g := eqToHom l.symm ≫ edgeFunctor D ≫ eqToHom r
  have hd : Monoidal.Realizes D g := ⟨l,r,rfl⟩
  have idSide (i : Fin 2) (P : SymmetricMonoidal.{v})
      (hi : (if i = 0 then Named G.val else Named E.val) = Named P.val) :
      Monoidal.Realizes ((square a).app _ ((MappingCore.atEnd i T).app _ t))
        (𝟙 (value P.val 1)) := by
    change Monoidal.Realizes ((MappingCore.atEnd i T ≫ square a).app _ t) _
    have ev : Monoidal.ev.app _ (Named P.val) = P.val.app _ (Transitions.pt 1) :=
      MotYonedaFree.Contraction.evalNamed (Transitions.pt 1) P.val
    rw [sqEnd,hi,ev]
    change Monoidal.Realizes
      (Categories.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (P.val.app _ (Transitions.pt 1))) _
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
    exact ⟨rfl,rfl, by erw [Transitions.degenerate,eqToHom_refl,Category.id_comp,Category.id_comp]⟩
  have left : NaturallyEquivalent g (p ≫ 𝟙 _) := by
    let z : X _⦋2⦌ := (I.σ 1 w,T.σ 0 t)
    apply triangleRealizes ((square a).app _ z)
    · have e : X.δ 2 z = (w,T.σ 0 (T.δ 1 t)) :=
        Prod.ext (δ_comp_σ_succ_apply 1 w)
          (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) t)
      rw [← δ_naturality_apply,e,sqAt]
      exact hp
    · have e : X.δ 0 z = (MappingCore.atEnd 1 T).app _ t :=
        Prod.ext (by ext k; fin_cases k <;> rfl) (δ_comp_σ_self_apply 0 t)
      rw [← δ_naturality_apply,e]
      exact idSide 1 E rfl
    · have e : X.δ 1 z = d :=
        Prod.ext (δ_comp_σ_self_apply 1 w) (δ_comp_σ_succ_apply 0 t)
      rw [← δ_naturality_apply,e]; exact hd
  have right : NaturallyEquivalent g (𝟙 _ ≫ q) := by
    let z : X _⦋2⦌ := (I.σ 0 w,T.σ 1 t)
    apply triangleRealizes ((square a).app _ z)
    · have e : X.δ 2 z = (MappingCore.atEnd 0 T).app _ t :=
        Prod.ext (by ext k; fin_cases k <;> rfl) (δ_comp_σ_succ_apply 1 t)
      rw [← δ_naturality_apply,e]
      exact idSide 0 G rfl
    · have e : X.δ 0 z = (w,T.σ 0 (T.δ 0 t)) :=
        Prod.ext (δ_comp_σ_self_apply 0 w)
          (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) t)
      rw [← δ_naturality_apply,e,sqAt]
      exact hq
    · have e : X.δ 1 z = d :=
        Prod.ext (δ_comp_σ_succ_apply 0 w) (δ_comp_σ_self_apply 1 t)
      rw [← δ_naturality_apply,e]; exact hd
  rw [Category.comp_id] at left
  rw [Category.id_comp] at right
  exact chain (rev left) right

lemma backwards (B : T ⊗ Δ[1] ⟶ strong F E)
    (K : T ⊗ Δ[1] ⟶ Mapping Δ[2] Monoidal.Ambient.{v})
    (l : K ≫ edgeRestriction _ 2 = SSet.const ((forgetEndpoints _ _).app _ j))
    (r : K ≫ edgeRestriction _ 1 = B ≫ forgetEndpoints _ _)
    (H : Family.{u,v} j (MotKan.endpoint _ 1 ≫ B) (MotKan.endpoint _ 1 ≫ K)) :
    Family.{u,v} j (MotKan.endpoint _ 0 ≫ B) (MotKan.endpoint _ 0 ≫ K) := by
  have sj : (K ≫ edgeRestriction _ 0) ≫ src _ = SSet.const (Named G.val) := by
    rw [← (faceEnds K).2.2,l,← const_comp j]
    exact (MappingUniversal.mem (SSet.const j)).2
  have tj : (K ≫ edgeRestriction _ 0) ≫ tgt _ = SSet.const (Named E.val) := by
    rw [← (faceEnds K).2.1,r]
    exact (MappingUniversal.mem B).2
  let a := restrictTo _ sj tj
  refine ⟨by rw [Category.assoc,l,comp_const],by rw [Category.assoc,r,Category.assoc],?_⟩
  intro x
  let W := T ⊗ (Δ[1] : SSet.{v+1})
  let z : W _⦋1⦌ := (T.σ 0 x,intervalEdge)
  have e₀ : W.δ 1 z = (MotKan.endpoint T 0).app _ x :=
    Prod.ext (δ_comp_σ_succ_apply 0 x) (by ext k; fin_cases k; rfl)
  have e₁ : W.δ 0 z = (MotKan.endpoint T 1).app _ x :=
    Prod.ext (δ_comp_σ_self_apply 0 x) (by ext k; fin_cases k; rfl)
  obtain ⟨c,q,e,hc,hq⟩ := H.2.2 x
  obtain ⟨p,hp⟩ := Unary.component_exists (F := G) (E := E) (a.app _ (W.δ 1 z))
  refine ⟨_,p,by rw [e₀]; rfl,hp,?_⟩
  have hq' : component (F := G) (G := E) (a.app _ (W.δ 0 z)) q := by
    rw [e₁]
    unfold component at hc
    rw [e] at hc
    exact hc
  have : (value E.val 1).Quasicategory := valueQuasi E 1
  exact preservesNatural (rev (across a z hp hq')) hq

lemma moveWall {C : SSet.{v}} [C.Quasicategory] {n : ℕ}
    (s : Δ[n] ⟶ Mapping Δ[2] C) (a : (∂Δ[n] : SSet) ⟶ Mapping Δ[2] C)
    (hs : ∀ x : (Δ[n] : SSet.{v}) _⦋1⦌, Good (s.app _ x))
    (ha : ∀ x : (∂Δ[n] : SSet.{v}) _⦋1⦌, Good (a.app _ x))
    (w : a ≫ hornMap C = ∂Δ[n].ι ≫ s ≫ hornMap C) :
    ∃ K : (∂Δ[n] : SSet) ⊗ Δ[1] ⟶ Mapping Δ[2] C,
      MotKan.endpoint _ 1 ≫ K = a ∧
      K ≫ hornMap C = (∂Δ[n].ι ▷ _) ≫ MotKan.shrink n ≫ s ≫ hornMap C ∧
      (∀ z : Δ[n] ⟶ Mapping Δ[2] C,
        (∀ x : (Δ[n] : SSet.{v}) _⦋1⦌, Good (z.app _ x)) →
        ∂Δ[n].ι ≫ z = MotKan.endpoint _ 0 ≫ K →
        z ≫ hornMap C = ι₀ ≫ MotKan.shrink n ≫ s ≫ hornMap C →
        ∃ y : Δ[n] ⟶ Mapping Δ[2] C, ∂Δ[n].ι ≫ y = a ∧ y ≫ hornMap C = s ≫ hornMap C) := by
  let p := restrictAlong C Λ[2,0].ι
  have : HomotopicalAlgebra.Fibration p := MotCategoriesComparison.Reedy.subcomplex _
  let d := toCore s hs
  let t := toCore a ha
  let B := MotKan.shrink n ≫ d ≫ p
  have e : MotKan.endpoint _ 1 ≫ B = d ≫ p := by
    change ι₁ ≫ MotKan.shrink n ≫ d ≫ p = _
    rw [← Category.assoc,MotKan.shrink_one,Category.id_comp]
  have h : t ≫ p = MotKan.endpoint _ 1 ≫ (∂Δ[n].ι ▷ _) ≫ B := by
    change _ = ι₁ ≫ (∂Δ[n].ι ▷ _) ≫ B
    rw [ι₁_comp_assoc]
    change _ = ∂Δ[n].ι ≫ MotKan.endpoint _ 1 ≫ B
    rw [e,← cancel_mono (core (Mapping (Λ[2,0] : SSet) C)).ι]
    exact w
  obtain ⟨L,l,r⟩ := MotKan.transport p _ 1 t _ h
  refine ⟨L ≫ (core _).ι,congrArg (· ≫ (core _).ι) l,
    congrArg (· ≫ (core (Mapping (Λ[2,0] : SSet) C)).ι) r,?_⟩
  intro z hz wall base
  let Z := toCore z hz
  have wZ : MotKan.endpoint _ 0 ≫ L = ∂Δ[n].ι ≫ Z := by
    rw [← cancel_mono (core (Mapping Δ[2] C)).ι]
    exact wall.symm
  have bZ : Z ≫ p = MotKan.endpoint _ 0 ≫ B := by
    rw [← cancel_mono (core (Mapping (Λ[2,0] : SSet) C)).ι]
    exact base
  obtain ⟨M,_,m,f⟩ := MotKan.prism ∂Δ[n] p 0 Z L B bZ r wZ
  let Y := MotKan.endpoint _ 1 ≫ M
  have ym : ∂Δ[n].ι ≫ Y = t := by
    change ∂Δ[n].ι ≫ ι₁ ≫ M = _
    rw [← ι₁_comp_assoc,m]
    exact l
  have yf : Y ≫ p = d ≫ p := by unfold Y; rw [Category.assoc,f,e]
  exact ⟨Y ≫ (core _).ι,congrArg (· ≫ (core (Mapping Δ[2] C)).ι) ym,
    congrArg (· ≫ (core (Mapping (Λ[2,0] : SSet) C)).ι) yf⟩

/-- A relative lifting problem for a simplex reduces to the single
fiber over its initial vertex, with a constant reference triangle. -/
lemma ofConstant {n : ℕ} (hn : 0 < n) {b : Δ[n] ⟶ strong F E}
    {s : Δ[n] ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}
    {t : (∂Δ[n] : SSet) ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}
    (H : Family.{u,v} j b s) (A : Family.{u,v} j (∂Δ[n].ι ≫ b) t)
    (fill : ∀ (b₀ : Vertex (strong F E)) (s₀ : Vertex (Mapping Δ[2] Monoidal.Ambient.{v})),
      Family.{u,v} j (SSet.const (X := Δ[n]) b₀) (SSet.const s₀) →
      ∀ a, Family.{u,v} j (SSet.const (X := (∂Δ[n] : SSet)) b₀) a →
        ∃ z, Family.{u,v} j (SSet.const (X := Δ[n]) b₀) z ∧ ∂Δ[n].ι ≫ z = a) :
    ∃ z, Family.{u,v} j b z ∧ ∂Δ[n].ι ≫ z = t := by
  have : Categories.{v}.Quasicategory := MotCategoriesQuasi.quasi
  have : Monoidal.Ambient.{v}.Quasicategory := MotMappingCore.exponentials.2 _ _
  have w : t ≫ hornMap _ = (∂Δ[n].ι ≫ s) ≫ hornMap _ :=
    hornEq (A.1.trans (pull H ∂Δ[n].ι).1.symm) (A.2.1.trans (pull H ∂Δ[n].ι).2.1.symm)
  obtain ⟨K,stop,fixed,extend⟩ := moveWall s t (goodFamily H) (goodFamily A) w
  let m := (∂Δ[n].ι ▷ (Δ[1] : SSet)) ≫ MotKan.shrink n
  have f : K ≫ hornMap _ = (m ≫ s) ≫ hornMap _ := fixed
  have end₁ : MotKan.endpoint _ 1 ≫ m = ∂Δ[n].ι := by
    change ι₁ ≫ (∂Δ[n].ι ▷ _) ≫ MotKan.shrink n = _
    rw [ι₁_comp_assoc,MotKan.shrink_one,Category.comp_id]
  have start := backwards (j := j) (m ≫ b) K
    ((fixedFace f 2 (by decide)).trans (pull H m).1)
    ((fixedFace f 1 (by decide)).trans (pull H m).2.1)
    (by rw [stop,← Category.assoc,end₁]; exact A)
  let i : Vertex (Δ[n] : SSet.{v+1}) := stdSimplex.obj₀Equiv.symm 0
  have end₀ : MotKan.endpoint _ 0 ≫ m = SSet.const i := by
    change ι₀ ≫ (∂Δ[n].ι ▷ _) ≫ MotKan.shrink n = _
    rw [ι₀_comp_assoc,MotKan.shrink_zero,comp_const]
  rw [← Category.assoc,end₀,const_comp] at start
  have ref := pull H (SSet.const (X := Δ[n]) i)
  rw [const_comp,const_comp] at ref
  obtain ⟨z,Z,wall⟩ := fill _ _ ref _ start
  have zf : z ≫ hornMap _ = SSet.const (s.app _ i) ≫ hornMap _ :=
    hornEq (Z.1.trans ref.1.symm) (Z.2.1.trans ref.2.1.symm)
  obtain ⟨y,wy,py⟩ := extend z (goodFamily Z) wall (by
    rw [← Category.assoc,MotKan.shrink_zero,← Category.assoc,const_comp]
    exact zf)
  refine ⟨y,⟨(fixedFace py 2 (by decide)).trans H.1,
    (fixedFace py 1 (by decide)).trans H.2.1,?_⟩,wy⟩
  intro x
  have hx := A.2.2 ⟨x,onBoundary hn x⟩
  rw [← wy,Category.assoc] at hx
  exact hx

open HomotopicalAlgebra MotMappingCore

lemma normalizeWall {C : SSet.{v}} [C.Quasicategory] {n : ℕ}
    (a : (∂Δ[n+1] : SSet) ⟶ Mapping Δ[2] C)
    (ha : ∀ x : (∂Δ[n+1] : SSet.{v}) _⦋1⦌, Good (a.app _ x))
    (x : Vertex (Mapping Δ[2] C)) (w : a ≫ hornMap C = SSet.const (x) ≫ hornMap C) :
    ∃ (K : (∂Δ[n+1] : SSet) ⊗ Δ[1] ⟶ Mapping Δ[2] C) (y : Vertex (Mapping Δ[2] C)),
      ι₁ ≫ K = a ∧ K ≫ hornMap C = SSet.const x ≫ hornMap C ∧
      MotKan.inc n ≫ ι₀ ≫ K = SSet.const y := by
  let p := restrictAlong C Λ[2,0].ι
  have : Fibration p := MotCategoriesComparison.Reedy.subcomplex _
  let t := toCore a ha
  let y := (t ≫ p).app _ ((MotKan.inc n).app _ (MotKan.origin n))
  let b := SSet.const (X := 𝟙_ SSet) y
  have e : y.val = (hornMap C).app _ x := by
    rw [const_comp] at w
    have h := congrArg (fun d : (∂Δ[n+1] : SSet) ⟶ Mapping (Λ[2,0] : SSet) C => d.app _ ((MotKan.inc n).app _ (MotKan.origin n))) w
    dsimp only at h
    rw [MappingUniversal.constVertex] at h
    exact h
  have tp : t ≫ p = SSet.const y := by
    rw [← cancel_mono (core (Mapping (Λ[2,0] : SSet) C)).ι,const_comp]
    change _ = SSet.const y.val
    rw [e,← const_comp x (hornMap C)]
    exact w
  have : Fibration (first b p) := by
    rw [modelCategoryQuillen.fibration_iff]
    exact MorphismProperty.of_isPullback (fiberProductSquare b p).flip ((modelCategoryQuillen.fibration_iff _).mp ‹Fibration p›)
  have : (𝟙_ SSet.{v}).KanComplex := unitKan
  have : (fiberProduct b p).KanComplex := isFibrant_of_fibration (first b p)
  let f := pairOver (toUnit _) t (show toUnit _ ≫ b = t ≫ p from tp.symm)
  obtain ⟨L,z,l,h⟩ := MotKan.normalize f
  let q := second b p ≫ (core (Mapping Δ[2] C)).ι
  refine ⟨L ≫ q,q.app _ z,by rw [← Category.assoc,l]; rfl,?_,?_⟩
  · change L ≫ second b p ≫ p ≫ (core (Mapping (Λ[2,0] : SSet) C)).ι = _
    rw [← Category.assoc (second _ _) p,← (fiberProductSquare b p).w,Category.assoc]
    unfold b
    rw [const_comp,comp_const,comp_const,const_comp]
    exact congrArg SSet.const e
  · rw [← Category.assoc ι₀,← Category.assoc,h,const_comp]

/-- Only a based sphere in the fixed fiber remains. In dimension one
the front face is a point with no boundary condition. -/
lemma ofNormalized {n : ℕ} {b : Δ[n+1] ⟶ strong F E}
    {s : Δ[n+1] ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}
    {t : (∂Δ[n+1] : SSet) ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}
    (H : Family.{u,v} j b s) (A : Family.{u,v} j (∂Δ[n+1].ι ≫ b) t)
    (fill : ∀ (b₀ : Vertex (strong F E)) (y : Vertex (Mapping Δ[2] Monoidal.Ambient.{v}))
      (a : (∂Δ[n+1] : SSet) ⟶ Mapping Δ[2] Monoidal.Ambient.{v}),
      Family.{u,v} j (SSet.const b₀) a → MotKan.inc n ≫ a = SSet.const y →
      ∃ z, Family.{u,v} j (SSet.const (X := Δ[n+1]) b₀) z ∧ ∂Δ[n+1].ι ≫ z = a) :
    ∃ z, Family.{u,v} j b z ∧ ∂Δ[n+1].ι ≫ z = t := by
  have : Categories.{v}.Quasicategory := MotCategoriesQuasi.quasi
  have : Monoidal.Ambient.{v}.Quasicategory := MotMappingCore.exponentials.2 _ _
  apply ofConstant (Nat.succ_pos _) H A
  intro b₀ s₀ R a ha
  have R' := pull R ∂Δ[n+1].ι
  rw [comp_const,comp_const] at R'
  have w := hornEq (ha.1.trans R'.1.symm) (ha.2.1.trans R'.2.1.symm)
  obtain ⟨K,y,k,fixed,norm⟩ := normalizeWall a (goodFamily ha) s₀ w
  have S := pull R (SSet.const (X := (∂Δ[n+1] : SSet) ⊗ Δ[1]) (stdSimplex.obj₀Equiv.symm 0))
  rw [comp_const,comp_const] at S
  have l := (fixedFace fixed 2 (by decide)).trans S.1
  have r := (fixedFace fixed 1 (by decide)).trans S.2.1
  have Y := backwards (SSet.const b₀) K l r
    (by change Family _ (ι₁ ≫ _) (ι₁ ≫ K); rw [k,comp_const]; exact ha)
  rw [comp_const] at Y
  obtain ⟨z,Z,e⟩ := fill b₀ y _ Y norm
  exact ofDeformation (Nat.succ_pos _) Z (by rw [comp_const]; exact ha)
    K e.symm k l (by rw [← Category.assoc ∂Δ[n+1].ι,comp_const,← Category.assoc,comp_const]; exact r)

lemma pasteFixed {C D : SSet.{v}} {n : ℕ} (p : C ⟶ D) (y : Vertex C)
    (a : (∂Δ[n+1] : SSet) ⟶ C) (ha : MotKan.inc n ≫ a = SSet.const y)
    (w : a ≫ p = SSet.const (p.app _ y))
    (H : Δ[n] ⊗ Δ[1] ⟶ C)
    (l : ι₀ ≫ H = SSet.const y) (r : ι₁ ≫ H = MotKan.front n ≫ a)
    (k : (∂Δ[n].ι ▷ _) ≫ H = SSet.const y)
    (f : H ≫ p = SSet.const (p.app _ y)) :
    ∃ K : (∂Δ[n+1] : SSet) ⊗ Δ[1] ⟶ C, ι₀ ≫ K = SSet.const y ∧ ι₁ ≫ K = a ∧
      K ≫ p = SSet.const (p.app _ y) := by
  let b := SSet.const (X := 𝟙_ SSet) (p.app _ y)
  let X := fiberProduct b p
  let q : X ⟶ C := second b p
  let x : Vertex X := ⟨(PUnit.unit,y),MappingUniversal.constVertex _ _⟩
  let A := pairOver (toUnit _) a (show toUnit _ ≫ b = a ≫ p from w.symm)
  let U := pairOver (toUnit _) H (show toUnit _ ≫ b = H ≫ p from f.symm)
  have ext {V : SSet.{v}} {s t : V ⟶ X} (e : s ≫ q = t ≫ q) : s = t :=
    over_ext (SemiCartesianMonoidalCategory.toUnit_unique _ _) e
  have eq {V : SSet.{v}} : SSet.const (X := V) x ≫ q = SSet.const y := const_comp x q
  have m : MotKan.inc n ≫ A = SSet.const x := ext (by rw [eq]; exact ha)
  have d : ι₀ ≫ U = MotKan.front n ≫ SSet.const x := ext (by rw [comp_const,eq]; exact l)
  have g : ι₁ ≫ U = MotKan.front n ≫ A := ext r
  have h : (∂Δ[n].ι ▷ _) ≫ U = SSet.const x := ext (by rw [eq]; exact k)
  obtain ⟨K,u,v⟩ := MotKan.pastePath (comp_const _ x) m U d g h
  refine ⟨K ≫ q,by rw [← Category.assoc,u,eq],by rw [← Category.assoc,v]; rfl,?_⟩
  rw [Category.assoc,show q ≫ p = _ from (fiberProductSquare b p).w.symm]
  unfold b
  rw [comp_const,comp_const]

/-- The residual comparison problem concerns a single simplex with constant
proper faces. No preservation test is needed on the interior of its homotopy. -/
def BasedComparison (j : Vertex (strong F G)) (E : SymmetricMonoidal.{v}) (n : ℕ) : Prop :=
  ∀ (b₀ : Vertex (strong F E)) (y : Vertex (Mapping Δ[2] Monoidal.Ambient.{v}))
    (d : Δ[n] ⟶ Mapping Δ[2] Monoidal.Ambient.{v}),
    Family.{u,v} j (SSet.const (X := Δ[n]) b₀) (SSet.const y) →
    Family.{u,v} j (SSet.const b₀) d → ∂Δ[n].ι ≫ d = SSet.const y →
    ∃ H : Δ[n] ⊗ Δ[1] ⟶ Mapping Δ[2] Monoidal.Ambient.{v},
      ι₀ ≫ H = SSet.const y ∧ ι₁ ≫ H = d ∧
      (∂Δ[n].ι ▷ _) ≫ H = SSet.const y ∧
      H ≫ edgeRestriction _ 2 = SSet.const ((forgetEndpoints _ _).app _ j) ∧
      H ≫ edgeRestriction _ 1 = SSet.const b₀ ≫ forgetEndpoints _ _

theorem ofBased {n : ℕ} {b : Δ[n+1] ⟶ strong F E}
    {s : Δ[n+1] ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}
    {t : (∂Δ[n+1] : SSet) ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}
    (H : Family.{u,v} j b s) (A : Family.{u,v} j (∂Δ[n+1].ι ≫ b) t)
    (cmp : BasedComparison.{u,v} j E n) :
    ∃ z, Family.{u,v} j b z ∧ ∂Δ[n+1].ι ≫ z = t := by
  apply ofNormalized H A
  intro b₀ y a ha h
  have ref := pull ha (MotKan.inc n)
  rw [comp_const,h] at ref
  have Y {U : SSet.{v+1}} : Family.{u,v} j (SSet.const (X := U) b₀) (SSet.const y) := by
    have w := pull ref (SSet.const (X := U) (MotKan.origin n))
    rwa [comp_const,comp_const] at w
  have D := pull ha (MotKan.front n)
  rw [comp_const] at D
  have edge : ∂Δ[n].ι ≫ MotKan.front n ≫ a = SSet.const y := by
    rw [← Category.assoc]
    change (MotKan.rim n ≫ MotKan.inc n) ≫ a = _
    rw [Category.assoc,h,comp_const]
  obtain ⟨L,l,r,k,p,q⟩ := cmp b₀ y _ Y D edge
  have w := hornEq (ha.1.trans Y.1.symm) (ha.2.1.trans Y.2.1.symm)
  have f := hornEq (p.trans Y.1.symm) (q.trans Y.2.1.symm)
  rw [const_comp] at w f
  obtain ⟨K,u,v,z⟩ := pasteFixed _ y a h w L l r k f
  rw [← const_comp y (hornMap _)] at z
  apply ofDeformation (Nat.succ_pos _) Y (by rw [comp_const]; exact ha) K
  · rw [comp_const]; exact u
  · exact v
  · exact (fixedFace z 2 (by decide)).trans Y.1
  · rw [← Category.assoc ∂Δ[n+1].ι,comp_const,← Category.assoc,comp_const]
    exact (fixedFace z 1 (by decide)).trans Y.2.1

end GeoVolumeTwo.MotDay.Restriction.Relative

namespace GeoVolumeTwo.MotDay.Restriction

/-- The based comparison in dimension m gives strict extension of arbitrary
prescribed boundaries in dimension m + 1. -/
theorem extensionRelative_conditional
    (compare : Relative.Expected.basedComparison.{u,v}) :
    Expected.extensionRelative.{u,v} := by
  intro X hX small F e he y hy fullyFaithful dense G q j f hq hj natural
    colimits compatible free restriction E presentable tensor n hn
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ m =>
    intro b h reference a prescribed
    exact Relative.ofBased reference prescribed
      (compare X small F e he y hy fullyFaithful dense G q j f hq hj natural
        colimits compatible free restriction E presentable tensor m)

end GeoVolumeTwo.MotDay.Restriction

universe v8_closure_a4c5db322da50688_u0 v8_closure_a4c5db322da50688_u1
theorem _root_.«GeoVolumeTwo».«MotDay».«Restriction».«extensionRelative» : _root_.«GeoVolumeTwo».«MotDay».«Restriction».«Expected».«extensionRelative».{v8_closure_a4c5db322da50688_u0, v8_closure_a4c5db322da50688_u1} :=
  @_root_.«GeoVolumeTwo».«MotDay».«Restriction».«extensionRelative_conditional».{v8_closure_a4c5db322da50688_u0, v8_closure_a4c5db322da50688_u1} (@_root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«basedComparison».{v8_closure_a4c5db322da50688_u0, v8_closure_a4c5db322da50688_u1})
