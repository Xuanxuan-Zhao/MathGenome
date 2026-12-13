import Mathlib.CategoryTheory.Adhesive.PushoutProduct
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCellsContract
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotCellsContract
open GeoVolumeTwo.Mot Mot.MappingCore Mot.MappingUniversal
open MotMappingCore Pointwise Comparison SSet MotMappingPointwise.Border
variable {A B C D K T U : SSet.{u}}

/-- Evaluation at the source factors through the pair of endpoints. -/
lemma sourceInner [C.Quasicategory] : InnerFibration (src C) := by
  have hf : InnerFibration (fst C C) := by
    constructor
    rintro _ _ _ ⟨j,l,r⟩
    refine ⟨fun {a b} w => ?_⟩
    obtain ⟨z,k⟩ := Quasicategory.hornFilling l r (a ≫ snd C C)
    exact ⟨⟨lift b z, CartesianMonoidalCategory.hom_ext _ _ w.w.symm k.symm,rfl⟩⟩
  rw [innerFibration_iff]
  have := endsInner C
  exact innerFibrations.comp_mem (ends (src C) (tgt C)) (fst C C) (mem_innerFibrations (ends (src C) (tgt C)))
    (mem_innerFibrations (fst C C))

/-- Variant of Border.relArrowSub with a prescribed, possibly moving base arrow.
The union with the boundary fixes every vertex, so only the local tests
from the zero end to the one end enter relativeLift. -/
lemma movingSub [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (f g : T ⟶ C) (baseArrow : T ⟶ Arr D)
    (hs : baseArrow ≫ src D = f ≫ p) (ht : baseArrow ≫ tgt D = g ≫ p)
    (hl : ∀ x y : Vertex T, Local p (f.app _ x) (g.app _ y))
    (S : T.Subcomplex) (a : (S : SSet) ⟶ Arr C)
    (s : a ≫ src C = S.ι ≫ f) (t : a ≫ tgt C = S.ι ≫ g)
    (w : a ≫ act p = S.ι ≫ baseArrow) :
    ∃ z : T ⟶ Arr C, z ≫ src C = f ∧ z ≫ tgt C = g ∧ z ≫ act p = baseArrow ∧
      S.ι ≫ z = a := by
  let L := (∂Δ[1]).unionProd S
  let q := Subcomplex.unionProd.isPushout ∂Δ[1] S
  have e : (∂Δ[1].ι ▷ (S : SSet)) ≫ uncurry a = bd ◁ S.ι ≫ uncurry (pairEnds f g) := by
    rw [← uncurry_pre_app,← uncurry_natural_left,pairPre,(pairIff _ _ a).mpr ⟨s,t⟩]
  let d := q.desc _ _ e
  have l : Subcomplex.unionProd.ι₁ ∂Δ[1] S ≫ d = uncurry a := q.inl_desc _ _ _
  have r : Subcomplex.unionProd.ι₂ ∂Δ[1] S ≫ d = uncurry (pairEnds f g) := q.inr_desc _ _ _
  let b := uncurry (baseArrow)
  have k : d ≫ p = L.ι ≫ b := by
    apply q.hom_ext
    · rw [← Category.assoc,l,Subcomplex.unionProd.ι₁_ι_assoc,← uncurry_natural_right]
      change uncurry (a ≫ act p) = _
      rw [w,uncurry_natural_left]
    · rw [← Category.assoc,r,Subcomplex.unionProd.ι₂_ι_assoc,← uncurry_natural_right,
        pairPost]
      unfold b
      rw [← uncurry_pre_app,(pairIff _ _ _).mpr ⟨hs,ht⟩]
  have all (x : Vertex (Δ[1] ⊗ T)) : x ∈ L.obj _ :=
    Or.inr ⟨by rw [boundary_obj_eq_univ 0 1]; trivial,Set.mem_univ _⟩
  let v (x : Vertex (Δ[1] ⊗ T)) := d.app _ ⟨x,all x⟩
  have vl (x : Vertex T) : v (stdSimplex.obj₀Equiv.symm 0,x) = f.app _ x := by
    rw [pairEnds,uncurry_curry] at r
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app r (Opposite.op ⦋0⦌))
      ((((MotKan.ins T 0).app _ x).2,x) : Vertex (bd ⊗ T))
    exact eq
  have vr (x : Vertex T) : v (stdSimplex.obj₀Equiv.symm 1,x) = g.app _ x := by
    rw [pairEnds,uncurry_curry] at r
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app r (Opposite.op ⦋0⦌))
      ((((MotKan.ins T 1).app _ x).2,x) : Vertex (bd ⊗ T))
    exact eq
  obtain ⟨z,u,m,_⟩ := relativeLift p b L d k v
    (fun x => ConcreteCategory.congr_hom (NatTrans.congr_app k _) ⟨x,all x⟩)
    (fun _ => rfl) (by
      intro n x hx
      have sur : Function.Surjective (stdSimplex.asOrderHom x.1) :=
        Classical.byContradiction fun hh => hx (.inr ⟨hh,Set.mem_univ _⟩)
      obtain ⟨i,hi⟩ := sur 0
      obtain ⟨j,hj⟩ := sur 1
      have h₀ : stdSimplex.asOrderHom x.1 0 = 0 :=
        le_antisymm (((stdSimplex.asOrderHom x.1).monotone (Fin.zero_le i)).trans_eq hi) (Fin.zero_le _)
      have h₁ : stdSimplex.asOrderHom x.1 (Fin.last _) = 1 :=
        le_antisymm (Fin.le_last _) (hj ▸ (stdSimplex.asOrderHom x.1).monotone (Fin.le_last j))
      let y (i : Fin (n+2)) := (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm i)
      have ye (i) : y i = (stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom x.1 i),(y i).2) := by
        apply Prod.ext
        · apply stdSimplex.ext; intro k
          have : k = 0 := by omega
          subst k; rfl
        · rfl
      change Local p (v (y 0)) (v (y (Fin.last _)))
      rw [ye 0,ye (Fin.last _),h₀,h₁,vl,vr]
      exact hl _ _)
  have z₁ : (Δ[1] ◁ S.ι) ≫ z = uncurry a := by
    rw [← Subcomplex.unionProd.ι₁_ι,Category.assoc,m,l]
  have z₂ : (∂Δ[1].ι ▷ T) ≫ z = uncurry (pairEnds f g) := by
    rw [← Subcomplex.unionProd.ι₂_ι,Category.assoc,m,r]
  have en := (pairIff f g (curry z)).mp (uncurry_injective (by rw [uncurry_pre_app,uncurry_curry,z₂]))
  exact ⟨_,en.1,en.2,uncurry_injective (by rw [act,uncurry_natural_right,uncurry_curry,u]),
    uncurry_injective (by rw [uncurry_natural_left,uncurry_curry,z₁])⟩

lemma moving [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (f g : T ⟶ C) (baseArrow : T ⟶ Arr D)
    (hs : baseArrow ≫ src D = f ≫ p) (ht : baseArrow ≫ tgt D = g ≫ p)
    (hl : ∀ x y : Vertex T, Local p (f.app _ x) (g.app _ y))
    (j : A ⟶ T) [Mono j] (a : A ⟶ Arr C)
    (s : a ≫ src C = j ≫ f) (t : a ≫ tgt C = j ≫ g)
    (w : a ≫ act p = j ≫ baseArrow) :
    ∃ z : T ⟶ Arr C, z ≫ src C = f ∧ z ≫ tgt C = g ∧ z ≫ act p = baseArrow ∧
      j ≫ z = a := by
  let e := asIso (Subcomplex.toRange j)
  have ej : e.inv ≫ j = (Subcomplex.range j).ι := by rw [← cancel_epi e.hom,Iso.hom_inv_id_assoc]; rfl
  obtain ⟨z,u,v,k,l⟩ := movingSub p f g baseArrow hs ht hl (Subcomplex.range j) (e.inv ≫ a)
    (by rw [Category.assoc,s,← Category.assoc,ej])
    (by rw [Category.assoc,t,← Category.assoc,ej])
    (by rw [Category.assoc,w,← Category.assoc,ej])
  exact ⟨z,u,v,k,by rw [← Subcomplex.toRange_ι j,Category.assoc,l]; exact Iso.hom_inv_id_assoc e _⟩

def root (T : SSet.{u}) (o : Vertex K) : T ⟶ T ⊗ K := lift (𝟙 _) (SSet.const o)

/-- Glue two prescribed faces and retain joint detection of equations. -/
lemma glue (i : U ⟶ T) [Mono i] (o : Vertex K)
    (a : U ⊗ K ⟶ A) (b : T ⟶ A) (e : root U o ≫ a = i ≫ b) :
    ∃ (P : SSet.{u}) (m : P ⟶ T ⊗ K) (_ : Mono m) (r : P ⟶ A)
      (l : U ⊗ K ⟶ P) (k : T ⟶ P),
      l ≫ m = i ▷ K ∧ k ≫ m = root T o ∧ l ≫ r = a ∧ k ≫ r = b ∧
      ∀ {X : SSet.{u}} (g h : P ⟶ X), l ≫ g = l ≫ h → k ≫ g = k ≫ h → g = h := by
  let j := SSet.const (X := 𝟙_ SSet) o
  have : Mono j := mono_of_mono_fac (show j ≫ toUnit K = 𝟙 _ from
    SemiCartesianMonoidalCategory.toUnit_unique _ _)
  let q := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  have hm : Mono q.ι := by
    change Mono (Arrow.mk i □ Arrow.mk j).hom
    have : Mono (Arrow.mk i).hom := by exact (inferInstance : Mono i)
    have : Mono (Arrow.mk j).hom := by exact (inferInstance : Mono j)
    infer_instance
  have w : (i ▷ 𝟙_ SSet) ≫ fst _ _ ≫ b = U ◁ j ≫ a := by
    change fst U _ ≫ i ≫ b = (fst U _ ≫ root U o) ≫ a
    rw [Category.assoc,e]
  refine ⟨_,q.ι,hm,q.isPushout.desc _ _ w,q.inr,(ρ_ T).inv ≫ q.inl,
    q.inr_ι,?_,q.isPushout.inr_desc _ _ _,?_,?_⟩
  · rw [Category.assoc,q.inl_ι]; rfl
  · rw [Category.assoc,IsPushout.inl_desc]; rfl
  · intro X g h hl hk
    apply q.isPushout.hom_ext _ hl
    rw [Category.assoc,Category.assoc] at hk
    exact (cancel_epi _).mp hk

lemma swapSide (a : A ⟶ Arr (Arr C)) (i : Fin 2) :
    atEnd i A ≫ MotMappingPointwise.Border.swap a = a ≫ act (evalAt C 1 i) := by
  apply uncurry_injective
  rw [uncurry_natural_left,MotMappingPointwise.Border.swap,uncurry_curry,
    act,uncurry_natural_right,← end_uncurry]
  rfl

lemma value (a : A ⟶ Arr C) (x : Vertex A) :
    a.app _ x = Named (lift (𝟙 Δ[1]) (SSet.const x) ≫ uncurry a) := by
  have h : SSet.const (X := 𝟙_ SSet) x ≫ a =
      name (lift (𝟙 Δ[1]) (SSet.const x) ≫ uncurry a) := by
    apply uncurry_injective
    rw [name,uncurry_curry,uncurry_natural_left]
    rfl
  simpa [Named] using ConcreteCategory.congr_hom (NatTrans.congr_app h (Opposite.op ⦋0⦌)) PUnit.unit

lemma movingTwo [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (i : U ⟶ T) [Mono i] (o : Vertex K)
    (f g : T ⊗ K ⟶ C) (b : T ⊗ K ⟶ Arr D)
    (hs : b ≫ src D = f ≫ p) (ht : b ≫ tgt D = g ≫ p)
    (hl : ∀ x y : Vertex (T ⊗ K), Local p (f.app _ x) (g.app _ y))
    (a : U ⊗ K ⟶ Arr C) (d : T ⟶ Arr C)
    (e : root U o ≫ a = i ≫ d)
    (s : a ≫ src C = (i ▷ K) ≫ f) (t : a ≫ tgt C = (i ▷ K) ≫ g)
    (w : a ≫ act p = (i ▷ K) ≫ b)
    (s' : d ≫ src C = root T o ≫ f) (t' : d ≫ tgt C = root T o ≫ g)
    (w' : d ≫ act p = root T o ≫ b) :
    ∃ z : T ⊗ K ⟶ Arr C, z ≫ src C = f ∧ z ≫ tgt C = g ∧
      (i ▷ K) ≫ z = a ∧ root T o ≫ z = d := by
  obtain ⟨P,m,hm,r,l,k,lm,km,lr,kr,ext⟩ := glue i o a d e
  have eq {A X : SSet.{u}} (h : A ⟶ X) (u : T ⊗ K ⟶ X)
      (r' : P ⟶ A) (a' : U ⊗ K ⟶ A) (d' : T ⟶ A)
      (la : l ≫ r' = a') (kd : k ≫ r' = d')
      (a₁ : a' ≫ h = (i ▷ K) ≫ u) (d₁ : d' ≫ h = root T o ≫ u) :
      r' ≫ h = m ≫ u := by
    apply ext
    · rw [← Category.assoc,la,← Category.assoc,lm,a₁]
    · rw [← Category.assoc,kd,← Category.assoc,km,d₁]
  obtain ⟨z,u,v,_,h⟩ := moving p f g b hs ht hl m r
    (eq _ _ r a d lr kr s s') (eq _ _ r a d lr kr t t') (eq _ _ r a d lr kr w w')
  exact ⟨z,u,v,by rw [← lm,Category.assoc,h,lr],by rw [← km,Category.assoc,h,kr]⟩

def flow (T : SSet.{u}) (H : K ⊗ Δ[1] ⟶ K) : Δ[1] ⊗ (T ⊗ K) ⟶ T ⊗ K :=
  lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _) ≫ H)

lemma flowStart (H : K ⊗ Δ[1] ⟶ K) (o : Vertex K) (h : ι₀ ≫ H = SSet.const o) :
    atEnd 0 (T ⊗ K) ≫ flow T H = fst _ _ ≫ root T o := by
  apply CartesianMonoidalCategory.hom_ext
  · rfl
  · change snd T K ≫ ι₀ ≫ H = fst T K ≫ SSet.const o
    rw [h,comp_const,comp_const]

lemma flowFinish (H : K ⊗ Δ[1] ⟶ K) (h : ι₁ ≫ H = 𝟙 K) :
    atEnd 1 (T ⊗ K) ≫ flow T H = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rfl
  · change snd T K ≫ ι₁ ≫ H = snd T K
    rw [h,Category.comp_id]

lemma flowRoot (H : K ⊗ Δ[1] ⟶ K) (o : Vertex K)
    (h : lift (SSet.const o) (𝟙 Δ[1]) ≫ H = SSet.const o) :
    (Δ[1] ◁ root T o) ≫ flow T H = snd _ _ ≫ root T o := by
  apply CartesianMonoidalCategory.hom_ext
  · rfl
  · change fst Δ[1] T ≫ lift (SSet.const o) (𝟙 Δ[1]) ≫ H = snd Δ[1] T ≫ SSet.const o
    rw [h,comp_const,comp_const]

def track (T : SSet.{u}) (H : K ⊗ Δ[1] ⟶ K) (f : K ⟶ C) : T ⊗ K ⟶ Arr C :=
  curry (flow T H ≫ snd _ _ ≫ f)

lemma trackVertex (H : K ⊗ Δ[1] ⟶ K) (f : K ⟶ C) (x : Vertex (T ⊗ K)) :
    (track T H f).app _ x = Named (lift (SSet.const x.2) (𝟙 Δ[1]) ≫ H ≫ f) := by
  rw [value,track,uncurry_curry]
  congr 1

lemma trackStart (H : K ⊗ Δ[1] ⟶ K) (o : Vertex K) (h : ι₀ ≫ H = SSet.const o)
    (f : K ⟶ C) : track T H f ≫ src C = SSet.const (f.app _ o) := by
  rw [src,← end_uncurry,track,uncurry_curry,← Category.assoc,flowStart H o h]
  change SSet.const o ≫ f = _
  rw [const_comp]

lemma trackFinish (H : K ⊗ Δ[1] ⟶ K) (h : ι₁ ≫ H = 𝟙 K)
    (f : K ⟶ C) : track T H f ≫ tgt C = snd _ _ ≫ f := by
  rw [tgt,← end_uncurry,track,uncurry_curry,← Category.assoc,flowFinish H h,Category.id_comp]

lemma stillConst (z : Vertex C) : still (SSet.const (X := T) z) = SSet.const
    (Named (SSet.const (X := Δ[1]) z)) := by
  apply uncurry_injective
  rw [still,uncurry_curry,constName,uncurry_natural_left,name,uncurry_curry,
    comp_const,comp_const,comp_const]

theorem contracted : CellsContract.Expected.contracted.{u} := by
  intro K C _ o H h₀ h₁ ho f z hl U T i _ w d hw ds dt he
  change root U o ≫ w = i ≫ d at he
  have : InnerFibration (src C) := sourceInner
  let g := still (SSet.const (X := T ⊗ K) z)
  let b := fst T K ≫ d
  have hs : b ≫ src C = track T H f ≫ src C := by
    rw [trackStart H o h₀]
    unfold b
    rw [Category.assoc,ds,comp_const]
  have ht : b ≫ tgt C = g ≫ src C := by
    unfold g b
    rw [src,stillEnd,Category.assoc,dt,comp_const]
  have loc (x y : Vertex (T ⊗ K)) :
      Local (src C) ((track T H f).app _ x) (g.app _ y) := by
    unfold g
    rw [trackVertex,stillConst]
    exact hl x.2
  obtain ⟨a,ha⟩ := swapSurj (flow U H ≫ w)
  obtain ⟨c,hc⟩ := swapSurj (snd Δ[1] T ≫ d)
  have e : root U o ≫ a = i ≫ c := by
    apply swapInj
    rw [swapLeft,swapLeft,ha,hc,← Category.assoc,flowRoot H o ho,Category.assoc,he]
    rfl
  have s : a ≫ src _ = (i ▷ K) ≫ track T H f := by
    apply uncurry_injective
    rw [src,← swapEnd,ha,Category.assoc,hw.1,uncurry_natural_left,track,uncurry_curry]
    rfl
  have t : a ≫ tgt _ = (i ▷ K) ≫ g := by
    apply uncurry_injective
    unfold g
    rw [tgt,← swapEnd,ha,Category.assoc,hw.2,comp_const,uncurry_natural_left,still,
      uncurry_curry,comp_const,comp_const]
  have u : a ≫ act (src C) = (i ▷ K) ≫ b := by
    rw [src,← swapSide,ha,← Category.assoc,flowStart H o h₀,Category.assoc,he]
    rfl
  have s' : c ≫ src _ = root T o ≫ track T H f := by
    apply uncurry_injective
    rw [src,← swapEnd,hc,Category.assoc,ds,comp_const,uncurry_natural_left,track,
      uncurry_curry,← Category.assoc,flowRoot H o ho]
    change _ = SSet.const o ≫ f
    rw [const_comp]
  have t' : c ≫ tgt _ = root T o ≫ g := by
    apply uncurry_injective
    unfold g
    rw [tgt,← swapEnd,hc,Category.assoc,dt,comp_const,uncurry_natural_left,still,
      uncurry_curry,comp_const,comp_const]
  have u' : c ≫ act (src C) = root T o ≫ b := by
    rw [src,← swapSide,hc]
    rfl
  obtain ⟨q,qs,qt,qa,qc⟩ := movingTwo (src C) i o (track T H f) g b hs ht loc
    a c e s t u s' t' u'
  refine ⟨q ≫ act (tgt C),⟨?_,?_⟩,?_,?_⟩
  · rw [ev,show q ≫ evalAt _ 1 0 = _ from qs,trackFinish H h₁]
  · rw [ev,show q ≫ evalAt _ 1 1 = _ from qt]
    exact stillEnd _ _
  · rw [← Category.assoc,qa,tgt,← swapSide,ha,← Category.assoc,flowFinish H h₁,
      Category.id_comp]
  · change root T o ≫ _ = _
    rw [← Category.assoc,qc,tgt,← swapSide,hc]
    rfl

end GeoVolumeTwo.MotCellsContract
