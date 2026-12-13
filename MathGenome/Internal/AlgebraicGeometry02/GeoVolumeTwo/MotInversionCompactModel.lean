import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategories
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversionCompactModel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesTransfer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelationsRankModel

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotInversionCompactModel
open Mot Mot.MappingCore Mot.MappingUniversal MotMappingCore Pointwise Comparison
open MotMappingPointwise MotRelationsRankModel SSet SSet.HomotopyCategory
variable {C T : SSet.{u}}

lemma chooseArrow [C.Quasicategory] {x y : Vertex C} (h : Inverse.Same x y) :
    ∃ z : Vertex (Arr C), (src C).app _ z = x ∧ (tgt C).app _ z = y ∧ Transfer.Eligible z := by
  obtain ⟨e,he⟩ : ∃ e : Edge x y, homMk e = h.some.hom := representative h.some.hom
  have g : Good e.edge := by rw [good_iff,he]; infer_instance
  let z := Named (SSet.yonedaEquiv.symm e.edge)
  have r : readSimplex (SSet.const (X := MotMappingPointwise.pt) z) = e.edge := by
    unfold z readSimplex
    rw [constName,show toUnit (𝟙_ SSet.{u}) = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp,name,uncurry_curry,
      Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  refine ⟨z,?_,?_,by unfold Transfer.Eligible; rwa [r]⟩
  · have w := readEnd (SSet.const z) ((src C).app _ z) 0 (const_comp _ _)
    rw [r] at w
    exact w.symm.trans e.src_eq
  · have w := readEnd (SSet.const z) ((tgt C).app _ z) 1 (const_comp _ _)
    rw [r] at w
    exact w.symm.trans e.tgt_eq

lemma natOfFamily [C.Quasicategory] {f g : T ⟶ C} (w : T ⟶ Arr C)
    (s : w ≫ src C = f) (t : w ≫ tgt C = g)
    (h : ∀ j : Vertex T, Transfer.Eligible (w.app _ j)) : NaturallyEquivalent f g := by
  obtain ⟨e,he⟩ := Transfer.encoded w s t
  have : IsIso (homMk e) := (good_iff e).mp (he.symm ▸ (Transfer.goodFamily w).mpr h)
  exact ⟨asIso (homMk e)⟩

/-- Choose representatives on objects, then normalize the entire diagram
relative to those vertices, including all higher simplices. -/
lemma compress [C.Quasicategory] (f : T ⟶ C) (G : Set (Vertex C))
    (small : Small.{v} G) (loc : ∀ x ∈ G, ∀ y ∈ G, SmallMapping.{u,v} x y)
    (rep : ∀ x : Vertex T, ∃ y ∈ G, Inverse.Same (f.app _ x) y) :
    ∃ (D : C.Subcomplex) (g : T ⟶ D.toSSet), Sized.{u,v} D ∧
      NaturallyEquivalent f (g ≫ D.ι) ∧ ∀ x : Vertex T, (g.app _ x).val ∈ G := by
  choose y hy e using rep
  choose a s t h using fun x => chooseArrow (e x)
  have := Transfer.srcInner (C := C)
  obtain ⟨w,sw,vw⟩ := Border.sectionOfLocal (src C) f a s
    (fun x _ => Transfer.srcLocal _ _ (h x))
  have eq := natOfFamily w sw rfl (fun j => by rw [vw]; exact h j)
  have mem (x : Vertex T) : (w ≫ tgt C).app _ x ∈ G := by
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,vw,t]
    exact hy x
  obtain ⟨D,d,i,r⟩ := hull G small loc
  obtain ⟨g,z,l,k,q⟩ := normalize D G i r _ mem
  have unit (x : Vertex T) : z.app _ x = Border.frozen Δ[1] ((w ≫ tgt C).app _ x) := by
    conv_rhs => rw [← l]
    exact q x
  refine ⟨D,g,d,?_,?_⟩
  · have eq' := natOfFamily z l k fun x => by
      rw [unit]
      have hh := (Transfer.goodFamily _).mp (frozenGood ((w ≫ tgt C).app _ x) T) x
      rwa [constVertex] at hh
    exact ⟨eq.some ≪≫ eq'.some⟩
  · intro x
    change (g ≫ D.ι).app _ x ∈ G
    rw [← k,NatTrans.comp_app,ConcreteCategory.comp_apply,unit,tgt,frozenEnd]
    exact mem x



lemma inverseWitness [C.Quasicategory] (e : C _⦋1⦌) (h : Good e) :
    ∃ s t : C _⦋2⦌, C.δ 2 s = e ∧ C.δ 1 s = C.σ 0 (C.δ 1 e) ∧
      C.δ 0 t = e ∧ C.δ 1 t = C.σ 0 (C.δ 0 e) ∧ ∀ (D : C.Subcomplex) (he : e ∈ D.obj _),
      s ∈ D.obj _ → t ∈ D.obj _ → Good (C := D.toSSet) ⟨e,he⟩ := by
  unfold Good at h
  obtain ⟨a,ha⟩ := representative (inv (homMk (Edge.mk' e)))
  obtain ⟨t⟩ := triangle a (Edge.mk' e) (.id _) (by erw [ha,IsIso.inv_hom_id,homMk_id])
  obtain ⟨s⟩ := triangle (Edge.mk' e) a (.id _) (by erw [ha,IsIso.hom_inv_id,homMk_id])
  refine ⟨s.simplex,t.simplex,s.d₂,s.d₁,t.d₀,t.d₁,?_⟩
  intro D he hs ht
  let b := a.toSubcomplex D (by erw [← s.d₀]; exact D.map _ hs)
  let f := Edge.mk' (X := D.toSSet) ⟨e,he⟩
  have p : f.CompStruct b (.id _) :=
    .mk ⟨s.simplex,hs⟩ (Subtype.ext s.d₂) (Subtype.ext s.d₀) (Subtype.ext s.d₁)
  have q : b.CompStruct f (.id _) :=
    .mk ⟨t.simplex,ht⟩ (Subtype.ext t.d₂) (Subtype.ext t.d₀) (Subtype.ext t.d₁)
  exact ⟨homMk b,(homMk_comp_homMk p).trans (homMk_id _),
    (homMk_comp_homMk q).trans (homMk_id _)⟩

namespace Closure

variable {I : Type} {X : I → SSet.{u}}

lemma finiteStage (A : ℕ → C.Subcomplex) (ha : Monotone A)
    [T.Finite] (f : T ⟶ C) (hf : Subcomplex.range f ≤ ⨆ n, A n) :
    ∃ n, Subcomplex.range f ≤ A n := by
  have hx (x : T.N) : ∃ n, f.app _ x.simplex ∈ (A n).obj _ := by
    have h := hf _ (show f.app _ x.simplex ∈ (Subcomplex.range f).obj _ from ⟨_,rfl⟩)
    simpa only [Subfunctor.iSup_obj,Set.mem_iUnion] using h
  choose b hb using hx
  let := Fintype.ofFinite T.N
  refine ⟨Finset.univ.sup b,?_⟩
  rintro m _ ⟨x,rfl⟩
  obtain ⟨n,a,_,y,e⟩ := T.exists_nonDegenerate (n := m.unop.len) x
  change f.app _ x ∈ _
  rw [e,NatTrans.naturality_apply f a.op]
  exact (A _).map a.op (ha (Finset.le_sup (f := b) (Finset.mem_univ (N.mk _ y.property))) _ (hb _))

abbrev Part (C : SSet.{u}) := {D : C.Subcomplex // Sized.{u,v} D}

lemma smallMaps (D : Part.{u,v} C) (K : SSet.{u}) [K.Finite] :
    Small.{v} (K ⟶ D.val.toSSet) := by
  have : ∀ m, Small.{v} (D.val.toSSet.obj m) := D.property
  have : ∀ m, Small.{v} (K.obj m) := fun m => by infer_instance
  apply small_of_injective (f := fun f : K ⟶ D.val.toSSet =>
    fun m => (f.app m : K.obj m → D.val.toSSet.obj m))
  intro a b e
  apply NatTrans.ext
  funext m
  ext x
  exact congrFun (congrFun e m) x

lemma unionSmall (D E : Part.{u,v} C) : Sized.{u,v} (D.val ⊔ E.val) := by
  intro m
  have := D.property m
  have := E.property m
  change Small.{v} (D.val.obj m ∪ E.val.obj m : Set _)
  infer_instance

/-- Close all arities simultaneously. Each operation reads a finite diagram
in one arity and contributes a small subcomplex to every arity. -/
lemma simultaneous (D : ∀ i, Part.{u,v} (X i)) {J : Type}
    (srcIdx : J → I) (K : J → SSet.{u}) [∀ j, (K j).Finite]
    (ops : ∀ j, (K j ⟶ X (srcIdx j)) → ∀ i, Part.{u,v} (X i)) :
    ∃ B : ∀ i, Part.{u,v} (X i), (∀ i, (D i).val ≤ (B i).val) ∧
      ∀ j (f : K j ⟶ X (srcIdx j)), Subcomplex.range f ≤ (B (srcIdx j)).val →
        ∀ i, (ops j f i).val ≤ (B i).val := by
  let P := ∀ i, Part.{u,v} (X i)
  let out (A : P) (j : J) (f : K j ⟶ (A (srcIdx j)).val.toSSet) (i : I) :=
    ops j (f ≫ (A (srcIdx j)).val.ι) i
  let add (A : P) (i : I) : Part.{u,v} (X i) :=
    ⟨⨆ j, ⨆ f, (out A j f i).val, by
      apply sizedSup
      intro j
      have := smallMaps (A (srcIdx j)) (K j)
      exact sizedSup _ fun f => (out A j f i).property⟩
  let step (A : P) : P := fun i =>
    ⟨(A i).val ⊔ (add A i).val,unionSmall _ _⟩
  let A : ℕ → P := Nat.rec D (fun _ => step)
  let E (i : I) (n : ℕ) := (A n i).val
  have mono (i) : Monotone (E i) := monotone_nat_of_le_succ fun _ => le_sup_left
  refine ⟨fun i => ⟨⨆ n, E i n,sizedSup _ fun n => (A n i).property⟩,
    fun i => le_iSup (E i) 0,?_⟩
  intro j f hf i
  obtain ⟨n,h⟩ := finiteStage _ (mono _) f hf
  apply le_trans _ (le_iSup (E i) (n+1))
  apply le_sup_of_le_right
  exact le_iSup_of_le j (le_iSup_of_le (Subcomplex.lift f h) le_rfl)

def GoodIn (B : C.Subcomplex) : Prop :=
  ∀ a : B.toSSet _⦋1⦌, Good a.val → Good a

lemma keepInverse [C.Quasicategory] (f : Δ[1] ⟶ C) :
    ∃ E : Part.{u,v} C, ∀ B : C.Subcomplex, E.val ≤ B →
      ∀ h : SSet.yonedaEquiv f ∈ B.obj _, Good (SSet.yonedaEquiv f) →
        Good (C := B.toSSet) ⟨SSet.yonedaEquiv f,h⟩ := by
  classical
  by_cases hg : Good (SSet.yonedaEquiv f)
  · obtain ⟨s,t,_,_,_,_,p⟩ := inverseWitness _ hg
    let S : Part.{u,v} C := ⟨_,sizedRange (SSet.yonedaEquiv.symm s)⟩
    let T : Part.{u,v} C := ⟨_,sizedRange (SSet.yonedaEquiv.symm t)⟩
    refine ⟨⟨_,unionSmall S T⟩,fun B l h _ => p B h ?_ ?_⟩
    · apply (le_sup_left.trans l : S.val ≤ B) _
      exact ⟨stdSimplex.objEquiv.symm (𝟙 _),SSet.yonedaEquiv.apply_symm_apply _⟩
    · apply (le_sup_right.trans l : T.val ≤ B) _
      exact ⟨stdSimplex.objEquiv.symm (𝟙 _),SSet.yonedaEquiv.apply_symm_apply _⟩
  exact ⟨⟨_,sizedRange f⟩,fun _ _ _ h => False.elim (hg h)⟩

inductive Test where
  | horn (n : ℕ) (i : Fin (n+3)) (l : 0 < i) (r : i < Fin.last (n+2))
  | edge
  | simplex (n : ℕ)

def shape : Test → SSet.{u}
  | .horn n i _ _ => Λ[n+2,i]
  | .edge => Δ[1]
  | .simplex n => Δ[n]

instance (j : Test) : (shape.{u} j).Finite := by cases j <;> unfold shape <;> infer_instance

def closeAt [C.Quasicategory] (w : C ⟶ Arr C) :
    ∀ j : Test, (shape j ⟶ C) → Part.{u,v} C
  | .horn _ _ l r, f => ⟨_,sizedRange (Quasicategory.hornFilling' f l r).choose⟩
  | .edge, f => (keepInverse.{u,v} f).choose
  | .simplex _, f => ⟨_,sizedRange (uncurry (f ≫ w))⟩

def Stable [C.Quasicategory] (w : C ⟶ Arr C) (B : Part.{u,v} C) : Prop :=
  ∀ j (f : shape j ⟶ C), Subcomplex.range f ≤ B.val → (closeAt.{u,v} w j f).val ≤ B.val

lemma Stable.quasi [C.Quasicategory] {w : C ⟶ Arr C} {B : Part.{u,v} C}
    (h : Stable w B) : B.val.toSSet.Quasicategory where
  hornFilling' n i f l r := by
    have hf : Subcomplex.range (f ≫ B.val.ι) ≤ B.val := by
      rintro m _ ⟨x,rfl⟩
      exact (f.app _ x).property
    have k := h (.horn n i l r) _ hf
    have q := Quasicategory.hornFilling' (f ≫ B.val.ι) l r
    refine ⟨Subcomplex.lift q.choose k,(cancel_mono B.val.ι).mp ?_⟩
    exact q.choose_spec

lemma Stable.good [C.Quasicategory] {w : C ⟶ Arr C} {B : Part.{u,v} C}
    (h : Stable w B) : GoodIn B.val := by
  intro a
  let f := SSet.yonedaEquiv.symm a ≫ B.val.ι
  have hf : Subcomplex.range f ≤ B.val := by
    rintro m _ ⟨x,rfl⟩
    exact ((SSet.yonedaEquiv.symm a).app _ x).property
  have e : SSet.yonedaEquiv f = a.val := by
    rw [show f = _ from rfl,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]; rfl
  have p := (keepInverse.{u,v} f).choose_spec B.val (h .edge f hf)
  rw [e] at p
  exact p a.property

lemma Stable.closed [C.Quasicategory] {w : C ⟶ Arr C} {B : Part.{u,v} C}
    (h : Stable w B) : Subcomplex.range (uncurry (B.val.ι ≫ w)) ≤ B.val := by
  rintro m _ ⟨⟨x,y⟩,rfl⟩
  let f := SSet.yonedaEquiv.symm y
  have hf : Subcomplex.range (f ≫ B.val.ι) ≤ B.val := by
    rintro k _ ⟨z,rfl⟩
    exact (f.app _ z).property
  have k : Subcomplex.range (uncurry ((f ≫ B.val.ι) ≫ w)) ≤ B.val :=
    h (.simplex m.unop.len) _ hf
  rw [Category.assoc,uncurry_natural_left] at k
  apply k _
  refine ⟨(x,stdSimplex.objEquiv.symm (𝟙 _)),?_⟩
  change (uncurry (B.val.ι ≫ w)).app m (x,SSet.yonedaEquiv f) = _
  rw [show SSet.yonedaEquiv f = y from Equiv.apply_symm_apply _ _]

lemma restrictFamily [C.Quasicategory] (B : C.Subcomplex) [B.toSSet.Quasicategory]
    (good : GoodIn B) {f g : T ⟶ B.toSSet} (w : T ⟶ Arr C)
    (s : w ≫ src C = f ≫ B.ι) (t : w ≫ tgt C = g ≫ B.ι)
    (hw : Transfer.IsEquivEdge w) (le : Subcomplex.range (uncurry w) ≤ B) :
    NaturallyEquivalent f g := by
  let z := curry (Subcomplex.lift _ le)
  have hz : z ≫ act B.ι = w := by
    apply uncurry_injective
    rw [act,uncurry_natural_right]
    unfold z
    rw [uncurry_curry,Subcomplex.lift_ι]
  apply natOfFamily z
  · apply (cancel_mono B.ι).mp
    rw [src,← ev,hz]
    exact s
  · apply (cancel_mono B.ι).mp
    rw [tgt,← ev,hz]
    exact t
  intro j
  apply good
  change Good (B.ι.app _ (readSimplex (SSet.const (z.app _ j))))
  rw [← readAct,const_comp,← ConcreteCategory.comp_apply,← NatTrans.comp_app,hz]
  exact (Transfer.goodFamily w).mp hw j

lemma Stable.equiv [C.Quasicategory] {w : C ⟶ Arr C} {B : Part.{u,v} C}
    (h : Stable w B) (s : w ≫ src C = 𝟙 C) (hw : Transfer.IsEquivEdge w)
    (l : Subcomplex.range (w ≫ tgt C) ≤ B.val) : CategoricalEquivalence B.val.ι := by
  have := h.quasi
  let r := Subcomplex.lift _ l
  have top : NaturallyEquivalent (𝟙 C) (r ≫ B.val.ι) :=
    natOfFamily w s rfl ((Transfer.goodFamily w).mp hw)
  refine ⟨r,?_,⟨top.some.symm⟩⟩
  have q : NaturallyEquivalent (𝟙 B.val.toSSet) (B.val.ι ≫ r) := by
    apply restrictFamily B.val h.good (B.val.ι ≫ w) _ _ _ h.closed
    · rw [Category.assoc,s,Category.comp_id,Category.id_comp]
    · rw [Category.assoc,Category.assoc]; rfl
    · unfold Transfer.IsEquivEdge
      rw [← pre_flip]
      exact good_map _ hw
  exact ⟨q.some.symm⟩

def Compressible (C : SSet.{u}) : Prop :=
  ∃ (D : Part.{u,v} C) (f : C ⟶ D.val.toSSet), NaturallyEquivalent (𝟙 C) (f ≫ D.val.ι)

lemma track [C.Quasicategory] (h : Compressible.{u,v} C) :
    ∃ (D : Part.{u,v} C) (w : C ⟶ Arr C), w ≫ src C = 𝟙 C ∧ Transfer.IsEquivEdge w ∧
      Subcomplex.range (w ≫ tgt C) ≤ D.val := by
  obtain ⟨D,f,⟨e⟩⟩ := h
  obtain ⟨a,ha⟩ : ∃ a : Edge (Named (𝟙 C)) (Named (f ≫ D.val.ι)), homMk a = e.hom :=
    representative e.hom
  obtain ⟨w,s,t,k⟩ := Transfer.decoded a
  refine ⟨D,w,s,?_,?_⟩
  · unfold Transfer.IsEquivEdge
    erw [k,good_iff a,ha]; infer_instance
  · rw [t]
    rintro m _ ⟨x,rfl⟩
    exact (f.app _ x).property

/-- The extra operations can include the action of every flag in a coherent
simplex. Their output is allowed to depend on the whole input simplex. -/
theorem smallSubcategories [∀ i, (X i).Quasicategory]
    (h : ∀ i, Compressible.{u,v} (X i)) (extra : ∀ i (n : ℕ),
      (Δ[n] ⟶ X i) → ∀ j, Part.{u,v} (X j)) :
    ∃ B : ∀ i, Part.{u,v} (X i),
      (∀ i, (B i).val.toSSet.Quasicategory ∧ GoodIn (B i).val ∧
        CategoricalEquivalence (B i).val.ι) ∧
      ∀ i n (f : Δ[n] ⟶ X i), Subcomplex.range f ≤ (B i).val →
        ∀ j, (extra i n f j).val ≤ (B j).val := by
  classical
  choose D w s hw l using fun i => track (h i)
  let other (i : I) : ∀ a : Test, (shape a ⟶ X i) → ∀ j, Part.{u,v} (X j)
    | .simplex n, f => extra i n f
    | _, _ => D
  let own (i : I) (a : Test) (f : shape a ⟶ X i) (j : I) : Part.{u,v} (X j) :=
    if e : i = j then e ▸ closeAt.{u,v} (w i) a f else D j
  let op (z : I × Test) (f : shape z.2 ⟶ X z.1) (j : I) : Part.{u,v} (X j) :=
    ⟨_,unionSmall (own z.1 z.2 f j) (other z.1 z.2 f j)⟩
  obtain ⟨B,inc,cl⟩ := simultaneous D Prod.fst (fun z : I × Test => shape z.2) op
  have st (i : I) : Stable (w i) (B i) := by
    intro a f r
    have b : (own i a f i).val ≤ (B i).val := le_sup_left.trans (cl (i,a) f r i)
    simpa only [own,dite_eq_left rfl] using b
  exact ⟨B,fun i => ⟨(st i).quasi,(st i).good,(st i).equiv (s i) (hw i)
    ((l i).trans (inc i))⟩,fun i n f r j =>
      le_sup_right.trans (cl (i,.simplex n) f r j)⟩

open MotYonedaFree

lemma fullGood [C.Quasicategory] (P : Vertex C → Prop) : GoodIn (fullPart C P) := by
  intro a h
  obtain ⟨s,t,s2,s1,t0,t1,k⟩ := inverseWitness a.val h
  let B := fullPart C P
  have mem (z : C _⦋2⦌) (i : Fin 3) (hi : i ≠ 1)
      (l : C.δ i z ∈ B.obj _) (r : C.δ 1 z ∈ B.obj _) : z ∈ B.obj _ := by
    intro b
    have d : ∀ (j : Fin 3), j ≠ 1 → ∀ f : ⦋0⦌ ⟶ ⦋2⦌,
        ∃ g : ⦋0⦌ ⟶ ⦋1⦌, f = g ≫ SimplexCategory.δ j ∨ f = g ≫ SimplexCategory.δ 1 := by
      intro j hj f
      obtain ⟨k,rfl⟩ := SimplexCategory.exists_eq_const_of_zero f
      have aux : ∀ (a : Fin 3), a ≠ 1 → ∀ b : Fin 3, ∃ c : Fin 2,
          b = (SimplexCategory.δ a).toOrderHom c ∨
          b = (SimplexCategory.δ (1 : Fin 3)).toOrderHom c := by decide
      obtain ⟨c,hc⟩ := aux j hj k
      refine ⟨SimplexCategory.const _ _ c,?_⟩
      rw [SimplexCategory.const_comp,SimplexCategory.const_comp]
      exact hc.imp (congrArg _) (congrArg _)
    obtain ⟨g,e|e⟩ := d i hi b.unop
    · have q : b = (SimplexCategory.δ i).op ≫ g.op := congrArg Quiver.Hom.op e
      rw [q,Functor.map_comp_apply]
      exact l g.op
    · have q : b = (SimplexCategory.δ (1 : Fin 3)).op ≫ g.op := congrArg Quiver.Hom.op e
      rw [q,Functor.map_comp_apply]
      exact r g.op
  apply k B a.property
  · apply mem s 2 (by decide)
    · rw [s2]; exact a.property
    · rw [s1]; exact B.map _ (B.map _ a.property)
  · apply mem t 0 (by decide)
    · rw [t0]; exact a.property
    · rw [t1]; exact B.map _ (B.map _ a.property)

lemma holds {P : Vertex C → Prop} (x : Vertex (fullPart C P).toSSet) : P x.val := by
  have h := x.property (𝟙 _)
  rwa [C.map_id] at h

lemma lands {P : Vertex C → Prop} (f : T ⟶ C) (h : ∀ x : Vertex T, P (f.app _ x)) :
    Subcomplex.range f ≤ fullPart C P := by
  rintro m _ ⟨x,rfl⟩ a
  rw [← NatTrans.naturality_apply]
  exact h _

lemma fullQuasi [C.Quasicategory] (P : Vertex C → Prop) : (fullPart C P).toSSet.Quasicategory where
  hornFilling' n i f l r := by
    let B := fullPart C P
    obtain ⟨g,e⟩ := Quasicategory.hornFilling' (f ≫ B.ι) l r
    have h (x : Vertex Δ[n+2]) : P (g.app _ x) := by
      let y : Vertex (Λ[n+2,i] : SSet) := ⟨x,by rw [horn_obj_zero]; trivial⟩
      change P ((Λ[n+2,i].ι ≫ g).app _ y)
      rw [← e]
      exact holds (f.app _ y)
    exact ⟨Subcomplex.lift g (lands _ h),(cancel_mono B.ι).mp e⟩

lemma fullReflect [C.Quasicategory] (P : Vertex C → Prop)
    {f g : T ⟶ (fullPart C P).toSSet}
    (h : NaturallyEquivalent (f ≫ (fullPart C P).ι) (g ≫ (fullPart C P).ι)) :
    NaturallyEquivalent f g := by
  have := fullQuasi P
  obtain ⟨a,ha⟩ := representative h.some.hom
  obtain ⟨w,s,t,k⟩ := Transfer.decoded a
  apply restrictFamily _ (fullGood P) w s t
  · unfold Transfer.IsEquivEdge
    erw [k,good_iff a,ha]; exact h.some.isIso_hom
  apply lands
  rintro ⟨x,y⟩
  obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  have eq : (MappingCore.atEnd i T).app _ y = (stdSimplex.obj₀Equiv.symm i,y) := by
    refine Prod.ext ?_ rfl
    change (SSet.const (X := T) (stdSimplex.const 1 i _)).app _ y = _
    rw [constVertex]; rfl
  rw [← eq,← ConcreteCategory.comp_apply,← NatTrans.comp_app,end_uncurry]
  fin_cases i
  · erw [show w ≫ evalAt C 1 0 = _ from s]; exact holds (f.app _ y)
  · erw [show w ≫ evalAt C 1 1 = _ from t]; exact holds (g.app _ y)

lemma compactCompression {C : SSet.{u+1}} [C.Quasicategory] (h : CompactSmash.EssentiallySmallCompacts.{u} C) :
    Compressible.{u+1,u} (Extension.compacts C).toSSet := by
  obtain ⟨⟨G,sm,k,r⟩,loc⟩ := h
  let U := Extension.compacts C
  obtain ⟨D,g,d,e,hg⟩ := compress U.ι G sm (fun x a y b => loc x (k x a) y (k y b))
    (fun x => r x.val (holds x))
  let f : U.toSSet ⟶ U.toSSet := Subcomplex.lift (g ≫ D.ι) (lands _ fun x => k _ (hg x))
  have sf : Sized.{u+1,u} (Subcomplex.range f) := by
    intro m
    have := d m
    let j : (Subcomplex.range f).obj m → D.obj m := fun x => ⟨x.val.val,by
      obtain ⟨y,hy⟩ := x.property
      rw [← hy]
      exact (g.app _ y).property⟩
    exact small_of_injective (f := j) fun x y a => Subtype.ext (Subtype.ext (congrArg (fun z : D.obj m => z.val) a))
  refine ⟨⟨_,sf⟩,Subcomplex.toRange f,?_⟩
  change NaturallyEquivalent (𝟙 U.toSSet) f
  apply fullReflect
  rw [Category.id_comp]
  exact e

variable {A B : SSet.{u}}

lemma sameMap (p : A ⟶ B) {x y : Vertex A} (h : Inverse.Same x y) :
    Inverse.Same (p.app _ x) (p.app _ y) :=
  ⟨(mapHomotopyCategory p).mapIso h.some⟩

lemma natPre (p : A ⟶ B) {f g : B ⟶ C} (h : NaturallyEquivalent f g) :
    NaturallyEquivalent (p ≫ f) (p ≫ g) := by
  have l (a : B ⟶ C) : ((pre p).app C).app _ (Named a) = Named (p ≫ a) := by
    have eq : name a ≫ (pre p).app C = name (p ≫ a) := by
      apply uncurry_injective
      rw [uncurry_pre_app,name,name,uncurry_curry,uncurry_curry]
      rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app eq (op ⦋0⦌)) PUnit.unit
  have t := sameMap ((pre p).app C) (x := Named f) (y := Named g) h
  rw [l,l] at t
  exact t

lemma natPost {f g : A ⟶ B} (h : NaturallyEquivalent f g) (p : B ⟶ C) :
    NaturallyEquivalent (f ≫ p) (g ≫ p) := by
  unfold NaturallyEquivalent
  rw [← Transfer.postNamed,← Transfer.postNamed]
  exact ⟨(mapHomotopyCategory ((ihom A).map p)).mapIso h.some⟩

lemma ofFactor (f : C ⟶ A) (g : A ⟶ C) (sm : ∀ m, Small.{v} (A.obj m))
    (h : NaturallyEquivalent (𝟙 C) (f ≫ g)) : Compressible.{u,v} C := by
  have hg : Sized.{u,v} (Subcomplex.range g) := by
    intro m
    rw [Subfunctor.range_obj]
    infer_instance
  exact ⟨⟨_,hg⟩,f ≫ Subcomplex.toRange g,h⟩

lemma ofEquiv {p : C ⟶ A} (hp : CategoricalEquivalence p) (ha : Compressible.{u,v} A) :
    Compressible.{u,v} C := by
  obtain ⟨D,f,h⟩ := ha
  obtain ⟨q,l,_⟩ := hp
  apply ofFactor (p ≫ f) (D.val.ι ≫ q) D.property
  have t := natPost (natPre p h) q
  rw [Category.comp_id,← Category.assoc,Category.assoc (p ≫ f)] at t
  exact ⟨l.some.symm ≪≫ t.some⟩

def powMap (f : C ⟶ A) (n : ℕ) : power C n ⟶ power A n where
  app m := ↾fun x i => f.app m (x i)
  naturality := by
    intro m k a
    ext x; funext i
    exact NatTrans.naturality_apply f a (x i)

def powParam (f : C ⊗ T ⟶ A) (n : ℕ) : power C n ⊗ T ⟶ power A n where
  app m := ↾fun x i => f.app m (x.1 i,x.2)
  naturality := by
    intro m k a
    ext x; funext i
    exact NatTrans.naturality_apply f a (show (C ⊗ T).obj m from (x.1 i,x.2))

lemma powerNat {f g : C ⟶ C} (h : NaturallyEquivalent f g) (n : ℕ) :
    NaturallyEquivalent (powMap f n) (powMap g n) := by
  let m := curry (powParam (uncurry (𝟙 (Mapping C C))) n)
  have eq (b : C ⟶ C) : m.app _ (Named b) = Named (powMap b n) := by
    have e : name b ≫ m = name (powMap b n) := by
      apply uncurry_injective
      unfold m
      rw [uncurry_natural_left,uncurry_curry]
      have k := uncurry_natural_left (name b) (𝟙 (Mapping C C))
      rw [Category.comp_id] at k
      conv_rhs => rw [name,uncurry_curry]
      ext j x
      funext i
      have q := ConcreteCategory.congr_hom (NatTrans.congr_app k j) (show (C ⊗ 𝟙_ SSet).obj j from (x.1 i,x.2))
      rw [name,uncurry_curry] at q
      exact q.symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) PUnit.unit
  have t := sameMap m (x := Named f) (y := Named g) h
  rw [eq,eq] at t
  exact t

lemma powerCompression (h : Compressible.{u,v} C) (n : ℕ) :
    Compressible.{u,v} (power C n) := by
  obtain ⟨D,f,hf⟩ := h
  apply ofFactor (powMap f n) (powMap D.val.ι n)
  · intro j
    have := D.property j
    change Small.{v} (Fin n → D.val.obj j)
    infer_instance
  change NaturallyEquivalent (powMap (𝟙 C) n) (powMap (f ≫ D.val.ι) n)
  exact powerNat hf n

lemma aritySmall (n : SimplexCategory) :
    Small.{v} ((nerve PointedArity.{u+1}).obj (op n)) := by
  let L := Fin (n.len+1)
  have : Small.{v} PointedArity.{u+1} :=
    small_of_injective (f := PointedArity.size) (by rintro ⟨i⟩ ⟨j⟩ rfl; rfl)
  let Data := Σ p : L → PointedArity.{u+1}, ∀ i j : L, (i ⟶ j) → (p i ⟶ p j)
  have : Small.{v} Data := by unfold Data; infer_instance
  change Small.{v} (L ⥤ PointedArity.{u+1})
  apply small_of_injective (f := fun a : L ⥤ PointedArity.{u+1} =>
    (⟨a.obj,@a.map⟩ : Data))
  rintro ⟨a,b,_,_⟩ ⟨c,d,_,_⟩ e
  cases e
  rfl

abbrev Inputs (n : SimplexCategory) := (nerve PointedArity.{u+1}).obj (op n)

lemma arityEq (F : MonoidalDiagram.{u}) {n : SimplexCategory} (x : Inputs n)
    (i : Index n) : ((F.app _ x).ob i).val = value F (x.obj i).size := by
  have h := NatTrans.naturality_apply F (SimplexCategory.const ⦋0⦌ n i).op x
  have e : (nerve PointedArity).map (SimplexCategory.const ⦋0⦌ n i).op x =
      nerveEquiv.symm (x.obj i) := nerveEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)
  rw [e] at h
  exact congrArg underlying h.symm

structure Operation (a b : ℕ) where
  n : SimplexCategory
  x : Inputs.{u} n
  i : Index n
  j : Index n
  srcEq : (x.obj i).size = a
  tgtEq : (x.obj j).size = b
  m : SimplexCategory
  s : Flag n m
  adm : Admissible i j s

lemma operationsSmall (a b : ℕ) : Small.{v} (Operation.{u} a b) := by
  have := aritySmall.{u,v}
  let Code := Σ n : SimplexCategory, Inputs.{u} n × Index n × Index n ×
    (Σ m : SimplexCategory, Flag n m)
  have : Small.{v} Code := by unfold Code Mot.Flag; infer_instance
  apply small_of_injective (f := fun r : Operation.{u} a b => (⟨r.n,r.x,r.i,r.j,r.m,r.s⟩ : Code))
  rintro ⟨_,_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_,_⟩ e
  cases e
  rfl

variable {a b : ℕ}
def Operation.family (r : Operation.{u} a b) (F : MonoidalDiagram.{u}) :
    Family r.m (value F a) (value F b) :=
  let s := (arityEq F r.x r.i).trans (congrArg (value F) r.srcEq)
  let t := (arityEq F r.x r.j).trans (congrArg (value F) r.tgtEq)
  (_ ◁ eqToHom s.symm) ≫ (F.app _ r.x).act r.i r.j _ r.s r.adm ≫ eqToHom t

def outputs (F : MonoidalDiagram.{u}) (a n : ℕ) (f : Δ[n] ⟶ value F a) (b : ℕ) :
    Part.{u,v} (value F b) :=
  ⟨⨆ r : Operation.{u} a b, Subcomplex.range ((_ ◁ f) ≫ r.family F),by
    have := operationsSmall.{u,v} a b
    apply sizedSup
    intro r
    exact sizedRange _⟩

structure System (F : MonoidalDiagram.{u}) where
  B : ∀ i, Part.{u,v} (value F i)
  quasi : ∀ i, (B i).val.toSSet.Quasicategory
  good : ∀ i, GoodIn (B i).val
  equiv : ∀ i, CategoricalEquivalence (B i).val.ι
  closed : ∀ {a b} (r : Operation a b),
    Subcomplex.range ((_ ◁ (B a).val.ι) ≫ r.family F) ≤ (B b).val

set_option maxHeartbeats 600000 in
theorem system (F : SymmetricMonoidal.{u}) (h : Compressible.{u,v} (value F.val 1)) :
    Nonempty (System.{u,v} F.val) := by
  have : ∀ i, (value F.val i).Quasicategory :=
    fun i => ((F.val.app (op ⦋0⦌) (nerveEquiv.symm (⟨i⟩ : PointedArity.{u+1}))).ob 0).property
  obtain ⟨B,p,q⟩ := smallSubcategories (X := value F.val)
    (fun i => ofEquiv (F.property i) (powerCompression h i)) (outputs.{u,v} F.val)
  refine ⟨B,fun i => (p i).1,fun i => (p i).2.1,fun i => (p i).2.2,?_⟩
  intro a b r
  rintro m _ ⟨⟨x,y⟩,rfl⟩
  let f := SSet.yonedaEquiv.symm y ≫ (B a).val.ι
  have hf : Subcomplex.range f ≤ (B a).val := by
    rintro k _ ⟨z,rfl⟩
    exact ((SSet.yonedaEquiv.symm y).app _ z).property
  have k : Subcomplex.range ((_ ◁ f) ≫ r.family F.val) ≤ (B b).val :=
    (le_iSup (fun r : Operation a b => Subcomplex.range ((_ ◁ f) ≫ r.family F.val)) r).trans
      (q a m.unop.len f hf b)
  apply k _
  refine ⟨(x,stdSimplex.objEquiv.symm (𝟙 _)),?_⟩
  change (r.family F.val).app m (x,SSet.yonedaEquiv f) = _
  unfold f
  rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
  rfl

theorem compactSystem {C : SSet.{u+1}} [C.Quasicategory]
    (h : CompactSmash.EssentiallySmallCompacts.{u} C) (F : Extension.SM.{u})
    (b : Extension.base F ⟶ (Extension.compacts C).toSSet)
    (hb : CategoricalEquivalence b) : Nonempty (System.{u+1,u} F.val) :=
  system F (ofEquiv hb (compactCompression h))

end Closure
open Closure

lemma quasiOfLift {K : SSet.{u+1}} [K.Quasicategory] {A : SSet.{u}}
    (e : SSet.uliftFunctor.{u+1,u}.obj A ≅ K) : A.Quasicategory where
  hornFilling' n i f l r := by
    let q : (Λ[n+2,i] : SSet.{u+1}) ⟶ SSet.uliftFunctor.{u+1,u}.obj A :=
      { app m := ↾fun z => ⟨f.app m ⟨⟨z.val.down⟩,z.property⟩⟩
        naturality := by
          intro m k a
          ext z
          exact congrArg ULift.up (NatTrans.naturality_apply f a ⟨⟨z.val.down⟩,z.property⟩) }
    obtain ⟨g,h⟩ := Quasicategory.hornFilling' (q ≫ e.hom) l r
    let s := g ≫ e.inv
    have eq : Λ[n+2,i].ι ≫ s = q := by
      rw [show s = g ≫ e.inv from rfl,← Category.assoc,← h,Category.assoc,e.hom_inv_id,Category.comp_id]
    let p : Δ[n+2] ⟶ A :=
      { app m := ↾fun z => (s.app m ⟨z.down⟩).down
        naturality := by
          intro m k a
          ext z
          exact congrArg ULift.down (NatTrans.naturality_apply s a ⟨z.down⟩) }
    refine ⟨p,?_⟩
    ext m z
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app eq m)
      ⟨⟨z.val.down⟩,z.property⟩).symm

lemma quasiLift {A : SSet.{u}} [A.Quasicategory] :
    (SSet.uliftFunctor.{u+1,u}.obj A).Quasicategory := by
  let L := SSet.uliftFunctor.{u+1,u}.obj A
  show L.Quasicategory
  exact by
    constructor
    intro n i f l r
    let q : (Λ[n+2,i] : SSet.{u}) ⟶ A :=
      { app m := ↾fun z => (f.app m ⟨⟨z.val.down⟩,z.property⟩).down
        naturality := by
          intro m k a
          ext z
          exact congrArg ULift.down (NatTrans.naturality_apply f a ⟨⟨z.val.down⟩,z.property⟩) }
    obtain ⟨g,e⟩ := Quasicategory.hornFilling' q l r
    let p : Δ[n+2] ⟶ L :=
      { app m := ↾fun z => ULift.up (g.app m ⟨z.down⟩)
        naturality := by
          intro m k a
          ext z
          exact congrArg ULift.up (NatTrans.naturality_apply g a ⟨z.down⟩) }
    refine ⟨p,?_⟩
    ext m z
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app e m)
      (⟨⟨z.val.down⟩,z.property⟩ : (Λ[n+2,i] : SSet.{u}).obj m)
    exact congrArg ULift.up he

lemma goodDown {A : SSet.{u}} [A.Quasicategory] (x : A _⦋1⦌)
    (h : Good (C := SSet.uliftFunctor.{u+1,u}.obj A) (ULift.up x)) : Good x := by
  let L := SSet.uliftFunctor.{u+1,u}.obj A
  have : L.Quasicategory := quasiLift
  let e := Edge.mk' (X := L) (ULift.up x)
  have : IsIso (homMk e) := h
  obtain ⟨a,ha⟩ := representative (inv (homMk e))
  obtain ⟨t⟩ := triangle a e (.id _) (by erw [ha,IsIso.inv_hom_id,homMk_id])
  obtain ⟨s⟩ := triangle e a (.id _) (by erw [ha,IsIso.hom_inv_id,homMk_id])
  let b : Edge (A.δ 0 x) (A.δ 1 x) :=
    ⟨a.edge.down,congrArg ULift.down a.src_eq,congrArg ULift.down a.tgt_eq⟩
  let f := Edge.mk' x
  have p : f.CompStruct b (.id _) := .mk s.simplex.down
    (congrArg ULift.down s.d₂) (congrArg ULift.down s.d₀) (congrArg ULift.down s.d₁)
  have q : b.CompStruct f (.id _) := .mk t.simplex.down
    (congrArg ULift.down t.d₂) (congrArg ULift.down t.d₀) (congrArg ULift.down t.d₁)
  exact ⟨homMk b,(homMk_comp_homMk p).trans (homMk_id _),
    (homMk_comp_homMk q).trans (homMk_id _)⟩

namespace Rows
variable {F : MonoidalDiagram.{u+1}} (S : System.{u+1,u} F)
abbrev large (a : ℕ) := (S.B a).val.toSSet
theorem smallness (a : ℕ) : FunctorToTypes.Small.{u} (large S a) := (S.B a).property
def row (a : ℕ) : SSet.{u} :=
  letI := smallness S a
  FunctorToTypes.shrink.{u} (large S a)

def iso (a : ℕ) : SSet.uliftFunctor.{u+1,u}.obj (row S a) ≅ large S a :=
  MotMappingExistence.shrinkIso (smallness S a)
instance rowQuasi (a : ℕ) : (row S a).Quasicategory := by
  have : (large S a).Quasicategory := S.quasi a
  exact quasiOfLift (iso S a)

def incl (a : ℕ) := (iso S a).hom ≫ (S.B a).val.ι

def put (a : ℕ) {m : SimplexCategoryᵒᵖ} (x : (row S a).obj m) : (value F a).obj m :=
  (incl S a).app m (ULift.up x)

lemma putInj (a : ℕ) (m : SimplexCategoryᵒᵖ) : Function.Injective (put S a (m := m)) := by
  intro x y h
  have k : (iso S a).hom.app m (ULift.up x) = (iso S a).hom.app m (ULift.up y) :=
    Subtype.ext h
  exact congrArg ULift.down (((iso S a).app m).toEquiv.injective k)

lemma putNat (a : ℕ) {m l : SimplexCategoryᵒᵖ} (f : m ⟶ l) (x : (row S a).obj m) :
    put S a ((row S a).map f x) = (value F a).map f (put S a x) :=
  by
    have e := NatTrans.naturality_apply (incl S a) f (show (SSet.uliftFunctor.{u+1,u}.obj (row S a)).obj m from ULift.up x)
    exact e

lemma putGood (a : ℕ) (x : (row S a) _⦋1⦌) (h : Good (put S a x)) : Good x := by
  have p := S.good a ((iso S a).hom.app _ (ULift.up x)) h
  have q := good_map (iso S a).inv p
  have e := ((iso S a).app (op ⦋1⦌)).toEquiv.symm_apply_apply (ULift.up x)
  change Good (((iso S a).app (op ⦋1⦌)).toEquiv.symm (((iso S a).app (op ⦋1⦌)).toEquiv (ULift.up x))) at q
  rw [e] at q
  exact goodDown x q

variable {a b : ℕ}

def restrictOp (r : Operation.{u+1} a b) : Family r.m (row S a) (row S b) where
  app k := ↾fun z =>
    ((iso S b).inv.app k
      ((Subcomplex.lift _ (S.closed r)).app k (⟨z.1.down⟩,(iso S a).hom.app k (ULift.up z.2)))).down
  naturality := by
    intro k l p
    ext z
    let t : (SSet.stdSimplex.obj r.m ⊗ large S a).obj k :=
      (⟨z.1.down⟩,(iso S a).hom.app k (ULift.up z.2))
    have e := NatTrans.naturality_apply (Subcomplex.lift _ (S.closed r) ≫ (iso S b).inv) p t
    have h := NatTrans.naturality_apply (iso S a).hom p (show (SSet.uliftFunctor.{u+1,u}.obj (row S a)).obj k from ULift.up z.2)
    change (iso S a).hom.app l (ULift.up ((row S a).map p z.2)) = _ at h
    have eq : (SSet.stdSimplex.obj r.m ⊗ large S a).map p t =
        (⟨((SSet.stdSimplex.obj r.m : SSet.{u}).map p z.1).down⟩,
          (iso S a).hom.app l (ULift.up ((row S a).map p z.2))) := Prod.ext rfl h.symm
    rw [eq] at e
    exact congrArg ULift.down e

lemma putOp (r : Operation.{u+1} a b) (k : SimplexCategoryᵒᵖ)
    (z : (SSet.stdSimplex.obj r.m : SSet.{u}).obj k) (x : (row S a).obj k) :
    put S b ((restrictOp S r).app k (z,x)) =
      (r.family F).app k (⟨z.down⟩,put S a x) := by
  let t : (SSet.stdSimplex.obj r.m ⊗ large S a).obj k :=
    (⟨z.down⟩,(iso S a).hom.app k (ULift.up x))
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (iso S b).inv_hom_id k)
    ((Subcomplex.lift _ (S.closed r)).app k t)
  exact congrArg (fun y : (large S b).obj k => y.val) h

variable {n m l : SimplexCategory}

def align {X Y U V : SSet.{u}} (p : X = U) (q : Y = V) (f : Family m X Y) :
    Family m U V := (_ ◁ eqToHom p.symm) ≫ f ≫ eqToHom q

lemma alignCore {X Y U V : SSet.{u}} (p : X = U) (q : Y = V) (f : Family m X Y)
    (h : CoreFamily f) : CoreFamily (align p q f) := by
  subst U V
  exact h

lemma alignNat {X Y U V : SSet.{u}} (p : X = U) (q : Y = V) (f : Family m X Y)
    (g : Family l X Y) (a : l ⟶ m) (h : g = (stdSimplex.map a ▷ _) ≫ f) :
    align p q g = (stdSimplex.map a ▷ _) ≫ align p q f := by
  subst U V
  exact h

lemma alignUnit {X U : SSet.{u}} (p : X = U) (f : Family m X X)
    (h : ∀ x, run f x = x) : ∀ x, run (align p p f) x = x := by
  subst U
  exact h

lemma alignComp {X Y Z U V W : SSet.{u}} (p : X = U) (q : Y = V) (d : Z = W)
    (f : Family m X Y) (g : Family m Y Z) (k : Family m X Z)
    (h : ∀ x, run k x = run g (run f x)) :
    ∀ x, run (align p d k) x = run (align q d g) (run (align p q f) x) := by
  subst U V W
  exact h

def operation (x : Inputs.{u+1} n) (i j : Index n) (m : SimplexCategory)
    (s : Mot.Flag n m) (h : Admissible i j s) :
    Operation.{u+1} (x.obj i).size (x.obj j).size := ⟨n,x,i,j,rfl,rfl,m,s,h⟩

lemma putRun (r : Operation.{u+1} a b) (x : (row S a).obj (op r.m)) :
    put S b (run (restrictOp S r) x) = run (r.family F) (put S a x) :=
  putOp S r _ _ _

abbrev Smp (n : SimplexCategory) := CoherentSimplex SSet.Quasicategory.{u} true n

set_option maxHeartbeats 650000 in
def cell (x : Inputs.{u+1} n) : Smp.{u} n where
  ob i := ⟨row S (x.obj i).size,inferInstance⟩
  act i j m s h := restrictOp S (operation x i j m s h)
  inv i j m s h _ e z := by
    let r := operation x i j m s h
    have hc : CoreFamily (r.family F) :=
      alignCore (arityEq F x i) (arityEq F x j) _ ((F.app _ x).inv i j m s h rfl)
    apply putGood S (x.obj j).size
    erw [putOp,show put S (x.obj i).size ((row S (x.obj i).size).σ 0 z) =
      (value F (x.obj i).size).σ 0 (put S _ z) from putNat S _ _ z]
    exact hc e (put S _ z)
  natural i j m s h l a k := by
    have eq := alignNat (arityEq F x i) (arityEq F x j) _ _ a
      ((F.app _ x).natural i j m s h l a k)
    apply NatTrans.ext
    funext p
    ext z
    apply putInj S (x.obj j).size p
    obtain ⟨z,y⟩ := z
    erw [putOp,NatTrans.comp_app,ConcreteCategory.comp_apply]
    change _ = put S _ ((restrictOp S (operation x i j m s h)).app p
      ((stdSimplex.map a).app _ z,y))
    erw [putOp]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app eq p) (show (stdSimplex.obj l ⊗ value F (x.obj i).size).obj p from (⟨z.down⟩,put S _ y))
  unit i m s h e y := by
    apply putInj S (x.obj i).size _
    erw [putRun]
    exact alignUnit (arityEq F x i) _ ((F.app _ x).unit i m s h e) _
  comp i j k m s t r h g d e y := by
    apply putInj S (x.obj k).size _
    erw [putRun,putRun,putRun]
    exact alignComp (arityEq F x i) (arityEq F x j) (arityEq F x k) _ _ _
      ((F.app _ x).comp i j k m s t r h g d e) _

lemma alignedEq {X Y : Smp.{u} n} (e : X = Y) {U V : SSet.{u}}
    (i j : Index n) (s : Mot.Flag n m) (h : Admissible i j s)
    (p : (X.ob i).val = U) (q : (X.ob j).val = V)
    (p' : (Y.ob i).val = U) (q' : (Y.ob j).val = V) :
    align p q (X.act i j m s h) = align p' q' (Y.act i j m s h) := by subst Y; rfl

lemma uniqueRestriction {a b : ℕ}
    (f g : Family m (row S a) (row S b)) (p q : Family m (value F a) (value F b))
    (e : p = q)
    (hf : ∀ k (z : (stdSimplex.obj m : SSet.{u}).obj k) (x : (row S a).obj k),
      put S b (f.app k (z,x)) = p.app k (⟨z.down⟩,put S a x))
    (hg : ∀ k (z : (stdSimplex.obj m : SSet.{u}).obj k) (x : (row S a).obj k),
      put S b (g.app k (z,x)) = q.app k (⟨z.down⟩,put S a x)) : f = g := by
  subst q
  apply NatTrans.ext
  funext k
  ext w
  exact putInj S b k ((hf k w.1 w.2).trans (hg k w.1 w.2).symm)

set_option maxHeartbeats 550000 in
lemma actNat (x : Inputs.{u+1} n) (a : l ⟶ n)
    (i j : Index l) (s : Mot.Flag l m) (h : Admissible i j s) :
    restrictOp S (operation ((nerve PointedArity).map a.op x) i j m s h) =
      restrictOp S (operation x (a.toOrderHom i) (a.toOrderHom j) m
        (imageFlag a s) (admissible_image a h)) := by
  let y : Inputs.{u+1} l := (nerve PointedArity).map a.op x
  let r := operation y i j m s h
  let t := operation x (a.toOrderHom i) (a.toOrderHom j) m (imageFlag a s)
    (admissible_image a h)
  have en : F.app (op l) y = CoherentSimplex.restrict a (F.app (op n) x) :=
    NatTrans.naturality_apply F a.op x
  have e := alignedEq en (U := value F (y.obj i).size) (V := value F (y.obj j).size)
    i j s h (arityEq F y i) (arityEq F y j)
    (arityEq F x (a.toOrderHom i)) (arityEq F x (a.toOrderHom j))
  exact uniqueRestriction S (m := m) (a := (y.obj i).size) (b := (y.obj j).size)
    (restrictOp S r) (restrictOp S t) (r.family F) (t.family F) e (putOp S r) (putOp S t)

set_option maxHeartbeats 600000 in
lemma cellNat (x : Inputs.{u+1} n) (a : l ⟶ n) :
    cell S ((nerve PointedArity).map a.op x) = (cell S x).restrict a := by
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext i j m s h
  exact actNat S x a i j s h

def diagram : MonoidalDiagram.{u} where
  app m := ↾fun x => cell S (x ⋙ Inverse.changeArity)
  naturality := by
    intro m l a
    ext x
    exact cellNat S (x ⋙ Inverse.changeArity) a.unop

end Rows

namespace EquivTools
open MotMappingExistence
variable {A B D : SSet.{u}}
lemma compose {f : A ⟶ B} {g : B ⟶ D} (hf : CategoricalEquivalence f)
    (hg : CategoricalEquivalence g) : CategoricalEquivalence (f ≫ g) := by
  obtain ⟨p,l,r⟩ := hf
  obtain ⟨q,h,k⟩ := hg
  refine ⟨q ≫ p,?_,?_⟩
  · have t := natPost (natPre f h) p
    rw [Category.comp_id,Category.assoc,Category.assoc] at t
    rw [Category.assoc]
    exact ⟨t.some ≪≫ l.some⟩
  · have t := natPost (natPre q r) g
    rw [Category.comp_id,Category.assoc,Category.assoc] at t
    rw [Category.assoc]
    exact ⟨t.some ≪≫ k.some⟩

lemma isoEq (e : A ≅ B) : CategoricalEquivalence e.hom := by
  exact ⟨e.inv,by rw [e.hom_inv_id]; exact ⟨Iso.refl _⟩,
    by rw [e.inv_hom_id]; exact ⟨Iso.refl _⟩⟩

lemma cancelRight {f : A ⟶ B} {g : B ⟶ D} (h : CategoricalEquivalence (f ≫ g))
    (hg : CategoricalEquivalence g) : CategoricalEquivalence f := by
  obtain ⟨r,l,k⟩ := hg
  obtain ⟨p,hp,q⟩ := h
  refine ⟨g ≫ p,by rwa [← Category.assoc],?_⟩
  have t := natPost (natPre (g ≫ p ≫ f) l) (𝟙 B)
  simp only [Category.comp_id,Category.assoc] at t
  have v := natPost (natPre g q) r
  simp only [Category.comp_id,Category.assoc] at v
  exact ⟨t.some.symm ≪≫ v.some ≪≫ l.some⟩

abbrev liftS := SSet.uliftFunctor.{u+1,u}

def lowerFamily (w : Δ[1] ⊗ liftS.obj A ⟶ liftS.obj B) : Δ[1] ⊗ A ⟶ B where
  app m := ↾fun x => (w.app m (⟨x.1.down⟩,ULift.up x.2)).down
  naturality := by
    intro m l a
    ext x
    have e := NatTrans.naturality_apply w a
      (show (Δ[1] ⊗ liftS.obj A).obj m from (⟨x.1.down⟩,ULift.up x.2))
    exact congrArg ULift.down e

lemma readAt (w : A ⟶ Arr B) (x : Vertex A) :
    readSimplex (SSet.const (w.app _ x)) =
      (uncurry w).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _), A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) := by
  rw [readSimplex,← const_comp,uncurry_natural_left]
  rfl

open MotMappingExistence.Crossing.Coend

lemma lowerNat [B.Quasicategory] [ (liftS.obj B).Quasicategory ]
    {f g : liftS.obj A ⟶ liftS.obj B} (h : NaturallyEquivalent f g) :
    NaturallyEquivalent (lowerMap f) (lowerMap g) := by
  obtain ⟨a,ha⟩ : ∃ a : Edge (Named f) (Named g), homMk a = h.some.hom :=
    representative h.some.hom
  obtain ⟨w,s,t,k⟩ := Transfer.decoded a
  have hw : Transfer.IsEquivEdge w := by
    unfold Transfer.IsEquivEdge
    rw [k,good_iff,ha]; infer_instance
  let z := curry (lowerFamily (uncurry w))
  have ends (i : Fin 2) : z ≫ evalAt B 1 i = lowerMap (w ≫ evalAt _ 1 i) := by
    rw [← end_uncurry,← end_uncurry]
    unfold z
    rw [uncurry_curry]
    rfl
  apply natOfFamily z
  · rw [src,ends,← src,s]
  · rw [tgt,ends,← tgt,t]
  intro x
  have p := (Transfer.goodFamily w).mp hw (ULift.up x)
  unfold Transfer.Eligible at p ⊢
  erw [readAt] at p ⊢
  unfold z
  rw [uncurry_curry]
  exact goodDown _ p

lemma lowerEq [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B)
    (h : CategoricalEquivalence (liftS.map f)) : CategoricalEquivalence f := by
  have : (liftS.obj A).Quasicategory := quasiLift
  have : (liftS.obj B).Quasicategory := quasiLift
  obtain ⟨g,r,l⟩ := h
  have r' := lowerNat r
  have l' := lowerNat l
  rw [show lowerMap (liftS.map f ≫ g) = f ≫ lowerMap g from rfl,
    show lowerMap (𝟙 (liftS.obj A)) = 𝟙 A from rfl] at r'
  rw [show lowerMap (g ≫ liftS.map f) = lowerMap g ≫ f from rfl,
    show lowerMap (𝟙 (liftS.obj B)) = 𝟙 B from rfl] at l'
  exact ⟨lowerMap g,r',l'⟩

lemma powerEq {f : A ⟶ B} (h : CategoricalEquivalence f) (n : ℕ) :
    CategoricalEquivalence (powMap f n) := by
  obtain ⟨g,l,r⟩ := h
  exact ⟨powMap g n,powerNat l n,powerNat r n⟩

def powerIso (A : SSet.{u}) (n : ℕ) : liftS.obj (power A n) ≅ power (liftS.obj A) n where
  hom := {app := fun _ => ↾fun x i => ULift.up (x.down i), naturality := by intros; rfl}
  inv := {app := fun _ => ↾fun x => ULift.up (fun i => (x i).down), naturality := by intros; rfl}
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma powerQuasi [A.Quasicategory] (n : ℕ) : (power A n).Quasicategory where
  hornFilling' m i f l r := by
    let proj (j : Fin n) : power A n ⟶ A := { app k := ↾fun x => x j, naturality := by intros; rfl }
    choose g e using fun j => Quasicategory.hornFilling' (f ≫ proj j) l r
    let p : Δ[m+2] ⟶ power A n :=
      { app k := ↾fun x j => (g j).app k x
        naturality := by
          intro k t a
          ext x; funext j
          exact NatTrans.naturality_apply (g j) a x }
    refine ⟨p,?_⟩
    ext k x; funext j
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e j) k) x

end EquivTools

namespace Rows
open EquivTools
variable {F : MonoidalDiagram.{u+1}} (S : System.{u+1,u} F)

lemma inclEq (n : ℕ) : CategoricalEquivalence (incl S n) :=
  compose (isoEq (iso S n)) (S.equiv n)

def inertOp (n : ℕ) (i : Fin n) : Operation.{u+1} n 1 :=
  operation (n := ⦋1⦌) (nerve.edgeMk (inert n i)).edge 0 1 ⦋0⦌ (fun _ => Set.univ) (by
    refine ⟨monotone_const,fun t => ⟨Set.mem_univ _,Set.mem_univ _,?_⟩⟩
    intro x _
    exact ⟨Fin.zero_le _,Fin.le_last _⟩)

set_option maxHeartbeats 500000 in
lemma proj (n : ℕ) (i : Fin n) (m : SimplexCategoryᵒᵖ) (x : (row S n).obj m) :
    put S 1 ((Mot.projection (diagram S) n i).app m x) =
      (Mot.projection F n i).app m (put S n x) := by
  let y : Inputs.{u+1} ⦋1⦌ :=
    (nerve.edgeMk (inert.{u+1} n i)).edge ⋙ Inverse.changeArity
  have hy : y = (nerve.edgeMk (inert.{u+2} n i)).edge :=
    ComposableArrows.ext₁ rfl rfl (by
      simp [y]
      change inert.{u+2} n i = 𝟙 _ ≫ inert n i ≫ 𝟙 _
      simp)
  let r : Operation.{u+1} n 1 := operation y 0 1 ⦋0⦌ (fun _ => Set.univ) (inertOp.{u} n i).adm
  have hr : r = inertOp n i := by
    have aux (y' : Inputs.{u+1} ⦋1⦌) (e : y' = (nerve.edgeMk (inert n i)).edge)
        (h : (y'.obj 0).size = n) (k : (y'.obj 1).size = 1) :
        (⟨⦋1⦌,y',0,1,h,k,⦋0⦌,fun _ => Set.univ,(inertOp.{u} n i).adm⟩ : Operation.{u+1} n 1) =
          inertOp n i := by subst y'; rfl
    exact aux y hy rfl rfl
  have q := putOp S r m ((SSet.const (X := row S n)
    (stdSimplex.const 0 0 _)).app m x) x
  have k : r.family F = (inertOp n i).family F := by
    have e : HEq (r.family F) ((inertOp n i).family F) := by
      exact (show ∀ t : Operation.{u+1} n 1, t = inertOp n i →
        HEq (t.family F) ((inertOp n i).family F) from fun t et => by subst t; rfl) r hr
    exact eq_of_heq e
  exact q.trans (ConcreteCategory.congr_hom (NatTrans.congr_app k m)
    (show (stdSimplex.obj ⦋0⦌ ⊗ value F n).obj m from
      (⟨((SSet.const (X := row S n) (stdSimplex.const 0 0 _)).app m x).down⟩,put S n x)))

lemma segal (h : ∀ n, CategoricalEquivalence (segalMap F n)) (n : ℕ) :
    CategoricalEquivalence (segalMap (diagram S) n) := by
  have : (value (diagram S) n).Quasicategory := rowQuasi S n
  have : (power (value (diagram S) 1) n).Quasicategory :=
    powerQuasi (A := row S 1) _
  apply lowerEq
  let j := (powerIso (row S 1) n).hom ≫ powMap (incl S 1) n
  have hj : CategoricalEquivalence j :=
    compose (isoEq _) (powerEq (inclEq S 1) n)
  apply cancelRight (g := j) _ hj
  have e : liftS.map (segalMap (diagram S) n) ≫ j = incl S n ≫ segalMap F n := by
    ext m y
    funext i
    exact proj S n i m y.down
  erw [e]
  exact compose (inclEq S n) (h n)

open MotYonedaFree.Transport
lemma fromName {A B : SSet.{u}} (f : A ⟶ B) : unname (Named f) = f := by
  rw [unname,constName,uncurry_natural_left,name,uncurry_curry]
  change (ρ_ A).inv ≫ (ρ_ A).hom ≫ f = _
  rw [Iso.inv_hom_id_assoc]

lemma object (h : ∀ n, CategoricalEquivalence (segalMap F n)) :
    ∃ A : Vertex Inverse.SM.{u}, unname A.val = diagram S := by
  have p : Monoidal.Segal (Named (diagram S)) := by
    unfold Monoidal.Segal
    rw [fromName]
    exact segal S h
  refine ⟨⟨Named (diagram S),?_⟩,fromName _⟩
  intro a
  rw [show a = 𝟙 _ from Subsingleton.elim _ _,CategoryTheory.Functor.map_id]
  exact p

end Rows
open Mot.CompactSmash Mot.Extension Mot.Motivic Mot.Pointed
open MotYonedaFree.Transport

lemma pointwise {A B : SSet.{u}} {f g : A ⟶ B} (h : NaturallyEquivalent f g)
    (x : Vertex A) : Inverse.Same (f.app _ x) (g.app _ x) := by
  have k (p : A ⟶ B) : (MappingCore.evaluate B x).app _ (Named p) = p.app _ x := by
    have e := uncurry_natural_left (name p) (𝟙 (Mapping A B))
    rw [Category.comp_id] at e
    have q := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌))
      (show (A ⊗ 𝟙_ SSet).obj (op ⦋0⦌) from (x,PUnit.unit))
    rw [name,uncurry_curry] at q
    let t := (uncurry (𝟙 (Mapping A B))).app (op ⦋0⦌)
    change t ((SSet.const (X := Mapping A B) x).app _ (Named p),Named p) = _
    rw [constVertex]
    exact q.symm
  have t := sameMap (MappingCore.evaluate B x) (x := Named f) (y := Named g) h
  rwa [k,k] at t

/-- Choose a genuinely small symmetric monoidal diagram before any inverse
edge is supplied. Record the comparison and the chosen preimage of T. -/
theorem chooseSmall (k : Type u) [Field k] (M : Model k) (p : Pointed.Construction M)
    (hp : Result p) (hm : MonoidalExtension p.sm)
    (C : Extension.SM.{u}) (e : Extension.base C ⟶ category p) (he : Extension.Tensor C p.sm e)
    (T : Vertex (category p)) (ht : Compact.{u+1,u} T) :
    ∃ (A : Vertex Inverse.SM.{u}) (t0 : Vertex (Inverse.Ob A.val))
      (F : Extension.SM.{u}) (S : System.{u+1,u} F.val)
      (j : Vertex (strong F C)) (f : Extension.base F ⟶ Extension.base C)
      (b : Extension.base F ⟶ (compacts (category p)).toSSet),
      unname A.val = Rows.diagram S ∧ Underlying j f ∧ CategoricalEquivalence b ∧
      NaturallyEquivalent (f ≫ e) (b ≫ (compacts (category p)).ι) ∧
      (∀ E, Extension.Target E → StrongRestriction j E) ∧
      ∃ d : Inverse.Ob A.val = Rows.row S 1,
        Inverse.Same ((Rows.incl S 1 ≫ f ≫ e).app _ (ULift.up ((eqToHom d).app _ t0))) T := by
  have : (category p).Quasicategory := p.presentable.1.choose_spec.1
  obtain ⟨F,j,f,b,hf,hb,hc,r⟩ := hm C e he
  obtain ⟨S⟩ := compactSystem hp.small F b hb
  obtain ⟨A,hA⟩ := Rows.object S F.property
  have d : Inverse.Ob A.val = Rows.row S 1 := congrArg (fun z => value z 1) hA
  let U := compacts (category p)
  let z : Vertex U.toSSet := ⟨T,by
    intro v
    rw [show v = 𝟙 _ from Subsingleton.elim _ _,CategoryTheory.Functor.map_id]
    exact ht⟩
  obtain ⟨q,_,hq⟩ := EquivTools.compose (Rows.inclEq S 1) hb
  let t := q.app _ z
  let t0 := (eqToHom d.symm).app (op ⦋0⦌) t.down
  refine ⟨A,t0,F,S,j,f,b,hA,hf,hb,hc,r,d,?_⟩
  have dt : (eqToHom d).app _ t0 = t.down := by
    unfold t0
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,eqToHom_trans,eqToHom_refl]; rfl
  rw [dt]
  have u := sameMap U.ι (pointwise hq z)
  exact ⟨(pointwise hc ((Rows.incl S 1).app _ t)).some ≪≫ u.some⟩

namespace Raised
open Mot.Monoidal
lemma firstFace {X : SSet.{u}} (a : X _⦋1⦌) {n : SimplexCategory} :
    (SSet.yonedaEquiv.symm a).app (op n)
      (stdSimplex.objEquiv.symm (SimplexCategory.const n ⦋1⦌ 0)) =
    (SSet.const (X := Δ[1]) (X.δ 1 a)).app (op n)
      (stdSimplex.objEquiv.symm (SimplexCategory.const n ⦋1⦌ 0)) := by
  rw [SSet.yonedaEquiv_symm_app]
  change X.map (SimplexCategory.const n ⦋1⦌ 0).op a =
    X.map (SimplexCategory.const n ⦋0⦌ 0).op (X.map (SimplexCategory.δ 1).op a)
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp,
    SimplexCategory.const_comp]
  rfl

lemma source (a : Mot.Relations.Arrow Ambient.{u}) {n : SimplexCategory} (x : Inputs.{u} n) :
    (uncurry (SSet.yonedaEquiv.symm a)).app (op n)
      (x,stdSimplex.objEquiv.symm (SimplexCategory.const n ⦋1⦌ 0)) =
      (unname (Ambient.δ 1 a)).app (op n) x := by
  have p := uncurry_natural_left (SSet.yonedaEquiv.symm a) (𝟙 Ambient.{u})
  have q := uncurry_natural_left (SSet.const (X := 𝟙_ SSet) (Ambient.δ 1 a)) (𝟙 Ambient.{u})
  rw [Category.comp_id] at p q
  unfold unname
  rw [p,q]
  let e := (uncurry (𝟙 Ambient.{u})).app (op n)
  change e (x,(SSet.yonedaEquiv.symm a).app _ _) =
    e (x,(SSet.const (X := 𝟙_ SSet) (Ambient.δ 1 a)).app _ PUnit.unit)
  erw [firstFace a (n := n)]

lemma sourceRaises {A Z : Vertex Inverse.SM.{u}} (z : Edge A Z)
    {K B : Extension.SM.{u}} (a : Edge (Named K.val) (Named B.val))
    (h : Inverse.Raises.{u,u+1} (z.map Inverse.inc).edge a.edge)
    (n : SimplexCategory) (x : Inputs.{u} n) :
    Inverse.LiftSimplex.{u,u+1} (n := n) ((unname A.val).app _ x)
      (K.val.app _ (x ⋙ Inverse.changeArity)) := by
  have p := h n x (SimplexCategory.const n ⦋1⦌ 0)
  have l : unname (Ambient.δ 1 (z.map Inverse.inc).edge) = unname A.val :=
    congrArg unname (z.map Inverse.inc).src_eq
  have r : unname (Ambient.δ 1 a.edge) = K.val :=
    (congrArg unname a.src_eq).trans (Rows.fromName _)
  have q := (source (z.map Inverse.inc).edge x).trans
    (congrArg (fun t => t.app (op n) x) l)
  have t := (source a.edge (n := n) (x ⋙ Inverse.changeArity)).trans
    (congrArg (fun t => t.app (op n) (x ⋙ Inverse.changeArity)) r)
  exact (congrArg₂ (Inverse.LiftSimplex.{u,u+1} (n := n)) q t).mp p

end Raised

namespace CompactTransport
open Transfer Bridge MotYonedaFree
variable {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]

lemma iffAt {e : A ⟶ B} (he : CategoricalEquivalence e)
    {x : Vertex A} {y : Vertex B} (h : Inverse.Same (e.app _ x) y) :
    Compact.{u,v} x ↔ Compact.{u,v} y := by
  have p := sourceTrivial e
  have : InnerFibration (source e) := by
    rw [innerFibration_iff]
    exact fun _ _ i hi => p i (innerHornInclusions_le_monomorphisms i hi)
  have := quasicategory_of_innerFibration (source e)
  obtain ⟨z,l,r,k⟩ := chooseArrow h
  obtain ⟨a,s,t,_⟩ := Bridge.make (e := e) (SSet.const (X := 𝟙_ SSet) x)
    (SSet.const y) (SSet.const z) (by rw [const_comp,l,const_comp])
    (by rw [const_comp,r]) ((goodFamily _).mpr fun j => by rw [constVertex]; exact k)
  let w := a.app (op ⦋0⦌) PUnit.unit
  have eq := (compactIff _ p Cardinal.aleph0.{v} w).symm.trans
    (compactIff _ (targetTrivial e he) _ w)
  have sx : (source e).app _ w = x := by
    change (a ≫ source e).app _ PUnit.unit = _
    rw [s,constVertex]
  have ty : (target e).app _ w = y := by
    change (a ≫ target e).app _ PUnit.unit = _
    rw [t,constVertex]
  rw [sx,ty] at eq
  exact eq

lemma mapAll {e : A ⟶ B} (he : CategoricalEquivalence e)
    (x : Vertex A) : Compact.{u,v} x ↔ Compact.{u,v} (e.app _ x) :=
  iffAt he ⟨Iso.refl _⟩

end CompactTransport

namespace CompactTransport
open MotYonedaFree EquivTools
variable {A B : SSet.{u+1}} [A.Quasicategory] [B.Quasicategory]

lemma restrict {e : A ⟶ B} (he : CategoricalEquivalence e) :
    ∃ b : (compacts A).toSSet ⟶ (compacts B).toSSet,
      CategoricalEquivalence b ∧ b ≫ (compacts B).ι = (compacts A).ι ≫ e := by
  obtain ⟨g,l,r⟩ := he
  have eg : CategoricalEquivalence e := ⟨g,l,r⟩
  have ge : CategoricalEquivalence g := ⟨e,r,l⟩
  let U := compacts A
  let V := compacts B
  let b : U.toSSet ⟶ V.toSSet :=
    Subcomplex.lift (U.ι ≫ e) (lands _ fun x => (mapAll eg _).mp (holds x))
  let c : V.toSSet ⟶ U.toSSet :=
    Subcomplex.lift (V.ι ≫ g) (lands _ fun x => (mapAll ge _).mp (holds x))
  refine ⟨b,⟨c,?_,?_⟩,rfl⟩
  · apply fullReflect
    have h := natPre U.ι l
    rw [Category.comp_id] at h
    rw [Category.id_comp]
    exact h
  · apply fullReflect
    have h := natPre V.ι r
    rw [Category.comp_id] at h
    rw [Category.id_comp]
    exact h

lemma compare {D : SSet.{u+1}} (e : A ⟶ B) (he : CategoricalEquivalence e)
    (f : D ⟶ A) (b : D ⟶ (compacts B).toSSet)
    (hb : CategoricalEquivalence b)
    (hf : NaturallyEquivalent (f ≫ e) (b ≫ (compacts B).ι)) :
    ∃ c : D ⟶ (compacts A).toSSet, CategoricalEquivalence c ∧
      NaturallyEquivalent f (c ≫ (compacts A).ι) := by
  obtain ⟨g,l,r⟩ := he
  obtain ⟨d,k,m⟩ := restrict (e := g) ⟨e,r,l⟩
  refine ⟨b ≫ d,compose hb k,?_⟩
  have t := natPre f l
  rw [Category.comp_id] at t
  have q := natPost hf g
  rw [Category.assoc,Category.assoc] at q
  rw [Category.assoc,m]
  exact ⟨t.some.symm ≪≫ q.some⟩

end CompactTransport

namespace Raised
open Rows EquivTools
variable {F K : MonoidalDiagram.{u+1}} {n m : SimplexCategory}

def Matches (S : System.{u+1,u} F) (K : MonoidalDiagram.{u+1}) : Prop :=
  ∀ (n : SimplexCategory) (x : Inputs.{u+1} n),
    Inverse.LiftSimplex.{u,u+1} (n := n) (cell S x) (K.app _ x)

lemma matchRaised {A Z : Vertex Inverse.SM.{u}} (z : Edge A Z)
    {L B : Extension.SM.{u}} (a : Edge (Named L.val) (Named B.val))
    (h : Inverse.Raises.{u,u+1} (z.map Inverse.inc).edge a.edge)
    (S : System.{u+1,u} F) (ha : unname A.val = diagram S) :
    Matches S L.val := by
  intro n x
  let y : Inputs.{u} n := x ⋙ Inverse.changeArity
  have e : y ⋙ Inverse.changeArity.{u+1,u+2} = x := by
    apply CategoryTheory.Functor.ext (fun i => rfl)
  have p := sourceRaises z a h n y
  rw [ha] at p
  change Inverse.LiftSimplex.{u,u+1} (n := n) (cell S (y ⋙ Inverse.changeArity))
    (L.val.app _ (y ⋙ Inverse.changeArity)) at p
  rw [e] at p
  exact p

lemma arityMatch {S : System.{u+1,u} F} (h : Matches S K) (i : ℕ) :
    liftS.obj (row S i) = value K i := by
  obtain ⟨e,_⟩ := h ⦋0⦌ (nerveEquiv.symm (⟨i⟩ : PointedArity.{u+2}))
  exact e 0

def Compatible (K F : MonoidalDiagram.{u+1}) (j : ∀ i, value K i ⟶ value F i) : Prop :=
  ∀ {n : SimplexCategory} (x : Inputs.{u+1} n) (i k : Index n) (m : SimplexCategory)
    (s : Mot.Flag n m) (d : Admissible i k s) (y : (value K (x.obj i).size).obj (op m)),
    let r := operation x i k m s d
    (j (x.obj k).size).app _ (run (r.family K) y) =
      run (r.family F) ((j (x.obj i).size).app _ y)

lemma alignRaised {X Y : SSet.{u}} {A B C D : SSet.{u+1}}
    (f : Family m X Y) (g : Family m A B)
    (e : liftS.obj X = A) (r : liftS.obj Y = B) (p : A = C) (q : B = D)
    (l : liftS.obj X = C) (k : liftS.obj Y = D)
    (h : ∀ x, (eqToHom r).app _ (ULift.up (run f x)) =
      run g ((eqToHom e).app _ (ULift.up x))) :
    ∀ x, (eqToHom k).app _ (ULift.up (run f x)) =
      run (align p q g) ((eqToHom l).app _ (ULift.up x)) := by
  subst C D
  exact h

variable {S : System.{u+1,u} F}
def inclusion (h : Matches S K) (i : ℕ) : value K i ⟶ value F i :=
  eqToHom (arityMatch h i).symm ≫ incl S i

lemma inclusionEq (h : Matches S K) (i : ℕ) : CategoricalEquivalence (inclusion h i) :=
  compose (isoEq (eqToIso (arityMatch h i).symm)) (inclEq S i)

lemma inclusionAt (h : Matches S K) (i : ℕ) {m : SimplexCategoryᵒᵖ}
    (x : (row S i).obj m) :
    (inclusion h i).app _ ((eqToHom (arityMatch h i)).app m (ULift.up x)) = put S i x := by
  have e : eqToHom (arityMatch h i) ≫ inclusion h i = incl S i := by
    rw [inclusion,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e m)
    (show (liftS.obj (row S i)).obj m from ULift.up x)

lemma compatible (h : Matches S K) : Compatible K F (inclusion h) := by
  intro n x i j m s d y
  let r := operation x i j m s d
  obtain ⟨e,p⟩ := h n x
  have l := alignRaised (restrictOp S r) ((K.app _ x).act i j m s d)
    (e i) (e j) (arityEq K x i) (arityEq K x j)
    (arityMatch h (x.obj i).size) (arityMatch h (x.obj j).size) (p i j m s d)
  let t := (eqToIso (arityMatch h (x.obj i).size)).app (op m)
  obtain ⟨⟨z⟩,hz⟩ := t.toEquiv.surjective y
  change (eqToHom (arityMatch h (x.obj i).size)).app _ (ULift.up z) = y at hz
  subst y
  exact (congrArg ((inclusion h (x.obj j).size).app (op m)) (l z).symm).trans
    ((inclusionAt h _ _).trans ((putRun S r z).trans
      (congrArg (run (r.family F)) (inclusionAt h _ z).symm)))

end Raised

namespace Raised
open EquivTools Rows

/-- The remaining transport problem for a pointwise equivalence of Segal diagrams. -/
def RestrictionTransport : Prop :=
  ∀ (K F C : Extension.SM.{u}) (j : ∀ i, value K.val i ⟶ value F.val i),
    Compatible K.val F.val j → (∀ i, CategoricalEquivalence (j i)) →
    ∀ (a : Vertex (strong F C)) (f : Extension.base F ⟶ Extension.base C), Underlying a f →
    (∀ E, Extension.Target E → StrongRestriction a E) →
    ∃ (b : Vertex (strong K C)) (g : Extension.base K ⟶ Extension.base C),
      Underlying b g ∧ NaturallyEquivalent g (j 1 ≫ f) ∧
      ∀ E, Extension.Target E → StrongRestriction b E

lemma atLift {F K : MonoidalDiagram.{u+1}} {S : System.{u+1,u} F} (h : Matches S K)
    {A : SSet.{u}} (l : A = row S 1) (d : liftS.obj A = value K 1) (t : Vertex A) :
    (inclusion h 1).app _ ((eqToHom d).app _ (ULift.up t)) =
      (incl S 1).app _ (ULift.up ((eqToHom l).app _ t)) := by
  subst A
  exact inclusionAt h 1 t

theorem assemble (tr : RestrictionTransport.{u}) :
    Mot.InversionCompactModel.Expected.compactModel.{u} := by
  intro k _ M p hp hm C e he T ht
  obtain ⟨A,t,F,S,a,f,b,hA,ha,hb,hc,hr,l,ht'⟩ := chooseSmall k M p hp hm C e he T ht
  refine ⟨A,t,?_⟩
  intro Z z K B w hw d
  have h := matchRaised z w hw S hA
  obtain ⟨u,g,hg,hu,hs⟩ := tr K F C (inclusion h) (compatible h) (inclusionEq h) a f ha hr
  have : (category p).Quasicategory := p.presentable.1.choose_spec.1
  have : (Extension.base C).Quasicategory :=
    ((C.val.app (op ⦋0⦌) (nerveEquiv.symm (⟨1⟩ : PointedArity.{u+2}))).ob 0).property
  have rel := natPre (inclusion h 1) hc
  have rel' := natPost hu e
  rw [Category.assoc] at rel'
  have eq : NaturallyEquivalent (g ≫ e) ((inclusion h 1 ≫ b) ≫ (compacts (category p)).ι) := by
    rw [Category.assoc]
    exact ⟨rel'.some ≪≫ rel.some⟩
  obtain ⟨c,hc',hg'⟩ := CompactTransport.compare e he.1 _ _
    (compose (inclusionEq h 1) hb) eq
  refine ⟨u,g,c,hg,hc',hg',?_,hs⟩
  have q := pointwise rel' ((eqToHom d).app _ (ULift.up t))
  have k' := atLift h l d t
  have v : (inclusion h 1 ≫ f ≫ e).app _ ((eqToHom d).app _ (ULift.up t)) =
      (incl S 1 ≫ f ≫ e).app _ (ULift.up ((eqToHom l).app _ t)) :=
    congrArg ((f ≫ e).app (op ⦋0⦌)) k'
  rw [v] at q
  exact ⟨q.some ≪≫ ht'.some⟩
end Raised

namespace Strict
open Rows
variable {n m l : SimplexCategory}

abbrev Obj := { X : SSet.{u} // X.Quasicategory }
def pick (U V : Obj.{u}) : Bool → Obj.{u}
  | false => U
  | true => V

variable {X Y : Smp.{u} n}
abbrev Components (X Y : Smp.{u} n) := ∀ i, (X.ob i).val ⟶ (Y.ob i).val

def Commutes (p : Components X Y) : Prop :=
  ∀ i j m (s : Mot.Flag n m) (d : Admissible i j s) (z : (X.ob i).val.obj (op m)),
  (p j).app _ (run (X.act i j m s d) z) = run (Y.act i j m s d) ((p i).app _ z)

def piece (p : Components X Y) (i j : Index n) (m : SimplexCategory)
    (s : Mot.Flag n m) (h : Admissible i j s) :
    ∀ a b : Bool, a ≤ b →
    Family m (pick (X.ob i) (Y.ob i) a).val (pick (X.ob j) (Y.ob j) b).val
  | false,false,_ => X.act i j m s h
  | false,true,_ => X.act i j m s h ≫ p j
  | true,true,_ => Y.act i j m s h
  | true,false,k => False.elim (by revert k; decide)

lemma corePiece (p : Components X Y) (i j : Index n) (m : SimplexCategory)
    (s : Mot.Flag n m) (h : Admissible i j s) (a b : Bool) (k : a ≤ b) :
    CoreFamily (piece p i j m s h a b k) := by
  cases a <;> cases b
  · exact X.inv _ _ _ _ h rfl
  · intro e z
    exact good_map (p j) (X.inv _ _ _ _ h rfl e z)
  · contradiction
  · exact Y.inv _ _ _ _ h rfl

lemma natPiece (p : Components X Y) (i j : Index n) (m : SimplexCategory)
    (s : Mot.Flag n m) (h : Admissible i j s) (a b : Bool) (k : a ≤ b)
    (l : SimplexCategory) (f : l ⟶ m) (g : Admissible i j (s ∘ f.toOrderHom)) :
    piece p i j l _ g a b k = (stdSimplex.map f ▷ _) ≫ piece p i j m s h a b k := by
  cases a <;> cases b
  · exact X.natural _ _ _ _ h _ f g
  · exact (congrArg (· ≫ p j) (X.natural _ _ _ _ h _ f g)).trans (Category.assoc _ _ _)
  · contradiction
  · exact Y.natural _ _ _ _ h _ f g

lemma compPiece (p : Components X Y) (hp : Commutes p) (i j k : Index n) (m : SimplexCategory)
    (s t r : Mot.Flag n m) (h : Admissible i j s) (g : Admissible j k t)
    (d : Admissible i k r) (e : ∀ b, r b = s b ∪ t b)
    (a b c : Bool) (ab : a ≤ b) (bc : b ≤ c) (ac : a ≤ c) :
    ∀ z, run (piece p i k m r d a c ac) z =
      run (piece p j k m t g b c bc) (run (piece p i j m s h a b ab) z) := by
  cases a <;> cases b <;> cases c <;> try contradiction
  · exact X.comp i j k m s t r h g d e
  · intro z
    exact congrArg ((p k).app (op m)) (X.comp i j k m s t r h g d e z)
  · intro z
    exact (congrArg ((p k).app (op m)) (X.comp i j k m s t r h g d e z)).trans
      (hp j k m t g _)
  · exact Y.comp i j k m s t r h g d e

lemma ordered {i j : Index n} {s : Mot.Flag n m} (h : Admissible i j s) : i ≤ j :=
  ((h.2 0).2.2 (h.2 0).1).2

def mix (p : Components X Y) (hp : Commutes p) (a : Index n →o Bool) : Smp.{u} n where
  ob i := pick (X.ob i) (Y.ob i) (a i)
  act i j m s h := piece p i j m s h (a i) (a j) (a.monotone (ordered h))
  inv i j m s h _ := corePiece p i j m s h _ _ _
  natural i j m s h l f g := natPiece p i j m s h _ _ _ l f g
  unit i m s h e := by
    change ∀ z, run (piece p i i m s h (a i) (a i) le_rfl) z = z
    generalize a i = b
    cases b
    · exact X.unit _ _ _ h e
    · exact Y.unit _ _ _ h e
  comp i j k m s t r h g d e := compPiece p hp i j k m s t r h g d e _ _ _ _ _ _

def restrictP (p : Components X Y) (a : l ⟶ n) :
    Components (X.restrict a) (Y.restrict a) := fun i => p (a.toOrderHom i)

lemma restrictC {p : Components X Y} (hp : Commutes p) (a : l ⟶ n) :
    Commutes (restrictP p a) := by
  intro i j m s d
  exact hp _ _ _ _ (admissible_image a d)

lemma restrictMix (p : Components X Y) (hp : Commutes p) (t : Index n →o Bool)
    (a : l ⟶ n) :
    mix (restrictP p a) (restrictC hp a) (t.comp a.toOrderHom) = (mix p hp t).restrict a := by
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext i j m s d
  change piece (restrictP p a) i j m s d (t (a.toOrderHom i)) (t (a.toOrderHom j)) _ =
    piece p _ _ _ _ (admissible_image a d) _ _ _
  have aux (u v : Bool) (k : u ≤ v) :
      piece (restrictP p a) i j m s d u v k =
      piece p _ _ _ _ (admissible_image a d) u v k := by
    cases u <;> cases v <;> rfl
  exact aux _ _ _

def recast {U V W Z : SSet.{u}} (s : U = W) (t : V = Z) (j : W ⟶ Z) : U ⟶ V :=
  eqToHom s ≫ j ≫ eqToHom t.symm

lemma recastCommutes {U V W Z A B C D : SSet.{u}}
    (s : U = A) (t : V = B) (l : W = C) (r : Z = D)
    (f : Family m U V) (g : Family m W Z) (j : A ⟶ C) (k : B ⟶ D)
    (h : ∀ x, k.app _ (run (align s t f) x) = run (align l r g) (j.app _ x)) :
    ∀ z, (recast t r k).app _ (run f z) = run g ((recast s l j).app _ z) := by
  subst A B C D
  exact h

variable {K F : MonoidalDiagram.{u+1}} {j : ∀ i, value K i ⟶ value F i}

def components (j : ∀ i, value K i ⟶ value F i) (x : Inputs.{u+1} n) :
    Components (K.app _ x) (F.app _ x) :=
  fun i => recast (arityEq K x i) (arityEq F x i) (j _)

lemma commutes (h : Raised.Compatible K F j) (x : Inputs.{u+1} n) :
    Commutes (components j x) := by
  intro i k m s d
  exact recastCommutes (arityEq K x i) (arityEq K x k) (arityEq F x i)
    (arityEq F x k) _ _ _ _ (h x i k m s d)

lemma mixEq {X Y X' Y' : Smp.{u} n} (p : Components X Y) (q : Components X' Y')
    (hp : Commutes p) (hq : Commutes q) (t : Index n →o Bool)
    (e : X = X') (f : Y = Y') (h : ∀ i, HEq (p i) (q i)) :
    mix p hp t = mix q hq t := by
  subst X' Y'
  have : p = q := funext fun i => eq_of_heq (h i)
  subst q
  rfl

lemma recastHEq {U V W Z : SSet.{u}} (s : U = W) (t : V = Z) (j : W ⟶ Z) :
    HEq (recast s t j) j := by subst U V; rfl

def time (f : n ⟶ ⦋1⦌) : Index n →o Bool where
  toFun i := decide (f.toOrderHom i = 1)
  monotone' := by
    intro i k hik
    have p := f.toOrderHom.monotone hik
    exact (show ∀ a b : Fin 2, a ≤ b → decide (a = 1) ≤ decide (b = 1) by decide) _ _ p

def prism (h : Raised.Compatible K F j) :
    nerve PointedArity.{u+2} ⊗ Δ[1] ⟶ Categories.{u+1} where
  app m := ↾fun z => mix (components j z.1) (commutes h z.1) (time z.2.down)
  naturality := by
    intro m l a
    ext z
    obtain ⟨x,t⟩ := z
    refine Eq.trans ?_ (restrictMix (components j x) (commutes h x) (time t.down) a.unop)
    apply mixEq _ _ (commutes h ((nerve PointedArity.{u+2}).map a x)) (restrictC (commutes h x) a.unop) _ (NatTrans.naturality_apply K a x) (NatTrans.naturality_apply F a x)
    intro i
    let y := (nerve PointedArity.{u+2}).map a x
    exact (recastHEq (arityEq K y i) (arityEq F y i) (j _)).trans
      (recastHEq (arityEq K x (a.unop.toOrderHom i)) (arityEq F x (a.unop.toOrderHom i)) (j _)).symm

lemma mixLeft {p : Components X Y} (hp : Commutes p) :
    mix p hp (OrderHom.const _ false) = X := by
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext i j m s h
  rfl

lemma mixRight {p : Components X Y} (hp : Commutes p) :
    mix p hp (OrderHom.const _ true) = Y := by
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext i j m s h
  rfl

lemma endNamed {A B : SSet.{u}} (w : Δ[1] ⟶ Mapping A B) (i : Fin 2) (f : A ⟶ B)
    (e : (_ ◁ (SSet.const (X := 𝟙_ SSet) (stdSimplex.const 1 i _))) ≫ uncurry w =
      (ρ_ A).hom ≫ f) : (evalAt _ 1 i).app _ (Named w) = Named f := by
  have q : name w ≫ evalAt _ 1 i = name f := by
    rw [← end_uncurry,name,uncurry_curry]
    change SSet.const (X := 𝟙_ SSet) (stdSimplex.const 1 i _) ≫ w = name f
    apply uncurry_injective
    rw [uncurry_natural_left,name,uncurry_curry]
    exact e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app q (op ⦋0⦌)) PUnit.unit

lemma left (h : Raised.Compatible K F j) :
    (src _).app _ (Named (curry (prism h))) = Named K := by
  apply endNamed
  rw [uncurry_curry]
  ext m z
  exact mixLeft (commutes h z.1)

lemma right (h : Raised.Compatible K F j) :
    (tgt _).app _ (Named (curry (prism h))) = Named F := by
  apply endNamed
  rw [uncurry_curry]
  ext m z
  exact mixRight (commutes h z.1)

def strongMap (h : Raised.Compatible K F j) :
    Vertex (mappingSpace (Named K) (Named F)) :=
  ⟨(PUnit.unit,Named (curry (prism h))),by
    apply Prod.ext
    · exact (constVertex _ _).trans (left h).symm
    · exact (constVertex _ _).trans (right h).symm⟩

lemma evaluatePrism {A B : SSet.{u}} (p : A ⊗ Δ[1] ⟶ B) (x : Vertex A) :
    SSet.yonedaEquiv (curry p ≫ MappingCore.evaluate B x) =
      p.app (op ⦋1⦌) ((SSet.const (X := Δ[1]) x).app _ (stdSimplex.objEquiv.symm (𝟙 _)),
        stdSimplex.objEquiv.symm (𝟙 _)) := by
  have e := uncurry_natural_left (curry p) (𝟙 (Mapping A B))
  rw [Category.comp_id,uncurry_curry] at e
  conv_rhs => rw [e]
  rfl

lemma diagonalAction (Z : Smp.{u} n) {i : Index n} {s : Mot.Flag n m}
    (h : Admissible i i s) : Z.act i i m s h = snd _ _ := by
  ext k z
  obtain ⟨f,x⟩ := z
  let a := stdSimplex.objEquiv f
  have d : Admissible i i (s ∘ a.toOrderHom) :=
    ⟨h.1.comp a.toOrderHom.monotone,fun t => h.2 _⟩
  have e := Z.unit i k.unop _ d (LongHom.singletonFlag d) x
  rw [Z.natural _ _ _ _ h _ a d] at e
  change (Z.act i i m s h).app k (stdSimplex.objEquiv.symm (𝟙 _ ≫ a),x) = x at e
  rw [Category.id_comp] at e
  exact e

lemma edgeDeg (X : Smp.{u} ⦋1⦌) (v : Vertex Categories.{u})
    (e : X = Categories.σ 0 v) (s : (X.ob 0).val = (X.ob 1).val) :
    edgeFunctor X = eqToHom s := by
  subst X
  unfold edgeFunctor
  dsimp only [SimplicialObject.σ,Categories,coherentNerve,CoherentSimplex.restrict]
  erw [diagonalAction]
  rfl

lemma edgeMix {X Y : Smp.{u} ⦋1⦌} (p : Components X Y) (hp : Commutes p) :
    edgeFunctor (mix p hp (time (𝟙 _))) = edgeFunctor X ≫ p 1 := rfl

def atArity (n : ℕ) : Vertex (nerve PointedArity.{u+2}) := nerveEquiv.symm ⟨n⟩

lemma evaluated (h : Raised.Compatible K F j) (n : ℕ) :
    let z := SSet.yonedaEquiv (curry (prism h) ≫ MappingCore.evaluate Categories (atArity n))
    ∃ (s : (z.ob 0).val = value K n) (t : (z.ob 1).val = value F n),
      eqToHom s.symm ≫ edgeFunctor z ≫ eqToHom t = j n := by
  dsimp only
  rw [evaluatePrism]
  let x : Inputs.{u+1} ⦋1⦌ :=
    (SSet.const (X := Δ[1]) (atArity.{u} n)).app _ (stdSimplex.objEquiv.symm (𝟙 _))
  let X : Smp.{u+1} ⦋1⦌ := K.app (op ⦋1⦌) x
  have eq : X = Categories.σ 0 (K.app _ (atArity n)) := by
    have e : x = (nerve PointedArity).σ 0 (atArity.{u} n) := by
      change (nerve PointedArity).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _ = _
      rw [← SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0)]
      rfl
    unfold X
    rw [e]
    exact NatTrans.naturality_apply K _ _
  have s : (X.ob 0).val = value K n := arityEq K x 0
  have t : (X.ob 1).val = value K n := arityEq K x 1
  have r : ((F.app _ x).ob 1).val = value F n := arityEq F x 1
  refine ⟨s,r,?_⟩
  change eqToHom s.symm ≫ edgeFunctor (mix (components j x) (commutes h x)
    (time (𝟙 _))) ≫ eqToHom r = j n
  erw [edgeMix (components j x) (commutes h x)]
  change eqToHom s.symm ≫ (edgeFunctor X ≫ recast t r (j n)) ≫ eqToHom r = _
  erw [edgeDeg X _ eq (s.trans t.symm)]
  simp only [recast,Category.assoc,eqToHom_trans_assoc,eqToHom_trans,eqToHom_refl,Category.comp_id,Category.id_comp]

theorem strong {L D : Extension.SM.{u}} {f : ∀ i, value L.val i ⟶ value D.val i}
    (h : Raised.Compatible L.val D.val f) : Underlying (strongMap h) (f 1) := by
  change Mot.Monoidal.Realizes
    (SSet.yonedaEquiv (unname (Named (curry (prism h))) ≫ Mot.Monoidal.ev)) _
  rw [fromName]
  exact evaluated h 1

end Strict

namespace Finite
open Transfer Bridge
variable {A B D J : SSet.{u+1}}

lemma colimitComp (p : A ⟶ B) (q : B ⟶ D) (f : J ⟶ A) (c : Vertex (cocones f)) :
    IsColimit (f ≫ p ≫ q) ((mapCocone f (p ≫ q)).app _ c) ↔
    IsColimit ((f ≫ p) ≫ q) ((mapCocone (f ≫ p) q).app _ ((mapCocone f p).app _ c)) := by
  have k : mapCocone f (p ≫ q) = mapCocone f p ≫ mapCocone (f ≫ p) q := by
    apply NatTrans.ext
    funext m
    ext x
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change (act ((ihom J).map (p ≫ q))).app m x.val.2 =
      (act ((ihom J).map q)).app m ((act ((ihom J).map p)).app m x.val.2)
    rw [CategoryTheory.Functor.map_comp,act,CategoryTheory.Functor.map_comp]
    rfl
  rw [k]
  rfl

lemma post (p : A ⟶ B) (q : B ⟶ D) (hq : Kan.Trivial q) :
    FinitePreserving (p ≫ q) ↔ FinitePreserving p := by
  unfold FinitePreserving
  apply forall_congr'; intro J
  apply forall_congr'; intro hj
  apply forall_congr'; intro f
  apply forall_congr'; intro c
  apply forall_congr'; intro hc
  rw [imageCocone_iff,imageCocone_iff,colimitComp,← colimitIff q hq]

lemma before (p : A ⟶ B) (q : B ⟶ D) (hp : Kan.Trivial p) :
    FinitePreserving (p ≫ q) ↔ FinitePreserving q := by
  constructor
  · intro h J hj f
    obtain ⟨s,hs⟩ := Transfer.split p hp
    obtain ⟨g,rfl⟩ : ∃ g, g ≫ p = f := ⟨f ≫ s,by rw [Category.assoc,hs,Category.comp_id]⟩
    intro d hd
    obtain ⟨c,rfl⟩ := ontoVertex _ (trivialCocone p hp g) d
    exact (imageCocone_iff ..).mpr ((colimitComp p q g c).mp
      ((imageCocone_iff ..).mp (h J hj g c ((colimitIff p hp g c).mpr hd))))
  intro h J hj f c hc
  exact (imageCocone_iff ..).mpr ((colimitComp p q f c).mpr
    ((imageCocone_iff ..).mp (h J hj _ _ ((colimitIff p hp f c).mp hc))))

lemma along [B.Quasicategory] {p q : A ⟶ B} (h : NaturallyEquivalent p q) :
    FinitePreserving p ↔ FinitePreserving q := by
  obtain ⟨e,r⟩ : ∃ e : Edge (Named p) (Named q), homMk e = h.some.hom :=
    representative h.some.hom
  obtain ⟨w,l,t,k⟩ := decoded e
  obtain ⟨a,s,u,_⟩ := Bridge.make (e := 𝟙 B) p q w (by rw [l,Category.comp_id]) t
    (by unfold IsEquivEdge; rw [k,good_iff,r]; infer_instance)
  have idEq : CategoricalEquivalence (𝟙 B) := EquivTools.isoEq (Iso.refl B)
  rw [← s,← u,post _ _ (sourceTrivial _),post _ _ (targetTrivial _ idEq)]

lemma pre [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]
    (p : A ⟶ B) (q : B ⟶ D) (hp : CategoricalEquivalence p) :
    FinitePreserving (p ≫ q) ↔ FinitePreserving q := by
  have h := goodLink (e := p) (𝟙 _)
  rw [Category.id_comp] at h
  have r := sides (e := p) (𝟙 _)
  simp only [Category.id_comp] at r
  have e := natOfFamily (link p) r.1 r.2 ((goodFamily _).mp h)
  rw [← before _ _ (sourceTrivial p),← Category.assoc,along (natPost e q),
    before _ _ (targetTrivial _ hp)]

end Finite

namespace Spaces
open MotMappingCopowers MotYonedaFree MotKan
variable {A B D : SSet.{v}}

def into (P : Vertex A → Prop) (f : D ⟶ A) (h : ∀ x : Vertex D, P (f.app _ x)) :
    D ⟶ (fullPart A P).toSSet := Subcomplex.lift _ (lands _ h)
lemma kan [A.KanComplex] (P : Vertex A → Prop) : (fullPart A P).toSSet.KanComplex := by
  rw [KanComplex.iff]
  intro n i f hf
  cases n with
  | zero =>
    have unit (j : Fin 2) : stdSimplex.δ j ≫ stdSimplex.σ 0 = 𝟙 (Δ[0] : SSet.{v}) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.objEquiv.injective
      fin_cases j <;> decide
    have e : 1-i ≠ i := by fin_cases i <;> decide
    refine ⟨stdSimplex.σ 0 ≫ f (1-i) e,?_⟩
    intro j hj
    have t : j = 1-i := by fin_cases i <;> fin_cases j <;> first | contradiction | rfl
    subst j
    rw [← Category.assoc,unit,Category.id_comp]
  | succ n =>
    obtain ⟨h,e⟩ := hf.exists_desc
    obtain ⟨b,w⟩ := KanComplex.hornFilling (h ≫ (fullPart A P).ι)
    have k (x : Vertex Δ[n+2]) : P (b.app _ x) := by
      let a : Vertex (Λ[n+2,i] : SSet) := ⟨x,by rw [horn_obj_zero]; trivial⟩
      change P ((Λ[n+2,i].ι ≫ b).app _ a)
      rw [← w]
      exact holds (h.app _ a)
    refine ⟨into P b k,fun j hj => (cancel_mono (fullPart A P).ι).mp ?_⟩
    rw [← horn.ι_ι i j hj,Category.assoc,Category.assoc]
    change horn.ι i j hj ≫ Λ[n+2,i].ι ≫ b = _
    rw [← w,← Category.assoc,e]

lemma weakCompose [A.KanComplex] [B.KanComplex] [D.KanComplex] {p : A ⟶ B} {q : B ⟶ D}
    (hp : Mot.WeakEquivalence p) (hq : Mot.WeakEquivalence q) : Mot.WeakEquivalence (p ≫ q) :=
  (weakIso _).mpr (((weakIso _).mp hp).comp ((weakIso _).mp hq))

variable {T C : SSet.{v}} {x y z : Vertex C}
abbrev maps (P : Vertex (mappingSpace x y) → Prop) := (fullPart _ P).toSSet
abbrev embed (P : Vertex (mappingSpace x y) → Prop) := (fullPart _ P).ι
abbrev view (P : Vertex (mappingSpace x y) → Prop) := embed P ≫ forgetEndpoints _ _

def arrow (a : Vertex (mappingSpace x y)) : Edge x y :=
  edgeOf (SSet.const a ≫ forgetEndpoints _ _) (MappingUniversal.mem (SSet.const a)).1
    (MappingUniversal.mem (SSet.const a)).2

lemma arrowRead (a : Vertex (mappingSpace x y)) :
    (arrow a).edge = readSimplex (SSet.const a.val.2) := by
  change readSimplex (SSet.const a ≫ forgetEndpoints _ _) = _
  rw [const_comp]
  rfl

lemma arrowGood [C.Quasicategory] {a : Vertex (mappingSpace x y)}
    (h : Good (arrow a).edge) (T : SSet.{v}) :
    Good ((Pointwise.flip T C 1).symm (SSet.const a.val.2)) := by
  rw [arrowRead] at h
  have p := readGood _ h T
  rwa [comp_const] at p

lemma arrowEnds (a : Vertex (mappingSpace x y)) (T : SSet.{v}) :
    SSet.const (X := T) a.val.2 ≫ src C = SSet.const x ∧
    SSet.const (X := T) a.val.2 ≫ tgt C = SSet.const y := by
  have h := MappingUniversal.mem (SSet.const (X := T) a)
  rw [const_comp] at h
  exact h

lemma pointTriangle {a : Vertex (mappingSpace x y)} {b : Vertex (mappingSpace y z)}
    {c : Vertex (mappingSpace x z)} (t : MotMappingPointwise.pt ⟶ Tri C)
    (l : t ≫ edgeRestriction C 2 = SSet.const a.val.2)
    (r : t ≫ edgeRestriction C 0 = SSet.const b.val.2)
    (d : t ≫ edgeRestriction C 1 = SSet.const c.val.2) :
    Nonempty ((arrow a).CompStruct (arrow b) (arrow c)) := by
  refine ⟨.mk (readSimplex t) ?_ ?_ ?_⟩
  · rw [readFace,l,arrowRead]
  · rw [readFace,r,arrowRead]
  · rw [readFace,d,arrowRead]

variable {P : Vertex (mappingSpace y z) → Prop} {Q : Vertex (mappingSpace x z) → Prop}

def Across (a : Vertex (mappingSpace x y)) (f : T ⟶ maps P) (g : T ⟶ maps Q)
    (t : T ⟶ Tri C) :=
  t ≫ edgeRestriction C 2 = SSet.const a.val.2 ∧
  t ≫ edgeRestriction C 0 = f ≫ view P ∧ t ≫ edgeRestriction C 1 = g ≫ view Q

lemma Across.pre {a : Vertex (mappingSpace x y)} {f : T ⟶ maps P} {g : T ⟶ maps Q}
    {t : T ⟶ Tri C} (h : Across a f g t) (p : D ⟶ T) :
    Across a (p ≫ f) (p ≫ g) (p ≫ t) := by
  unfold Across
  rw [Category.assoc,h.1,comp_const,Category.assoc,h.2.1,Category.assoc,Category.assoc,h.2.2]
  simp only [Category.assoc,and_self]

lemma viewEnds (P : Vertex (mappingSpace x y) → Prop) :
    view P ≫ src C = SSet.const x ∧ view P ≫ tgt C = SSet.const y :=
  MappingUniversal.mem (embed P)

lemma liftStep {P : Vertex A → Prop} {f g : T ⟶ (fullPart _ P).toSSet}
    (s : Step (f ≫ (fullPart _ P).ι) (g ≫ (fullPart _ P).ι)) : Step f g := by
  obtain ⟨w,l,r⟩ := s
  have h (z : Vertex (T ⊗ Δ[1])) : P (w.app _ z) := by
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (stdSimplex.obj₀Equiv z.2) with e|e
    · have a : (ι₀ (X := T)).app _ z.1 = z := Prod.ext rfl (stdSimplex.obj₀Equiv.injective e.symm)
      rw [← a,← ConcreteCategory.comp_apply,← NatTrans.comp_app,l]
      exact holds (f.app _ z.1)
    · have a : (ι₁ (X := T)).app _ z.1 = z := Prod.ext rfl (stdSimplex.obj₀Equiv.injective e.symm)
      rw [← a,← ConcreteCategory.comp_apply,← NatTrans.comp_app,r]
      exact holds (g.app _ z.1)
  exact ⟨into P _ h,(cancel_mono (fullPart _ P).ι).mp l,(cancel_mono (fullPart _ P).ι).mp r⟩

variable [C.Quasicategory] {a : Vertex (mappingSpace x y)}

omit [C.Quasicategory] in
lemma stepFamily {b c : T ⟶ maps P} (H : T ⊗ Δ[1] ⟶ Arr C)
    (l : ι₀ ≫ H = b ≫ view P) (r : ι₁ ≫ H = c ≫ view P)
    (s : H ≫ src C = SSet.const y) (t : H ≫ tgt C = SSet.const z) : Step b c := by
  apply liftStep
  exact ⟨restrictTo H s t,mapExt (by rw [Category.assoc,Category.assoc]; exact l),
    mapExt (by rw [Category.assoc,Category.assoc]; exact r)⟩

lemma uniqueRight {b : T ⟶ maps P} {c d : T ⟶ maps Q} {u v : T ⟶ Tri C}
    (hu : Across a b c u) (hv : Across a b d v) : Step c d := by
  have := rimMono T
  obtain ⟨w,s,t,h⟩ := liftSpine (T ◁ ∂Δ[1].ι) (SSet.const a.val.2)
    (fst _ _ ≫ b ≫ view P) (both u v)
    (by rw [(arrowEnds a _).2,Category.assoc,Category.assoc,(viewEnds P).1,comp_const,comp_const])
    (both_ext (by exact hu.1.trans (comp_const _ _).symm)
      (by exact hv.1.trans (comp_const _ _).symm)) (both_ext hu.2.1 hv.2.1)
  have p : ι₀ ≫ w = u := congrArg (ins T 0 ≫ ·) h
  have q : ι₁ ≫ w = v := congrArg (ins T 1 ≫ ·) h
  apply stepFamily (w ≫ edgeRestriction C 1)
  · rw [← Category.assoc,p,hu.2.2]
  · rw [← Category.assoc,q,hv.2.2]
  · rw [(faceEnds w).1,s,(arrowEnds a _).1]
  · rw [(faceEnds w).2.1,t,Category.assoc,Category.assoc,(viewEnds P).2,comp_const,comp_const]

lemma uniqueLeft (ha : Good (arrow a).edge)
    {b c : T ⟶ maps P} {d : T ⟶ maps Q} {u v : T ⟶ Tri C}
    (hu : Across a b d u) (hv : Across a c d v) : Step b c := by
  have := rimMono T
  obtain ⟨w,s,t,h⟩ := liftLeft (T ◁ ∂Δ[1].ι) (SSet.const a.val.2)
    (fst _ _ ≫ d ≫ view Q) (both u v)
    (by rw [(arrowEnds a _).1,Category.assoc,Category.assoc,(viewEnds Q).1,comp_const,comp_const])
    (arrowGood ha _)
    (both_ext (by exact hu.1.trans (comp_const _ _).symm)
      (by exact hv.1.trans (comp_const _ _).symm)) (both_ext hu.2.2 hv.2.2)
  have p : ι₀ ≫ w = u := congrArg (ins T 0 ≫ ·) h
  have q : ι₁ ≫ w = v := congrArg (ins T 1 ≫ ·) h
  apply stepFamily (w ≫ edgeRestriction C 0)
  · rw [← Category.assoc,p,hu.2.1]
  · rw [← Category.assoc,q,hv.2.1]
  · rw [← (faceEnds w).2.2,s,(arrowEnds a _).2]
  · rw [← (faceEnds w).2.1,t,Category.assoc,Category.assoc,(viewEnds Q).2,comp_const,comp_const]

def Restricts (a : Vertex (mappingSpace x y)) (P : Vertex (mappingSpace y z) → Prop)
    (Q : Vertex (mappingSpace x z) → Prop) :=
  ∃ (r : maps P ⟶ maps Q) (t : maps P ⟶ Tri C),
    Mot.WeakEquivalence r ∧ Across a (𝟙 _) r t

lemma viaEquivalence (ha : Good (arrow a).edge)
    (sel : ∀ (b : Vertex (mappingSpace y z)) (c : Vertex (mappingSpace x z)),
      (arrow a).CompStruct (arrow b) (arrow c) → (P b ↔ Q c)) :
    Restricts a P Q := by
  have := mappingKan y z
  have := mappingKan x z
  have := kan P
  have := kan Q
  obtain ⟨u,l,r⟩ := Comparison.compose (SSet.const a.val.2) (view P)
    ((arrowEnds a _).2.trans (viewEnds P).1.symm)
  let f := restrictTo (u ≫ edgeRestriction C 1)
    (by rw [(faceEnds u).1,l]; exact (arrowEnds a _).1)
    (by rw [(faceEnds u).2.1,r]; exact (viewEnds P).2)
  have hf (b : Vertex (maps P)) : Q (f.app _ b) := by
    apply (sel b.val _ (pointTriangle (SSet.const b ≫ u) ?_ ?_ ?_).some).mp (holds b)
    · rw [Category.assoc,l,comp_const]
    · rw [Category.assoc,r,const_comp]; rfl
    · rw [Category.assoc,const_comp]; rfl
  let p := into Q f hf
  have hp : Across a (𝟙 _) p u := ⟨l,by rw [Category.id_comp,r],rfl⟩
  let I := (⊥ : (maps Q).Subcomplex).ι
  obtain ⟨v,s,t,_⟩ := liftLeft I (SSet.const a.val.2) (view Q)
    (Subcomplex.isInitialBot.to _) ((arrowEnds a _).1.trans (viewEnds Q).1.symm)
    (arrowGood ha _) (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  let g := restrictTo (v ≫ edgeRestriction C 0)
    (by rw [← (faceEnds v).2.2,s]; exact (arrowEnds a _).2)
    (by rw [← (faceEnds v).2.1,t]; exact (viewEnds Q).2)
  have hg (c : Vertex (maps Q)) : P (g.app _ c) := by
    apply (sel _ c.val (pointTriangle (SSet.const c ≫ v) ?_ ?_ ?_).some).mpr (holds c)
    · rw [Category.assoc,s,comp_const]
    · rw [Category.assoc,const_comp]; rfl
    · rw [Category.assoc,t,const_comp]; rfl
  let q := into P g hg
  have hq : Across a q (𝟙 _) v := ⟨s,rfl,by rw [Category.id_comp,t]⟩
  refine ⟨p,u,isoOfInverse p q ?_ ?_,hp⟩
  · have k := hq.pre p
    rw [Category.comp_id] at k
    exact .rel _ _ (uniqueLeft ha k hp)
  · have k := hp.pre q
    rw [Category.comp_id] at k
    exact .rel _ _ (uniqueRight k hq)

variable {w : Vertex C}
abbrev obj (T : SSet.{v}) (x : Vertex C) := Named (SSet.const (X := T) x)

def family (p : T ⟶ mappingSpace x y) : Edge (obj T x) (obj T y) :=
  ⟨(Pointwise.flip T C 1).symm (p ≫ forgetEndpoints _ _),
    (Transfer.endsFlip _ 0 _).mpr (MappingUniversal.mem p).1,
    (Transfer.endsFlip _ 1 _).mpr (MappingUniversal.mem p).2⟩

omit [C.Quasicategory] in
lemma product (f : T ⟶ mappingSpace x y) (g : T ⟶ mappingSpace y z)
    (k : T ⟶ mappingSpace x z) (t : T ⟶ Tri C)
    (l : t ≫ edgeRestriction C 2 = f ≫ forgetEndpoints _ _)
    (r : t ≫ edgeRestriction C 0 = g ≫ forgetEndpoints _ _)
    (d : t ≫ edgeRestriction C 1 = k ≫ forgetEndpoints _ _) :
    homMk (family f) ≫ homMk (family g) = homMk (family k) := by
  apply homMk_comp_homMk
  refine Edge.CompStruct.mk ((Pointwise.flip T C 2).symm t) ?_ ?_ ?_
  · rw [face_flip,l]; rfl
  · rw [face_flip,r]; rfl
  · rw [face_flip,d]; rfl

omit [C.Quasicategory] in
lemma Across.productEq {f : T ⟶ maps P} {g : T ⟶ maps Q} {t : T ⟶ Tri C}
    (h : Across a f g t) :
    homMk (family (SSet.const (X := T) a)) ≫ homMk (family (f ≫ embed P)) =
      homMk (family (g ≫ embed Q)) :=
  product _ _ _ t (by rw [h.1,const_comp]; rfl)
    (by rw [h.2.1,Category.assoc]) (by rw [h.2.2,Category.assoc])

lemma ofProduct {f : T ⟶ maps P} {g : T ⟶ maps Q}
    (e : homMk (family (SSet.const (X := T) a)) ≫ homMk (family (f ≫ embed P)) =
      homMk (family (g ≫ embed Q))) : ∃ t, Across a f g t := by
  obtain ⟨t⟩ := triangle _ _ _ e
  refine ⟨Pointwise.flip T C 2 t.simplex,?_,?_,?_⟩
  all_goals
    apply (Pointwise.flip T C 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply]
  · have ht := t.d₂
    unfold family at ht
    simp only [const_comp] at ht
    exact ht
  · exact t.d₀
  · exact t.d₁

def Mult (a : Vertex (mappingSpace w x)) (b : Vertex (mappingSpace x y))
    (c : Vertex (mappingSpace w y)) : Prop :=
  ∀ T : SSet.{v}, homMk (family (SSet.const (X := T) a)) ≫ homMk (family (SSet.const b)) =
    homMk (family (SSet.const c))

lemma times (a : Vertex (mappingSpace w x)) (b : Vertex (mappingSpace x y)) :
    ∃ c : Vertex (mappingSpace w y), Mult a b c ∧
      Nonempty ((arrow a).CompStruct (arrow b) (arrow c)) := by
  obtain ⟨t,l,r⟩ := Comparison.compose (SSet.const a.val.2) (SSet.const b.val.2)
    ((arrowEnds a MotMappingPointwise.pt).2.trans (arrowEnds b _).1.symm)
  let k := restrictTo (t ≫ edgeRestriction C 1)
    (by rw [(faceEnds t).1,l]; exact (arrowEnds a _).1)
    (by rw [(faceEnds t).2.1,r]; exact (arrowEnds b _).2)
  let c : Vertex (mappingSpace w y) := k.app _ PUnit.unit
  have d : t ≫ edgeRestriction C 1 = SSet.const c.val.2 := by
    change t ≫ edgeRestriction C 1 = SSet.const (X := MotMappingPointwise.pt)
      ((t ≫ edgeRestriction C 1).app _ PUnit.unit)
    rw [← const_comp,show SSet.const (X := MotMappingPointwise.pt) PUnit.unit = 𝟙 MotMappingPointwise.pt
      from SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  refine ⟨c,?_,pointTriangle t l r d⟩
  intro T
  apply product _ _ _ (toUnit T ≫ t)
  · rw [Category.assoc,l,comp_const,const_comp]; rfl
  · rw [Category.assoc,r,comp_const,const_comp]; rfl
  · rw [Category.assoc,d,comp_const,const_comp]; rfl

lemma trans {b : Vertex (mappingSpace w x)} {c : Vertex (mappingSpace w y)}
    {R : Vertex (mappingSpace w z) → Prop} (h : Mult b a c)
    (r : Restricts a P Q) (s : Restricts b Q R) : Restricts c P R := by
  obtain ⟨f,u,hf,hu⟩ := r
  obtain ⟨g,v,hg,hv⟩ := s
  have k := (hv.pre f).productEq
  rw [Category.comp_id] at k
  have m : ∃ t, Across c (𝟙 _) (f ≫ g) t := by
    apply ofProduct
    rw [← h,Category.assoc,hu.productEq,k]
  obtain ⟨t,ht⟩ := m
  have := mappingKan x z
  have := mappingKan y z
  have := mappingKan w z
  have := kan P
  have := kan Q
  have := kan R
  exact ⟨_,t,weakCompose hf hg,ht⟩

end Spaces

namespace TransferFinal
open Rows Spaces
variable {K F B E : Extension.SM.{u}}

lemma align (K : Extension.SM.{u}) :
    Extension.base K = underlying (Mot.Monoidal.ev.app _ (Named K.val)) := by
  refine Eq.trans ?_ (Inverse.obEq (Named K.val))
  unfold Inverse.Ob
  rw [fromName]

def first (a : Vertex (strong K F)) : Extension.base K ⟶ Extension.base F :=
  eqToHom (align K) ≫ MotCategories.Arrows.edgeMap ((arrow a).map Mot.Monoidal.ev) ≫ eqToHom (align F).symm

lemma reads (a : Vertex (strong K F)) : Underlying a (first a) := by
  change Mot.Monoidal.Realizes (SSet.yonedaEquiv (unname a.val.2 ≫ Mot.Monoidal.ev)) _
  rw [SSet.yonedaEquiv_comp]
  change Mot.Monoidal.Realizes (Mot.Monoidal.ev.app _ (readSimplex (SSet.const a.val.2))) _
  rw [← arrowRead]
  let e := (arrow a).map Mot.Monoidal.ev
  refine ⟨(congrArg underlying e.src_eq).trans (align K).symm,
    (congrArg underlying e.tgt_eq).trans (align F).symm,?_⟩
  unfold first MotCategories.Arrows.edgeMap
  simp only [← Category.assoc]
  simp only [Category.assoc,eqToHom_trans]
  rfl

lemma unique {a : Vertex (strong K F)} {f : Extension.base K ⟶ Extension.base F}
    (h : Underlying a f) : first a = f := by
  obtain ⟨s,t,rfl⟩ := h
  obtain ⟨s',t',e⟩ := reads a
  exact e.symm

lemma comp {a : Vertex (strong K F)} {b : Vertex (strong F B)}
    {c : Vertex (strong K B)} (s : (arrow a).CompStruct (arrow b) (arrow c)) :
    NaturallyEquivalent (first a ≫ first b) (first c) := by
  have r := natPre (eqToHom (align K)) (natPost (MotCategories.Arrows.edgeMap_comp (s.map Mot.Monoidal.ev))
    (eqToHom (align B).symm))
  simp only [first,Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp] at *
  exact r

lemma unc {A B X Y : SSet.{u}} (s : A = X) (t : B = Y) (f : A ⟶ B)
    (h : CategoricalEquivalence (eqToHom s.symm ≫ f ≫ eqToHom t)) : CategoricalEquivalence f := by
  subst X Y
  simpa using h

lemma good [Categories.{u+1}.Quasicategory]
    {j : ∀ i, value K.val i ⟶ value F.val i}
    (h : Raised.Compatible K.val F.val j) (he : ∀ i, CategoricalEquivalence (j i)) :
    Good (arrow (Strict.strongMap h)).edge := by
  rw [arrowRead]
  change Good (SSet.yonedaEquiv (unname (Named (curry (Strict.prism h)))))
  rw [fromName]
  apply Pointwise.detect
  intro i
  obtain ⟨⟨n⟩,rfl⟩ := nerveEquiv.symm.surjective i
  apply MotCategories.Arrows.of_equivalence
  rw [← SSet.yonedaEquiv_comp]
  obtain ⟨s,t,e⟩ := Strict.evaluated h n
  apply unc s t
  have k := he n
  rw [← e] at k
  exact k

def finite (a : Vertex (strong K F)) := ∃ f, Underlying a f ∧ FinitePreserving f
def pres (a : Vertex (strong K F)) := ∃ f, Underlying a f ∧ Relations.Preserves.{u+1,u} f

lemma selectedIff (a : Vertex (strong K F)) : finite a ↔ FinitePreserving (first a) := by
  constructor
  · rintro ⟨f,h,hf⟩
    rwa [unique h]
  · exact fun hf => ⟨_,reads a,hf⟩

lemma quasi (K : Extension.SM.{u}) : (Extension.base K).Quasicategory :=
  ((K.val.app (op ⦋0⦌) (nerveEquiv.symm (⟨1⟩ : PointedArity.{u+2}))).ob 0).property

lemma orig (a : Vertex (strong F B)) (E : Extension.SM.{u}) :
    StrongRestriction a E ↔ Restricts a (pres (F := E)) finite := by
  constructor
  · rintro ⟨r,t,w,s,l,k⟩
    exact ⟨r,t,w,s,by rw [Category.id_comp]; exact l,k⟩
  · rintro ⟨r,t,w,s,l,k⟩
    rw [Category.id_comp] at l
    exact ⟨r,t,w,s,l,k⟩

theorem transport [Categories.{u+1}.Quasicategory] :
    Raised.RestrictionTransport.{u} := by
  intro K F B j h he a f ha hr
  let b : Vertex (strong K F) := Strict.strongMap h
  have hb : first b = j 1 := unique (Strict.strong h)
  obtain ⟨c,hc,⟨s⟩⟩ := Spaces.times b a
  have hh := comp s
  rw [hb,unique ha] at hh
  refine ⟨c,first c,reads c,⟨hh.some.symm⟩,?_⟩
  intro E hE
  apply (orig c E).mpr
  apply Spaces.trans hc ((orig a E).mp (hr E hE))
  apply Spaces.viaEquivalence (good h he)
  intro p q r
  have eq := comp r
  rw [hb] at eq
  have := quasi K
  have := quasi F
  have := quasi E
  rw [selectedIff,selectedIff,← Finite.along eq,Finite.pre _ _ (he 1)]

end TransferFinal

theorem compactModel_conditional : Mot.InversionCompactModel.Expected.compactModel.{u} := by
  have : Categories.{u+1}.Quasicategory := MotCategoriesQuasi.quasi
  exact Raised.assemble TransferFinal.transport

end GeoVolumeTwo.MotInversionCompactModel

universe v8_closure_5237591fe521431f_u0
theorem _root_.«GeoVolumeTwo».«MotInversionCompactModel».«compactModel» : _root_.«GeoVolumeTwo».«Mot».«InversionCompactModel».«Expected».«compactModel».{v8_closure_5237591fe521431f_u0} :=
  @_root_.«GeoVolumeTwo».«MotInversionCompactModel».«compactModel_conditional».{v8_closure_5237591fe521431f_u0}
