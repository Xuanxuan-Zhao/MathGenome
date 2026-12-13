import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInverseLargeExtensions
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingUniversal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingEnriched
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInversePatchEncode
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInversePatchDecode

/-!
# Extending the universal property of tensor inversion to larger universes

A boundary in the extension space can be described by a family of composition
triangles and a path from the composite to the given functor. The equivalence
in `triangleCriterion` allows the triangles to vary with the boundary.

For each boundary, `Prism.chooseComparison` finds a small Segal diagram
containing the required simplices. Closure under chosen inner horn fillers,
equivalence witnesses and Segal inverses allows the morphism spaces of the
original target to be large. The comparison restricts the given data to
the small diagram and extends a filler back, fixing the original boundary.

The transfer uses the patch conversions at both universe levels. The small
extension property itself is a hypothesis of the transfer.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotInverseLargeExtensions
open Mot Mot.MappingUniversal MotMappingCore MotMappingCore.Pointwise
open MotMappingCore.Pointwise.Comparison MotKan SSet
variable {C X Y T U : SSet.{u}}
lemma namedEnd (a : Relations.Arrow C) (k : Fin 2) :
    (evalAt C 1 k).app _ (Named (SSet.yonedaEquiv.symm a)) = C.δ k.rev a := by
  change ((name (SSet.yonedaEquiv.symm a) ≫ evalAt C 1 k).app (Opposite.op ⦋0⦌) PUnit.unit) = _
  rw [← end_uncurry,name,uncurry_curry]
  have w : SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.const 1 k (Opposite.op ⦋0⦌)) =
      SimplexCategory.δ k.rev := by
    ext j
    fin_cases j
    fin_cases k <;> rfl
  change C.map (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.const 1 k (Opposite.op ⦋0⦌))).op a = _
  rw [w]
  rfl


abbrev before (i : Relations.Arrow C) (G : Vertex C) := mappingSpace (C.δ 0 i) G
abbrev afterMap (i : Relations.Arrow C) (G : Vertex C) := mappingSpace (C.δ 1 i) G

variable {i : Relations.Arrow C} {G : Vertex C}

structure Spine (a : T ⟶ before i G) (t : T ⟶ Tri C) : Prop where
  left : t ≫ edgeRestriction C 2 = SSet.const (Named (SSet.yonedaEquiv.symm i))
  right : t ≫ edgeRestriction C 0 = a ≫ forgetEndpoints _ _

lemma Spine.pre {a : T ⟶ before i G} {t : T ⟶ Tri C} (s : Spine a t) (j : U ⟶ T) :
    Spine (j ≫ a) (j ≫ t) :=
  ⟨by rw [Category.assoc,s.left,comp_const],by rw [Category.assoc,s.right,Category.assoc]⟩

def diagMap {a : T ⟶ before i G} {t : T ⟶ Tri C} (s : Spine a t) :
    T ⟶ afterMap i G :=
  restrictTo (t ≫ edgeRestriction C 1)
    (by rw [(faceEnds t).1,s.left,const_comp,src,namedEnd]; rfl)
    (by rw [(faceEnds t).2.1,s.right,(MappingUniversal.mem a).2])

lemma diag_pre {a : T ⟶ before i G} {t : T ⟶ Tri C} (s : Spine a t) (j : U ⟶ T) :
    j ≫ diagMap s = diagMap (s.pre j) := mapExt rfl

lemma fillSpine [C.Quasicategory] (a : T ⟶ before i G) (j : U ⟶ T) [Mono j]
    (t : U ⟶ Tri C) (s : Spine (j ≫ a) t) :
    ∃ z : T ⟶ Tri C, Spine a z ∧ j ≫ z = t := by
  obtain ⟨z,l,r,e⟩ := liftSpine j (SSet.const (Named (SSet.yonedaEquiv.symm i)))
    (a ≫ forgetEndpoints _ _) t
    (by rw [const_comp,(MappingUniversal.mem a).1,tgt,namedEnd]; rfl)
    (by rw [s.left,comp_const]) (by rw [s.right,Category.assoc])
  exact ⟨z,⟨l,r⟩,e⟩

def PathTo (a : T ⟶ Y) (F : Vertex Y) (p : T ⟶ Arr Y) : Prop :=
  p ≫ src Y = a ∧ p ≫ tgt Y = SSet.const F

lemma PathTo.pre {a : T ⟶ Y} {F : Vertex Y} {p : T ⟶ Arr Y} (h : PathTo a F p)
    (j : U ⟶ T) : PathTo (j ≫ a) F (j ≫ p) :=
  ⟨by rw [Category.assoc,h.1],by rw [Category.assoc,h.2,comp_const]⟩

lemma movePath [Y.KanComplex] {a : T ⟶ Y} {F : Vertex Y} {p : T ⟶ Arr Y}
    (h : PathTo a F p) (b : T ⊗ Δ[1] ⟶ Y) (e : ι₀ ≫ b = a) :
    ∃ q : T ⊗ Δ[1] ⟶ Arr Y, PathTo b F q ∧ ι₀ ≫ q = p := by
  obtain ⟨q,w,l,r⟩ := pathExtension (endpoint T 0) (MotMappingEnriched.endpoint_anodyne T 0)
    b (SSet.const F) p (by rw [end_uncurry]; exact h.1.trans e.symm)
    (by rw [end_uncurry,comp_const]; exact h.2)
  rw [end_uncurry] at l r
  exact ⟨q,⟨l,r⟩,w⟩

lemma extendPath [Y.KanComplex] (D : T.Subcomplex) {b : T ⊗ Δ[1] ⟶ Y}
    {F : Vertex Y} (p : T ⟶ Arr Y) (q : (D : SSet) ⊗ Δ[1] ⟶ Arr Y)
    (h : PathTo (ι₁ ≫ b) F p) (k : PathTo ((D.ι ▷ _) ≫ b) F q)
    (e : ι₁ ≫ q = D.ι ≫ p) :
    ∃ z : T ⊗ Δ[1] ⟶ Arr Y, PathTo b F z ∧ (D.ι ▷ _) ≫ z = q := by
  have := endsFibration Y
  obtain ⟨z,_,l,r⟩ := prism D (ends (src Y) (tgt Y)) 1 p q (ends b (SSet.const F))
    (CartesianMonoidalCategory.hom_ext _ _ h.1 (h.2.trans (comp_const (endpoint T 1) F).symm))
    (CartesianMonoidalCategory.hom_ext _ _ k.1 (k.2.trans (comp_const (D.ι ▷ Δ[1]) F).symm)) e
  exact ⟨z,⟨congrArg (· ≫ fst _ _) r,congrArg (· ≫ snd _ _) r⟩,l⟩

lemma compareSpines [C.Quasicategory] {a : T ⟶ before i G} {s t : T ⟶ Tri C}
    (l : Spine a s) (r : Spine a t) :
    ∃ w : T ⊗ Δ[1] ⟶ Tri C, Spine (fst _ _ ≫ a) w ∧ ι₀ ≫ w = s ∧ ι₁ ≫ w = t := by
  have : Mono (T ◁ ∂Δ[1].ι) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y e
    have h := congrArg Prod.fst e
    have k := congrArg Prod.snd e
    exact Prod.ext h (Subtype.ext k)
  have h : Spine ((T ◁ ∂Δ[1].ι) ≫ fst _ _ ≫ a) (both s t) := by
    constructor
    · apply both_ext
      · exact l.left
      · exact r.left
    · apply both_ext
      · exact l.right
      · exact r.right
  obtain ⟨w,k,e⟩ := fillSpine _ _ _ h
  exact ⟨w,k,congrArg (ins T 0 ≫ ·) e,congrArg (ins T 1 ≫ ·) e⟩

lemma compareRelative [C.Quasicategory] (D : T.Subcomplex) {a : T ⟶ before i G}
    {s t : T ⟶ Tri C} (l : Spine a s) (r : Spine a t)
    {w : (D : SSet) ⊗ Δ[1] ⟶ Tri C} (k : Spine ((D.ι ▷ _) ≫ fst _ _ ≫ a) w)
    (e : ι₀ ≫ w = D.ι ≫ s) (f : ι₁ ≫ w = D.ι ≫ t) :
    ∃ z : T ⊗ Δ[1] ⟶ Tri C, Spine (fst _ _ ≫ a) z ∧
      ι₀ ≫ z = s ∧ ι₁ ≫ z = t ∧ (D.ι ▷ _) ≫ z = w := by
  let B := SSet.boundary.{u} 1
  let Q := Subcomplex.unionProd.isPushout D B
  have eq : (D.ι ▷ (B : SSet)) ≫ both s t = (D : SSet) ◁ B.ι ≫ w :=
    both_ext e.symm f.symm
  let u := Q.desc _ _ eq
  have left : Subcomplex.unionProd.ι₁ D B ≫ u = both s t := Q.inl_desc _ _ eq
  have right : Subcomplex.unionProd.ι₂ D B ≫ u = w := Q.inr_desc _ _ eq
  have h : Spine ((D.unionProd B).ι ≫ fst _ _ ≫ a) u := by
    constructor
    · apply Q.hom_ext
      · rw [← Category.assoc,left,comp_const]
        exact both_ext l.left r.left
      · rw [← Category.assoc,right,comp_const,k.left]
    · apply Q.hom_ext
      · rw [← Category.assoc,left,← Category.assoc,← Category.assoc,
          Subcomplex.unionProd.ι₁_ι]
        exact both_ext l.right r.right
      · rw [← Category.assoc,right,← Category.assoc,← Category.assoc,
          Subcomplex.unionProd.ι₂_ι,k.right]
  obtain ⟨z,hz,hzu⟩ := fillSpine _ _ _ h
  have m : (T ◁ B.ι) ≫ z = both s t := by
    rw [← Subcomplex.unionProd.ι₁_ι,Category.assoc,hzu,left]
  refine ⟨z,hz,congrArg (ins T 0 ≫ ·) m,congrArg (ins T 1 ≫ ·) m,?_⟩
  rw [← Subcomplex.unionProd.ι₂_ι,Category.assoc,hzu,right]

/-- Boundary problems retaining the triangle itself as part of the data. -/
def TriangleFill (i : Relations.Arrow C) (G : Vertex C) (F : Vertex (afterMap i G)) : Prop :=
  ∀ (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ before i G) (t : (∂Δ[n] : SSet) ⟶ Tri C)
    (s : Spine a t) (p : (∂Δ[n] : SSet) ⟶ Arr (afterMap i G)),
    PathTo (diagMap s) F p →
      ∃ (b : Δ[n] ⟶ before i G) (z : Δ[n] ⟶ Tri C) (k : Spine b z)
        (q : Δ[n] ⟶ Arr (afterMap i G)), PathTo (diagMap k) F q ∧
        ∂Δ[n].ι ≫ b = a ∧ ∂Δ[n].ι ≫ z = t ∧ ∂Δ[n].ι ≫ q = p

variable {r : before i G ⟶ afterMap i G} {F : Vertex (afterMap i G)}

lemma solveFixed (h : Contractible (paths r (SSet.const F))) {n : ℕ}
    (a : (∂Δ[n] : SSet) ⟶ before i G) (p : (∂Δ[n] : SSet) ⟶ Arr (afterMap i G))
    (e : PathTo (a ≫ r) F p) :
    ∃ (b : Δ[n] ⟶ before i G) (q : Δ[n] ⟶ Arr (afterMap i G)),
      PathTo (b ≫ r) F q ∧ ∂Δ[n].ι ≫ b = a ∧ ∂Δ[n].ι ≫ q = p := by
  obtain ⟨b,w⟩ := h n (pack a p e.1 (by rw [comp_const,e.2]))
  have k := endsOf b
  rw [comp_const] at k
  exact ⟨_,_,k,congrArg (· ≫ base _ _) w,congrArg (· ≫ leg _ _) w⟩

lemma diag_eq {a : T ⟶ before i G} {t : T ⟶ Tri C} (s : Spine a t)
    {q : T ⟶ afterMap i G} (h : t ≫ edgeRestriction C 1 = q ≫ forgetEndpoints _ _) :
    diagMap s = q := mapExt h

lemma diag_comp {a : T ⟶ before i G} {t : T ⟶ Tri C} (s : Spine a t)
    (j : U ⟶ T) {b : U ⟶ before i G} {v : U ⟶ Tri C} (l : Spine b v)
    (h : j ≫ t = v) : j ≫ diagMap s = diagMap l := by
  apply mapExt
  change (j ≫ t ≫ edgeRestriction C 1) = v ≫ edgeRestriction C 1
  rw [← Category.assoc,h]

lemma adjust [C.Quasicategory] (D : T.Subcomplex) {a : T ⟶ before i G}
    {s t : T ⟶ Tri C} (l : Spine a s) (r' : Spine a t)
    {w : (D : SSet) ⊗ Δ[1] ⟶ Tri C} (k : Spine ((D.ι ▷ _) ≫ fst _ _ ≫ a) w)
    (e : ι₀ ≫ w = D.ι ≫ s) (f : ι₁ ≫ w = D.ι ≫ t)
    {p : T ⟶ Arr (afterMap i G)} {q : (D : SSet) ⊗ Δ[1] ⟶ Arr (afterMap i G)}
    (h : PathTo (diagMap r') F p) (g : PathTo (diagMap k) F q)
    (u : ι₁ ≫ q = D.ι ≫ p) :
    ∃ m : T ⟶ Arr (afterMap i G), PathTo (diagMap l) F m ∧ D.ι ≫ m = ι₀ ≫ q := by
  have := mappingKan (C.δ 1 i) G
  obtain ⟨z,hz,z₀,z₁,zw⟩ := compareRelative D l r' k e f
  obtain ⟨v,hv,dv⟩ := extendPath D (b := diagMap hz) (F := F) p q
    (by rw [diag_comp hz _ r' z₁]; exact h)
    (by rw [diag_comp hz _ k zw]; exact g) u
  refine ⟨ι₀ ≫ v,?_,by rw [← ι₀_comp_assoc,dv]⟩
  rw [← diag_comp hz _ l z₀]
  exact hv.pre _

lemma triangleOfFixed [C.Quasicategory] (hr : Relations.Restriction i G r)
    (h : Contractible (paths r (SSet.const F))) : TriangleFill i G F := by
  obtain ⟨c,c₂,c₀,c₁⟩ := hr
  have sc (T : SSet) (a : T ⟶ before i G) : Spine a (a ≫ c) :=
    ⟨by rw [Category.assoc,c₂,comp_const],by rw [Category.assoc,c₀]⟩
  have dc (T : SSet) (a : T ⟶ before i G) : diagMap (sc T a) = a ≫ r :=
    diag_eq _ (by rw [Category.assoc,c₁,Category.assoc])
  have := mappingKan (C.δ 1 i) G
  intro n a t s p hp
  obtain ⟨w,kw,w₀,w₁⟩ := compareSpines s (sc _ a)
  obtain ⟨q,hq,q₀⟩ := movePath hp (diagMap kw) (diag_comp kw _ s w₀)
  have hq₁ := hq.pre ι₁
  rw [diag_comp kw _ (sc _ a) w₁,dc] at hq₁
  obtain ⟨b,v,hv,ba,vq⟩ := solveFixed h a _ hq₁
  obtain ⟨z,hz,zt⟩ := fillSpine b ∂Δ[n].ι t (by rw [ba]; exact s)
  have kw' : Spine ((∂Δ[n].ι ▷ _) ≫ fst _ _ ≫ b) w := by
    change Spine (fst _ _ ≫ ∂Δ[n].ι ≫ b) w
    rw [ba]; exact kw
  rw [← dc] at hv
  obtain ⟨m,hm,em⟩ := adjust (SSet.boundary n) hz (sc _ b) kw'
    (w₀.trans zt.symm) (by rw [w₁,← Category.assoc,ba]) hv
    (q := q) (by rw [diag_eq kw' (q := diagMap kw) rfl]; exact hq) vq.symm
  exact ⟨b,z,hz,m,hm,ba,zt,em.trans q₀⟩

lemma fixedOfTriangle [C.Quasicategory] (hr : Relations.Restriction i G r)
    (h : TriangleFill i G F) : Contractible (paths r (SSet.const F)) := by
  obtain ⟨c,c₂,c₀,c₁⟩ := hr
  have sc (T : SSet) (a : T ⟶ before i G) : Spine a (a ≫ c) :=
    ⟨by rw [Category.assoc,c₂,comp_const],by rw [Category.assoc,c₀]⟩
  have dc (T : SSet) (a : T ⟶ before i G) : diagMap (sc T a) = a ≫ r :=
    diag_eq _ (by rw [Category.assoc,c₁,Category.assoc])
  intro n d
  let a := d ≫ base _ _
  let p := d ≫ leg _ _
  have hp := endsOf d
  rw [comp_const] at hp
  obtain ⟨b,z,k,q,hq,ba,zt,qp⟩ := h n a _ (sc _ a) p (by rw [dc]; exact hp)
  let j := (SSet.boundary.{u} n).ι
  let m := fst (∂Δ[n] : SSet) (Δ[1] : SSet.{u})
  have kw : Spine ((j ▷ _) ≫ fst _ _ ≫ b) (m ≫ a ≫ c) := by
    change Spine (m ≫ j ≫ b) _
    rw [show j ≫ b = a from ba]
    exact (sc _ a).pre m
  have g : PathTo (diagMap kw) F (m ≫ p) := by
    rw [diag_eq kw (q := m ≫ a ≫ r) (by simp only [Category.assoc,c₁])]
    exact PathTo.pre hp m
  obtain ⟨v,hv,dv⟩ := adjust (SSet.boundary n) (sc _ b) k kw
    (by rw [← Category.assoc _ b c,ba]; rfl) (by rw [zt]; rfl) hq g qp.symm
  rw [dc] at hv
  refine ⟨pack b v hv.1 (by rw [comp_const,hv.2]),over_ext ?_ ?_⟩
  · exact ba
  · exact dv

theorem independent [C.Quasicategory] {r' : before i G ⟶ afterMap i G}
    (hr : Relations.Restriction i G r) (hr' : Relations.Restriction i G r') :
    Contractible (paths r (SSet.const F)) ↔ Contractible (paths r' (SSet.const F)) :=
  ⟨fun h => fixedOfTriangle hr' (triangleOfFixed hr h),
    fun h => fixedOfTriangle hr (triangleOfFixed hr' h)⟩

lemma restrictionExists [C.Quasicategory] (i : Relations.Arrow C) (G : Vertex C) :
    ∃ r, Relations.Restriction i G r := by
  let a := 𝟙 (before i G)
  obtain ⟨t,l,k⟩ := Comparison.compose (SSet.const (Named (SSet.yonedaEquiv.symm i)))
    (a ≫ forgetEndpoints _ _)
    (by rw [const_comp,(MappingUniversal.mem a).1,tgt,namedEnd]; rfl)
  have s : Spine a t := ⟨l,k⟩
  exact ⟨diagMap s,t,l,(by rw [k]; exact Category.id_comp _),rfl⟩

open Mot.Inverse Mot.Monoidal

def TriangleExtensions (i : Relations.Arrow Ambient.{u})
    (T : Vertex (Ob (Ambient.δ 1 i))) : Prop :=
  ∀ G : Vertex Ambient.{u}, Segal G → ∀ F, InvertsAt T F → TriangleFill i G F

theorem triangleCriterion (i : Relations.Arrow Ambient.{u})
    (T : Vertex (Ob (Ambient.δ 1 i))) : Extensions i T ↔ TriangleExtensions i T := by
  have : Categories.{u}.Quasicategory := MotCategoriesQuasi.quasi
  have : Ambient.{u}.Quasicategory := by unfold Ambient Mapping; infer_instance
  constructor
  · intro h G hG F hF
    obtain ⟨r,hr⟩ := restrictionExists i G
    exact triangleOfFixed hr (h G hG r hr F hF)
  · intro h G hG r hr F hF
    exact fixedOfTriangle hr (h G hG F hF)

end GeoVolumeTwo.MotInverseLargeExtensions

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe w
namespace GeoVolumeTwo.MotInverseLargeExtensions.Hull
open Mot MotMappingCore.Pointwise SSet
/-- A partially defined operation. A valid input tuple determines its witness. -/
structure Op (A : Type v) where
  slots : Type
  finite : Finite slots
  data : Type v
  read : data → slots → A
  unique : Function.Injective read
  out : data → A

variable {A : Type v} {I : Type w}

def Closed (S : Set A) (o : Op A) : Prop :=
  ∀ d : o.data, (∀ j, o.read d j ∈ S) → o.out d ∈ S

def add (o : Op A) (S : Set A) :=
  Set.range (fun x : { d : o.data // ∀ j, o.read d j ∈ S } => o.out x.val)

lemma smallAdd (o : Op A) (S : Set A) [Small.{u} S] : Small.{u} (add o S) := by
  let f : { d : o.data // ∀ j, o.read d j ∈ S } → (o.slots → S) :=
    fun d j => ⟨o.read d.val j,d.property j⟩
  have inj : Function.Injective f :=
    fun _ _ h => Subtype.ext (o.unique (funext fun j => congrArg Subtype.val (congrFun h j)))
  have := small_of_injective.{u} inj
  unfold add
  infer_instance

theorem close (ops : I → Op A) [Small.{u} I] (S : Set A) [Small.{u} S] :
    ∃ R : Set A, Small.{u} R ∧ S ⊆ R ∧ ∀ i, Closed R (ops i) := by
  let step := fun V : Set A => V ∪ ⋃ i, add (ops i) V
  let s := fun n : ℕ => step^[n] S
  have recu (n : ℕ) : s (n+1) = step (s n) := Function.iterate_succ_apply' step n S
  have mono : Monotone s := monotone_nat_of_le_succ fun n => by
    rw [recu]; exact Set.subset_union_left
  have sm : ∀ n, Small.{u} (s n) := by
    intro n
    induction n with
    | zero => exact ‹Small.{u} S›
    | succ n ih =>
      rw [recu]
      have : ∀ i, Small.{u} (add (ops i) (s n)) := fun i => smallAdd _ _
      unfold step
      infer_instance
  refine ⟨⋃ n, s n,by infer_instance,Set.subset_iUnion s 0,?_⟩
  intro i d h
  choose f hf using fun j => Set.mem_iUnion.mp (h j)
  have := (ops i).finite
  obtain ⟨n,hn⟩ := (Set.finite_range f).bddAbove
  apply Set.mem_iUnion.mpr
  refine ⟨n+1,?_⟩
  rw [recu]
  exact Or.inr (Set.mem_iUnion.mpr ⟨i,⟨⟨d,fun j =>
    mono (hn (Set.mem_range_self j)) (hf j)⟩,rfl⟩⟩)

variable (X : ℕ → InfinityCategory.{v})
abbrev Cell := Σ a : ℕ, Σ m : SimplexCategoryᵒᵖ, (X a).val.obj m
def tag (a : ℕ) {m : SimplexCategoryᵒᵖ} (x : (X a).val.obj m) : Cell X := ⟨a,m,x⟩

lemma tag_inj (a : ℕ) {m : SimplexCategoryᵒᵖ} : Function.Injective (tag X a (m := m)) := by
  intro x y h
  simpa [tag] using h

def unary (a b : ℕ) {m n : SimplexCategoryᵒᵖ} (f : (X a).val.obj m → (X b).val.obj n) :
    Op (Cell X) where
  slots := Unit
  finite := inferInstance
  data := (X a).val.obj m
  read x _ := tag X a x
  unique _ _ h := tag_inj X a (congrFun h ())
  out x := tag X b (f x)

def hornOp (a n : ℕ) (i : Fin (n+3)) (hi : 0 < i) (hl : i < Fin.last (n+2)) :
    Op (Cell X) where
  slots := {j : Fin (n+3) // j ≠ i}
  finite := inferInstance
  data := (Λ[n+2,i] : SSet) ⟶ (X a).val
  read d j := tag X a (d.app _ (horn.face i j.val j.property))
  unique d e h := horn.hom_ext d e fun j hj => tag_inj X a (congrFun h ⟨j,hj⟩)
  out d := by
    have := (X a).property
    exact tag X a (SSet.yonedaEquiv (Quasicategory.hornFilling hi hl d).choose)

open SSet.HomotopyCategory

lemma inverseFaces {C : SSet.{v}} [C.Quasicategory] {x : C _⦋1⦌} (h : Good x) :
    ∃ t u : C _⦋2⦌, C.δ 2 t = x ∧ C.δ 0 u = x ∧ C.δ 0 t = C.δ 2 u ∧
      C.δ 1 t = C.σ 0 (C.δ 1 x) ∧ C.δ 1 u = C.σ 0 (C.δ 0 x) := by
  unfold Good at h
  obtain ⟨d,hd⟩ := representative (inv (homMk (Edge.mk' x)))
  obtain ⟨t⟩ := triangle (Edge.mk' x) d (.id _) (by erw [hd,IsIso.hom_inv_id,homMk_id])
  obtain ⟨u⟩ := triangle d (Edge.mk' x) (.id _) (by erw [hd,IsIso.inv_hom_id,homMk_id])
  exact ⟨_,_,t.d₂,u.d₀,t.d₀.trans u.d₂.symm,t.d₁,u.d₁⟩

lemma goodOfFaces {C : SSet.{v}} {x : C _⦋1⦌} (t u : C _⦋2⦌)
    (l : C.δ 2 t = x) (r : C.δ 0 u = x) (e : C.δ 0 t = C.δ 2 u)
    (s : C.δ 1 t = C.σ 0 (C.δ 1 x)) (k : C.δ 1 u = C.σ 0 (C.δ 0 x)) :
    Good x := by
  let d := Edge.mk (C.δ 0 t) (x₀ := C.δ 0 x) (x₁ := C.δ 1 x)
    (by erw [← δ_comp_δ_apply (i := 0) (j := 1) (by decide) t,l])
    (by erw [← δ_comp_δ_apply (i := 0) (j := 0) (by decide) t,s]; exact δ_comp_σ_self_apply 0 _)
  have a : (Edge.mk' x).CompStruct d (.id _) := Edge.CompStruct.mk t l rfl s
  have b : d.CompStruct (Edge.mk' x) (.id _) := Edge.CompStruct.mk u e.symm r k
  exact ⟨homMk d,(homMk_comp_homMk a).trans (homMk_id _),
    (homMk_comp_homMk b).trans (homMk_id _)⟩

def inverseOp (a : ℕ) (b : Bool) : Op (Cell X) where
  slots := Unit
  finite := inferInstance
  data := {x : (X a).val _⦋1⦌ // Good x}
  read x _ := tag X a x.val
  unique _ _ h := Subtype.ext (tag_inj X a (congrFun h ()))
  out x := by
    have := (X a).property
    let h := inverseFaces x.property
    exact tag X a (if b then h.choose else h.choose_spec.choose)

abbrev MapIndex := Σ _ : ℕ, Σ m n : SimplexCategoryᵒᵖ, (m ⟶ n)
abbrev HornIndex := Σ _ : ℕ, Σ n : ℕ, {i : Fin (n+3) // 0 < i ∧ i < Fin.last (n+2)}

def structural : (MapIndex ⊕ HornIndex ⊕ (ℕ × Bool)) → Op (Cell X)
  | .inl ⟨a,_,_,f⟩ => unary X a a ((X a).val.map f)
  | .inr (.inl ⟨a,n,i⟩) => hornOp X a n i.val i.property.1 i.property.2
  | .inr (.inr (a,b)) => inverseOp X a b

variable {X} {S : Set (Cell X)}
def part (h : ∀ j, Closed S (structural X j)) (a : ℕ) : (X a).val.Subcomplex where
  obj m := {x | tag X a x ∈ S}
  map := by
    intro m n f x hx
    exact h (.inl ⟨a,m,n,f⟩) x (fun _ => hx)

lemma partQuasi (h : ∀ j, Closed S (structural X j)) (a : ℕ) :
    (part h a).toSSet.Quasicategory where
  hornFilling' n i d hi hl := by
    have := (X a).property
    let g := d ≫ (part h a).ι
    let w := Quasicategory.hornFilling hi hl g
    have c : Subcomplex.range w.choose ≤ part h a := by
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
      exact h (.inr (.inl ⟨a,n,i,hi,hl⟩)) g
        (fun j => (d.app _ (horn.face i j.val j.property)).property)
    refine ⟨Subcomplex.lift _ c, (cancel_mono (part h a).ι).mp ?_⟩
    rw [Category.assoc,Subcomplex.lift_ι]
    exact w.choose_spec

lemma partGood (h : ∀ j, Closed S (structural X j)) (a : ℕ)
    (x : (part h a).toSSet _⦋1⦌) (hx : Good x.val) : Good x := by
  have := (X a).property
  let w := inverseFaces hx
  have m (b : Bool) := h (.inr (.inr (a,b))) ⟨x.val,hx⟩ (fun _ => x.property)
  obtain ⟨l,r,e,s,k⟩ := w.choose_spec.choose_spec
  exact goodOfFaces ⟨w.choose,m true⟩ ⟨w.choose_spec.choose,m false⟩
    (Subtype.ext l) (Subtype.ext r) (Subtype.ext e) (Subtype.ext s) (Subtype.ext k)

theorem smallParts (extra : I → Op (Cell X)) [Small.{u} I] (seed : Set (Cell X))
    [Small.{u} seed] :
    ∃ (R : Set (Cell X)) (h : ∀ j, Closed R (structural X j)),
      seed ⊆ R ∧ (∀ i, Closed R (extra i)) ∧
      (∀ a m, Small.{u} ((part h a).toSSet.obj m)) ∧
      (∀ a, (part h a).toSSet.Quasicategory) ∧
      ∀ a (x : (part h a).toSSet _⦋1⦌), Good x.val → Good x := by
  obtain ⟨R,sm,le,cl⟩ := close.{u} (Sum.elim (structural X) extra) seed
  let h : ∀ j, Closed R (structural X j) := fun j => cl (.inl j)
  refine ⟨R,h,le,fun i => cl (.inr i),?_,partQuasi h,partGood h⟩
  intro a m
  let f : (part h a).toSSet.obj m → R := fun x => ⟨tag X a x.val,x.property⟩
  exact small_of_injective (f := f) fun x y e =>
    Subtype.ext (tag_inj X a (congrArg Subtype.val e))

end GeoVolumeTwo.MotInverseLargeExtensions.Hull
end
end

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u v w
namespace GeoVolumeTwo.MotInverseLargeExtensions
open Mot MotMappingCore.Pointwise SSet

structure Emb (A : SSet.{u}) (B : SSet.{v}) where
  app : ∀ m, A.obj m → B.obj m
  inj : ∀ m, Function.Injective (app m)
  nat : ∀ {m l} (f : m ⟶ l) (x : A.obj m), app _ (A.map f x) = B.map f (app _ x)
  reflect : ∀ e : A _⦋1⦌, Good (app _ e) → Good e

namespace Emb
variable {A A' : SSet.{u}} {B B' : SSet.{v}} (p : Emb A B) (q : Emb A' B')
    {m : SimplexCategory}

def Stable (f : Family m B B') : Prop :=
  ∀ (l : SimplexCategory) (a : l ⟶ m) (x : A.obj (op l)),
    ∃ y, q.app (op l) y = f.app _ (stdSimplex.objEquiv.symm a,p.app _ x)

def pull (f : Family m B B') (h : Stable p q f) : Family m A A' where
  app l := ↾fun z => (h l.unop (stdSimplex.objEquiv z.1) z.2).choose
  naturality := by
    intro l k a
    ext z
    apply q.inj _
    change q.app _ (h _ (stdSimplex.objEquiv ((stdSimplex.obj m).map a z.1))
      (A.map a z.2)).choose = q.app _ (A'.map a (h _ (stdSimplex.objEquiv z.1) z.2).choose)
    rw [q.nat, (h _ _ _).choose_spec,(h _ _ _).choose_spec,p.nat]
    exact NatTrans.naturality_apply f a ((stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.1),p.app _ z.2) : (stdSimplex.obj m ⊗ B).obj l)

lemma pull_app (f : Family m B B') (h : Stable p q f)
    {l : SimplexCategory} (a : l ⟶ m) (x : A.obj (op l)) :
    q.app _ ((pull p q f h).app _ (stdSimplex.objEquiv.symm a,x)) =
    f.app _ (stdSimplex.objEquiv.symm a,p.app _ x) :=
  (h _ _ x).choose_spec

lemma pull_core (f : Family m B B') (h : Stable p q f) (k : CoreFamily f) :
    CoreFamily (pull p q f h) := by
  intro e x
  apply q.reflect
  rw [pull_app]
  have a : p.app _ (A.σ 0 x) = B.σ 0 (p.app _ x) := p.nat _ _
  rw [a]
  exact k _ _

end Emb

namespace Descent
abbrev Simplex := CoherentSimplex SSet.Quasicategory.{u} true
variable {n l : SimplexCategory} {Y : Simplex.{v} n}
    {X : Index n → InfinityCategory.{u}} (p : ∀ i, Emb (X i).val (Y.ob i).val)

def Stable : Prop :=
  ∀ i j m s h, Emb.Stable (p i) (p j) (Y.act i j m s h)

def cut (h : Stable p) : Simplex.{u} n where
  ob := X
  act i j m s d := Emb.pull (p i) (p j) _ (h i j m s d)
  inv i j m s d _ := Emb.pull_core _ _ _ _ (Y.inv i j m s d rfl)
  natural := by
    intro i j m s d k a e
    ext r z
    apply (p j).inj
    obtain ⟨b,hb⟩ := stdSimplex.objEquiv.symm.surjective z.1
    change (p j).app _ ((Emb.pull (p i) (p j) _ (h i j k _ e)).app r (z.1,z.2)) =
      (p j).app _ ((Emb.pull (p i) (p j) _ (h i j m s d)).app r ((stdSimplex.map a).app r z.1,z.2))
    rw [← hb, Emb.pull_app, Y.natural _ _ _ _ d _ a e]
    exact (Emb.pull_app (p i) (p j) _ (h i j m s d) (b ≫ a) z.2).symm
  unit := by
    intro i m s d e x
    apply (p i).inj
    unfold run
    rw [Emb.pull_app]
    exact Y.unit i m s d e _
  comp := by
    intro i j k m s t r d g f e x
    apply (p k).inj
    unfold run
    rw [Emb.pull_app,Emb.pull_app,Emb.pull_app]
    exact Y.comp i j k m s t r d g f e _

def reindex (a : l ⟶ n) :
    ∀ i : Index l, Emb (X (a.toOrderHom i)).val ((Y.restrict a).ob i).val :=
  fun i => p (a.toOrderHom i)

lemma stableRestrict (h : Stable p) (a : l ⟶ n) :
    Stable (Y := Y.restrict a) (X := X ∘ a.toOrderHom) (reindex p a) :=
  fun _ _ _ _ d => h _ _ _ _ (admissible_image a d)

lemma cutRestrict (h : Stable p) (a : l ⟶ n) :
    (cut p h).restrict a =
      cut (Y := Y.restrict a) (X := X ∘ a.toOrderHom) (reindex p a) (stableRestrict p h a) := rfl

lemma cut_unique (h : Stable p) (Z : Simplex.{u} n) (e : Z.ob = X)
    (k : ∀ i j m s d (x : (Z.ob i).val.obj (op m)),
      (p j).app _ ((eqToHom (congrArg Subtype.val (congrFun e j))).app _
        (run (Z.act i j m s d) x)) = run (Y.act i j m s d)
          ((p i).app _ ((eqToHom (congrArg Subtype.val (congrFun e i))).app _ x))) :
    Z = cut p h := by
  subst X
  refine CoherentSimplex.ext_act rfl ?_
  apply heq_of_eq
  funext i j m s d
  ext r z
  apply (p j).inj
  let f := stdSimplex.objEquiv z.1
  have g : Admissible i j (s ∘ f.toOrderHom) :=
    ⟨d.1.comp f.toOrderHom.monotone, fun _ => d.2 _⟩
  have a := k i j r.unop _ g z.2
  rw [Z.natural _ _ _ _ d _ f g,Y.natural _ _ _ _ d _ f g] at a
  change (p j).app _ ((Z.act i j m s d).app r (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2)) =
    (Y.act i j m s d).app r (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),(p i).app r z.2) at a
  rw [Category.id_comp,show stdSimplex.objEquiv.{u}.symm f = z.1 from
    stdSimplex.objEquiv.symm_apply_apply _] at a
  exact a.trans (Emb.pull_app (p i) (p j) _ (h i j m s d) f z.2).symm

end Descent
namespace Emb
variable {B : SSet.{v}} {A : SSet.{u}}

lemma reflectGood (p : ∀ m, A.obj m → B.obj m)
    (inj : ∀ m, Function.Injective (p m))
    (nat : ∀ {m l} (f : m ⟶ l) (x : A.obj m), p _ (A.map f x) = B.map f (p _ x))
    [B.Quasicategory] (surj : Function.Surjective (p (op ⦋2⦌)))
    (e : A _⦋1⦌) (he : Good (p _ e)) : Good e := by
  obtain ⟨t,u,l,r,z,s,k⟩ := Hull.inverseFaces he
  obtain ⟨a,rfl⟩ := surj t
  obtain ⟨b,rfl⟩ := surj u
  have d {n : ℕ} (i : Fin (n+2)) (x : A _⦋n+1⦌) :
      p _ (A.δ i x) = B.δ i (p _ x) := nat _ _
  have g (x : Vertex A) : p _ (A.σ 0 x) = B.σ 0 (p _ x) := nat _ _
  apply Hull.goodOfFaces a b
  · exact inj _ ((d _ _).trans l)
  · exact inj _ ((d _ _).trans r)
  · apply inj _; rw [d,d,z]
  · apply inj _; rw [d,g,d,s]
  · apply inj _; rw [d,g,d,k]

def shrink (B : SSet.{v}) [B.Quasicategory] [FunctorToTypes.Small.{u} B] :
    Emb (FunctorToTypes.shrink.{u} B) B := by
  let p := fun m => (equivShrink.{u} (B.obj m)).symm
  let A := FunctorToTypes.shrink.{u} B
  have nat : ∀ {m l} (f : m ⟶ l) (x : A.obj m), p _ (A.map f x) = B.map f (p _ x) := by
    intro m l f x
    exact Equiv.symm_apply_apply _ _
  exact ⟨fun m => p m,fun m => (p m).injective,nat,
    reflectGood (A := A) (B := B) (fun m => p m) (fun m => (p m).injective) nat
      (p _).surjective⟩

def comp {C : SSet.{w}} (p : Emb A B) (q : Emb B C) : Emb A C where
  app m x := q.app m (p.app m x)
  inj m := (q.inj m).comp (p.inj m)
  nat f x := by rw [p.nat,q.nat]
  reflect e h := p.reflect e (q.reflect _ h)

lemma quasi (p : Emb A B) (surj : ∀ m, Function.Surjective (p.app m)) [B.Quasicategory] :
    A.Quasicategory where
  hornFilling' n i d hi hl := by
    let g : (Λ[n+2,i] : SSet.{v}) ⟶ B := {
      app m := ↾fun z => p.app m (d.app m ⟨⟨z.val.down⟩,z.property⟩)
      naturality := by
        intro m l f
        ext z
        exact (congrArg (p.app l) (NatTrans.naturality_apply d f
          ⟨⟨z.val.down⟩,z.property⟩)).trans (p.nat _ _) }
    obtain ⟨b,hb⟩ := Quasicategory.hornFilling hi hl g
    choose a ha using fun m (z : (Δ[n+2] : SSet.{u}).obj m) => surj m (b.app _ ⟨z.down⟩)
    refine ⟨{app m := ↾(a m), naturality := ?_},?_⟩
    · intro m l f
      ext z
      apply p.inj
      change p.app _ (a l _) = p.app _ (A.map f (a m z))
      rw [ha,p.nat,ha]
      exact NatTrans.naturality_apply b f ⟨z.down⟩
    · ext m z
      apply p.inj
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hb m)
        ⟨⟨z.val.down⟩,z.property⟩).trans (ha m z.val).symm

def smallModel (B : SSet.{v}) [B.Quasicategory] [FunctorToTypes.Small.{u} B] :
    InfinityCategory.{u} :=
  ⟨_,(shrink.{u,v} B).quasi fun m => (equivShrink.{u} (B.obj m)).symm.surjective⟩

end Emb

namespace Hull
variable {X : ℕ → InfinityCategory.{v}} {S : Set (Cell X)}
    (h : ∀ j, Closed S (structural X j))

def includePart (a : ℕ) : Emb (part h a).toSSet (X a).val where
  app _ x := x.val
  inj _ := Subtype.val_injective
  nat _ _ := rfl
  reflect := partGood h a

def model (sm : ∀ a, FunctorToTypes.Small.{u} (part h a).toSSet) (a : ℕ) :
    InfinityCategory.{u} :=
  let _ := partQuasi h a
  let _ := sm a
  Emb.smallModel (part h a).toSSet

def embed (sm : ∀ a, FunctorToTypes.Small.{u} (part h a).toSSet) (a : ℕ) :
    Emb (model h sm a).val (X a).val :=
  let _ := partQuasi h a
  let _ := sm a
  (Emb.shrink.{u,v} (part h a).toSSet).comp (includePart h a)

lemma range_embed (sm : ∀ a, FunctorToTypes.Small.{u} (part h a).toSSet) (a : ℕ)
    {m : SimplexCategoryᵒᵖ} (x : (X a).val.obj m) :
    (∃ y, (embed h sm a).app m y = x) ↔ tag X a x ∈ S := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ((equivShrink.{u} ((part h a).toSSet.obj m)).symm y).property
  · intro hx
    let _ := sm a
    let y : (part h a).toSSet.obj m := ⟨x,hx⟩
    exact ⟨equivShrink.{u} _ y,congrArg Subtype.val (Equiv.symm_apply_apply _ y)⟩
end Hull

namespace Diagram
open Descent Inverse Hull
abbrev Ar (n : SimplexCategory) := (nerve PointedArity.{u}).obj (op n)
variable (Y : MonoidalDiagram.{v})
def entries (a : ℕ) : InfinityCategory.{v} :=
  (Y.app (op ⦋0⦌) (nerveEquiv.symm (⟨a⟩ : PointedArity.{v+1}))).ob 0

variable {n : SimplexCategory}
def eval (a : Ar.{u} n) : Simplex.{v} n := Y.app _ (a ⋙ changeArity)

lemma atVertex (a : Ar.{u} n) (i : Index n) :
    (eval Y a).ob i = entries Y (a.obj i).size := by
  let t := SimplexCategory.const ⦋0⦌ n i
  have e := NatTrans.naturality_apply Y t.op (a ⋙ changeArity)
  have k : (nerve PointedArity.{v+1}).map t.op (a ⋙ changeArity) =
      nerveEquiv.symm ⟨(a.obj i).size⟩ := by
    apply nerveEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [k] at e
  exact congrArg (fun y : Simplex ⦋0⦌ => y.ob 0) e.symm

variable {X : ℕ → InfinityCategory.{u}} (p : ∀ a, Emb (X a).val (entries Y a).val)

def castEmb {B B' : InfinityCategory.{v}} {D : InfinityCategory.{u}}
    (e : B = B') (g : Emb D.val B.val) : Emb D.val B'.val := e ▸ g

lemma cutCongr {Z W : Simplex.{v} n} (e : Z = W)
    (D : Index n → InfinityCategory.{u}) (B : Index n → InfinityCategory.{v})
    (g : ∀ i, Emb (D i).val (B i).val)
    (l : ∀ i, B i = Z.ob i) (r : ∀ i, B i = W.ob i)
    (s : Descent.Stable (Y := Z) (X := D) (fun i => castEmb (l i) (g i)))
    (t : Descent.Stable (Y := W) (X := D) (fun i => castEmb (r i) (g i))) :
    cut (Y := Z) (X := D) _ s = cut (Y := W) (X := D) _ t := by
  subst W
  rfl

def atIndex (a : Ar.{w} n) (i : Index n) :
    Emb (X (a.obj i).size).val ((eval Y a).ob i).val :=
  castEmb (atVertex Y a i).symm (p (a.obj i).size)

def Objects (a : Ar.{w} n) (X : ℕ → InfinityCategory.{u}) : Index n → InfinityCategory.{u} :=
  fun i => X (a.obj i).size

def Stable : Prop :=
  ∀ n (a : Ar.{0} n), Descent.Stable (Y := eval Y a) (X := Objects a X) (atIndex Y p a)

def restrict (h : Stable Y p) : MonoidalDiagram.{u} where
  app n := ↾fun a =>
    let b : Ar.{0} n.unop := a ⋙ changeArity
    cut (Y := eval Y b) (X := Objects b X) (atIndex Y p b) (h _ b)
  naturality := by
    intro m n f
    ext a
    let b : Ar.{0} m.unop := a ⋙ changeArity
    let c := (nerve PointedArity.{0}).map f b
    have e : eval Y c = (eval Y b).restrict f.unop :=
      NatTrans.naturality_apply Y f (b ⋙ changeArity)
    change cut (Y := eval Y c) (X := Objects c X) (atIndex Y p c) (h _ c) =
      (cut (Y := eval Y b) (X := Objects b X) (atIndex Y p b) (h _ b)).restrict f.unop
    exact cutCongr e (Objects c X) (Objects c (entries Y))
      (fun i => p (c.obj i).size) (fun i => (atVertex Y c i).symm)
      (fun i => (atVertex Y b (f.unop.toOrderHom i)).symm)
      (h _ c) (stableRestrict (Y := eval Y b) (X := Objects b X) (atIndex Y p b) (h _ b) f.unop)

abbrev ActionIndex := Σ n : SimplexCategory, Σ _ : Ar.{0} n, Σ i j : Index n,
  Σ m : SimplexCategory, Σ _ : {s : Mot.Flag n m // Admissible i j s},
  Σ k : SimplexCategory, (k ⟶ m)

def actionAt (a : Ar.{0} n) (i j : Index n) (m : SimplexCategory) (s : Mot.Flag n m)
    (d : Admissible i j s) (k : SimplexCategory) (b : k ⟶ m) :
    (entries Y (a.obj i).size).val.obj (op k) → (entries Y (a.obj j).size).val.obj (op k) :=
  fun x => (eqToHom (congrArg Subtype.val (atVertex Y a j))).app _
    (((eval Y a).act i j m s d).app _ (stdSimplex.objEquiv.symm b,
      (eqToHom (congrArg Subtype.val (atVertex Y a i)).symm).app _ x))

def action : ActionIndex → Op (Cell (entries Y))
  | ⟨_,a,i,j,m,⟨s,d⟩,k,b⟩ => unary (entries Y) _ _ (actionAt Y a i j m s d k b)

lemma castEmb_app {B B' : InfinityCategory.{v}} {D : InfinityCategory.{u}}
    (e : B = B') (g : Emb D.val B.val) (m) (x) :
    (castEmb e g).app m x = (eqToHom (congrArg Subtype.val e)).app _ (g.app m x) := by
  subst B'; rfl

lemma stableOfClosed {S : Set (Cell (entries Y))}
    (h : ∀ j, Closed S (structural (entries Y) j))
    (sm : ∀ a, FunctorToTypes.Small.{u} (part h a).toSSet)
    (cl : ∀ i, Closed S (action Y i)) :
    Stable Y (X := model h sm) (embed h sm) := by
  intro n a i j m s d k b x
  let w := (embed h sm (a.obj i).size).app (op k) x
  have hw := (range_embed h sm _ w).mp ⟨x,rfl⟩
  have hw' : tag (entries Y) (a.obj j).size (actionAt Y a i j m s d k b w) ∈ S :=
    cl ⟨n,a,i,j,m,⟨s,d⟩,k,b⟩ w (fun _ => hw)
  obtain ⟨y,e⟩ := (range_embed h sm _ _).mpr hw'
  refine ⟨y,?_⟩
  unfold atIndex
  erw [castEmb_app,castEmb_app,e]
  unfold actionAt
  simp only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    eqToHom_trans,eqToHom_refl,NatTrans.id_app,ConcreteCategory.id_apply]
  rfl

theorem smallRestriction {I : Type w} [Small.{u} I]
    (seed : Set (Cell (entries Y))) [Small.{u} seed] (extra : I → Op (Cell (entries Y))) :
    ∃ (D : ℕ → InfinityCategory.{u}) (g : ∀ a, Emb (D a).val (entries Y a).val),
      Stable Y g ∧ ∃ R : Set (Cell (entries Y)), seed ⊆ R ∧ (∀ i, Closed R (extra i)) ∧
        ∀ a m (x : (entries Y a).val.obj m), tag (entries Y) a x ∈ R ↔
          ∃ y, (g a).app m y = x := by
  have : Small.{u} (ActionIndex ⊕ I) := small_of_surjective
    (Equiv.sumCongr (Equiv.refl ActionIndex) (equivShrink.{u} I).symm).surjective
  obtain ⟨R,h,le,cl,sm,_,_⟩ := smallParts.{u,v,w} (Sum.elim (action Y) extra) seed
  have sm' : ∀ a, FunctorToTypes.Small.{u} (part h a).toSSet := sm
  exact ⟨model h sm',embed h sm',stableOfClosed Y h sm' (fun i => cl (.inl i)),
    R,le,fun i => cl (.inr i),fun a _ x => (range_embed h sm' a x).symm⟩

end Diagram
end GeoVolumeTwo.MotInverseLargeExtensions
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v w
namespace GeoVolumeTwo.MotInverseLargeExtensions
open Mot MotMappingCore MotMappingCore.Pointwise SSet

namespace Witness
open SSet.HomotopyCategory
variable {A B : SSet.{u}} {f g : A ⟶ B}

def Valid (f g : A ⟶ B) (H : Family ⦋1⦌ A B) : Prop :=
  (∀ (l : SimplexCategory) (a : l ⟶ ⦋0⦌) (x : A.obj (op l)),
    H.app _ (stdSimplex.objEquiv.symm (a ≫ SimplexCategory.δ (1 : Fin 2)),x) = f.app _ x ∧
    H.app _ (stdSimplex.objEquiv.symm (a ≫ SimplexCategory.δ (0 : Fin 2)),x) = g.app _ x) ∧
  ∀ x : Vertex A, Good (run H (A.σ 0 x))

def track (e : (Mapping A B) _⦋1⦌) : Family ⦋1⦌ A B := (β_ _ _).hom ≫ Prism.un e

lemma atEnd_iff (e : (Mapping A B) _⦋1⦌) (i : Fin 2) :
    (Mapping A B).δ i e = Named f ↔
      ∀ (l : SimplexCategory) (a : l ⟶ ⦋0⦌) (x : A.obj (op l)),
        (track e).app _ (stdSimplex.objEquiv.symm (a ≫ SimplexCategory.δ i),x) = f.app _ x := by
  have z : Prism.un (Named f) = fst A Δ[0] ≫ f := by
    rw [Prism.un,yonedaEquiv_symm_zero,constName,uncurry_natural_left,name,uncurry_curry]
    rfl
  rw [← Prism.un_inj.eq_iff,Prism.un_face,z]
  constructor
  unfold track
  generalize Prism.un e = H
  · intro h l a x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op l))
      ((x,stdSimplex.objEquiv.symm a) : (A ⊗ Δ[0]).obj (op l))
  · intro h
    ext m x
    exact h m.unop (stdSimplex.objEquiv x.2) x.1

lemma point_iff (e : (Mapping A B) _⦋1⦌) :
    Point e ↔ ∀ x : Vertex A, Good (run (track e) (A.σ 0 x)) := by
  unfold Point
  apply forall_congr'
  intro x
  have h := congrArg SSet.yonedaEquiv (Prism.evaluate_un e x)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  unfold track
  generalize Prism.un e = H
  change Good (H.app _ (A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, stdSimplex.objEquiv.symm (𝟙 _))) ↔ _
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) from Subsingleton.elim _ _]
  rfl

lemma iff_valid [B.Quasicategory] : NaturallyEquivalent f g ↔ ∃ H, Valid f g H := by
  constructor
  · rintro ⟨i⟩
    obtain ⟨e,k⟩ := representative i.hom
    have hg : Good e.edge := (good_iff e).mpr (by rw [k]; exact ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩)
    refine ⟨track e.edge,fun l a x =>
      ⟨(atEnd_iff _ _).mp e.src_eq l a x,(atEnd_iff _ _).mp e.tgt_eq l a x⟩,?_⟩
    apply (point_iff _).mp
    exact fun x => good_map _ hg
  · rintro ⟨H,k,r⟩
    let e : (Mapping A B) _⦋1⦌ := SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ H))
    have he : track e = H := by
      rw [track,Prism.un,show e = _ from rfl,Equiv.symm_apply_apply,uncurry_curry]
      rfl
    have a : (Mapping A B).δ 1 e = Named f :=
      (atEnd_iff _ _).mpr (by rw [he]; exact fun l t x => (k l t x).1)
    have b : (Mapping A B).δ 0 e = Named g :=
      (atEnd_iff _ _).mpr (by rw [he]; exact fun l t x => (k l t x).2)
    have hg := Pointwise.detect e ((point_iff _).mpr (by rw [he]; exact r))
    let d := Edge.mk e a b
    have := (good_iff d).mp hg
    exact ⟨asIso (homMk d)⟩

variable {L R : SSet.{v}} (p : Emb L A) (q : Emb R B)

def Respects (u : L ⟶ R) (f : A ⟶ B) : Prop :=
  ∀ m x, q.app m (u.app m x) = f.app m (p.app m x)

lemma reduce [R.Quasicategory] {u v : L ⟶ R}
    (hu : Respects p q u f) (hv : Respects p q v g)
    {H : Family ⦋1⦌ A B} (h : Valid f g H) (s : Emb.Stable p q H) :
    NaturallyEquivalent u v := by
  apply iff_valid.mpr
  refine ⟨Emb.pull _ _ _ s,?_,?_⟩
  · intro l a x
    constructor
    · apply q.inj
      rw [Emb.pull_app,(h.1 l a _).1,hu]
    · apply q.inj
      rw [Emb.pull_app,(h.1 l a _).2,hv]
  · intro x
    apply q.reflect
    unfold run
    rw [Emb.pull_app,show p.app _ (L.σ 0 x) = A.σ 0 (p.app _ x) from p.nat _ _]
    exact h.2 _

def restrictMap (h : ∀ m x, ∃ y, q.app m y = f.app m (p.app m x)) : L ⟶ R where
  app m := ↾fun x => (h m x).choose
  naturality := by
    intro m n a
    ext x
    apply q.inj
    change q.app _ (h n (L.map a x)).choose = q.app _ (R.map a (h m x).choose)
    rw [q.nat,(h _ _).choose_spec,(h _ _).choose_spec,p.nat,NatTrans.naturality_apply]

structure InverseData (f : A ⟶ B) where
  inv : B ⟶ A
  left : Family ⦋1⦌ A A
  right : Family ⦋1⦌ B B
  hl : Valid (f ≫ inv) (𝟙 _) left
  hr : Valid (inv ≫ f) (𝟙 _) right

lemma existsData [A.Quasicategory] [B.Quasicategory] (h : CategoricalEquivalence f) :
    Nonempty (InverseData f) := by
  obtain ⟨g,l,r⟩ := h
  obtain ⟨a,s⟩ := iff_valid.mp l
  obtain ⟨b,t⟩ := iff_valid.mp r
  exact ⟨⟨g,a,b,s,t⟩⟩

lemma equivalence [L.Quasicategory] [R.Quasicategory] {u : L ⟶ R}
    (hu : Respects p q u f) (d : InverseData f)
    (h : ∀ m x, ∃ y, p.app m y = d.inv.app m (q.app m x))
    (hl : Emb.Stable p p d.left) (hr : Emb.Stable q q d.right) :
    CategoricalEquivalence u := by
  let v := restrictMap q p (f := d.inv) h
  have hv : Respects q p v d.inv := fun m x => (h m x).choose_spec
  unfold Respects at hu hv
  refine ⟨v,reduce p p ?_ (fun _ _ => rfl) d.hl hl,reduce q q ?_ (fun _ _ => rfl) d.hr hr⟩
  · intro m x
    simp only [NatTrans.comp_app,ConcreteCategory.comp_apply,hv,hu]
  · intro m x
    simp only [NatTrans.comp_app,ConcreteCategory.comp_apply,hu,hv]
end Witness

namespace Power
variable {A : SSet.{u}} {B : SSet.{v}} {n : ℕ}

def coord (A : SSet.{u}) (i : Fin n) : power A n ⟶ A where
  app _ := ↾fun t => t i
  naturality _ _ _ := rfl

lemma quasi (A : SSet.{u}) [A.Quasicategory] (n : ℕ) : (power A n).Quasicategory where
  hornFilling' m i p l r := by
    choose f h using fun j : Fin n => Quasicategory.hornFilling l r (p ≫ coord A j)
    refine ⟨{app a := ↾fun z j => (f j).app a z, naturality := ?_},?_⟩
    · intro a b g
      ext x
      funext j
      exact NatTrans.naturality_apply (f j) g x
    · ext a x
      funext j
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (h j) a) x

def emb (p : Emb A B) [A.Quasicategory] (n : ℕ) : Emb (power A n) (power B n) where
  app m x j := p.app m (x j)
  inj m _ _ h := funext fun j => p.inj m (congrFun h j)
  nat f x := funext fun j => p.nat f (x j)
  reflect e h := by
    have hx (j : Fin n) : Good (e j) := p.reflect _ (good_map (coord B j) h)
    choose t u k using fun j => Hull.inverseFaces (hx j)
    exact Hull.goodOfFaces t u (funext fun j => (k j).1) (funext fun j => (k j).2.1)
      (funext fun j => (k j).2.2.1) (funext fun j => (k j).2.2.2.1)
      (funext fun j => (k j).2.2.2.2)
end Power

namespace Diagram
open Descent Inverse Hull Witness
variable {Y : MonoidalDiagram.{v}} {X : ℕ → InfinityCategory.{u}}
    {p : ∀ a, Emb (X a).val (entries Y a).val}
    (h : Stable Y p)

lemma edgeRespects (f : Ar.{0} ⦋1⦌) (m : SimplexCategoryᵒᵖ)
    (x : (X (f.obj 0).size).val.obj m) :
    (p (f.obj 1).size).app _ ((edgeFunctor
      (cut (Y := eval Y f) (X := Objects f X) (atIndex Y p f) (h _ f))).app m x) =
    (eqToHom (congrArg Subtype.val (atVertex Y f 0)).symm ≫ edgeFunctor (eval Y f) ≫
      eqToHom (congrArg Subtype.val (atVertex Y f 1))).app m
        ((p (f.obj 0).size).app _ x) := by
  let s : Mot.Flag ⦋1⦌ ⦋0⦌ := fun _ => Set.univ
  have d : Admissible (0 : Index ⦋1⦌) 1 s :=
    ⟨monotone_const, fun _ => ⟨Set.mem_univ _,Set.mem_univ _,
      fun z _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩
  have k := Emb.pull_app _ _ _ (h _ f 0 1 ⦋0⦌ s d) (m.unop.const ⦋0⦌ 0) x
  unfold atIndex at k
  erw [castEmb_app,castEmb_app] at k
  have eq := congrArg ((eqToHom (congrArg Subtype.val (atVertex Y f 1))).app m) k
  simp only [← ConcreteCategory.comp_apply,← NatTrans.comp_app,eqToHom_trans,
    eqToHom_refl,NatTrans.id_app,ConcreteCategory.id_apply] at eq
  exact eq

lemma castEdge {A B : SSet.{v}} {z w : Simplex.{v} ⦋1⦌} (e : z = w)
    (s : (z.ob 0).val = A) (t : (z.ob 1).val = B)
    (s' : (w.ob 0).val = A) (t' : (w.ob 1).val = B) :
    eqToHom s.symm ≫ edgeFunctor z ≫ eqToHom t =
      eqToHom s'.symm ≫ edgeFunctor w ≫ eqToHom t' := by subst w; rfl

lemma changeEdge {a b : ℕ} (f : Fin a → Option (Fin b)) :
    (nerve.edgeMk (x := (⟨a⟩ : PointedArity.{u})) (y := ⟨b⟩) f).edge ⋙ changeArity =
    (nerve.edgeMk (x := (⟨a⟩ : PointedArity.{v})) (y := ⟨b⟩) f).edge :=
  ComposableArrows.ext₁ rfl rfl (by
    erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]; rfl)

def arEdge (n : ℕ) (f : Fin n → Option (Fin 1)) :=
  nerve.edgeMk (x := (⟨n⟩ : PointedArity.{v})) (y := ⟨1⟩) f

def operation (Y : MonoidalDiagram.{v}) (n : ℕ) (f : Fin n → Option (Fin 1)) :
    value Y n ⟶ value Y 1 :=
  let e := (arEdge n f).map Y
  eqToHom (congrArg underlying e.src_eq).symm ≫ edgeFunctor e.edge ≫
    eqToHom (congrArg underlying e.tgt_eq)

lemma operationRespects (n : ℕ) (f : Fin n → Option (Fin 1)) (m : SimplexCategoryᵒᵖ)
    (x : (X n).val.obj m) :
    (p 1).app m ((operation (restrict Y p h) n f).app m x) =
      (operation Y n f).app m ((p n).app m x) := by
  let a := (arEdge.{0} n f).edge
  let c := fun b : Ar.{0} ⦋1⦌ =>
    cut (Y := eval Y b) (X := Objects b X) (atIndex Y p b) (h _ b)
  have e : ((arEdge n f).map (restrict Y p h)).edge = c a :=
    congrArg c (changeEdge.{u+1,0} (a := n) (b := 1) f)
  have d : ((arEdge n f).map Y).edge = eval Y a :=
    congrArg (Y.app (op ⦋1⦌)) (changeEdge.{0,v+1} (a := n) (b := 1) f).symm
  have l : operation (restrict Y p h) n f = edgeFunctor (c a) := by
    exact castEdge e (congrArg underlying ((arEdge n f).map (restrict Y p h)).src_eq)
      (congrArg underlying ((arEdge n f).map (restrict Y p h)).tgt_eq) rfl rfl
  have r : operation Y n f = eqToHom (congrArg Subtype.val (atVertex Y a 0)).symm ≫
      edgeFunctor (eval Y a) ≫ eqToHom (congrArg Subtype.val (atVertex Y a 1)) :=
    castEdge d (congrArg underlying ((arEdge n f).map Y).src_eq)
      (congrArg underlying ((arEdge n f).map Y).tgt_eq) (congrArg Subtype.val (atVertex Y a 0)) (congrArg Subtype.val (atVertex Y a 1))
  erw [l,r]
  exact edgeRespects h a m x

lemma projectionRespects (n : ℕ) (i : Fin n) (m : SimplexCategoryᵒᵖ)
    (x : (X n).val.obj m) :
    (p 1).app m ((projection (restrict Y p h) n i).app m x) =
      (projection Y n i).app m ((p n).app m x) :=
  operationRespects h n (inert.{0} n i) m x

lemma segalRespects (n : ℕ) :
    let _ := (X 1).property
    Respects (p n) (Power.emb (p 1) n) (segalMap (restrict Y p h) n) (segalMap Y n) :=
  fun m x => funext fun i => projectionRespects h n i m x

def tuplesOp {D : ℕ → InfinityCategory.{v}} (n a : ℕ) (m : SimplexCategoryᵒᵖ)
    (f : (Fin n → (D 1).val.obj m) → (D a).val.obj m) : Op (Cell D) where
  slots := Fin n
  finite := inferInstance
  data := Fin n → (D 1).val.obj m
  read x i := tag D 1 (x i)
  unique _ _ h := funext fun i => tag_inj D _ (congrFun h i)
  out x := tag D a (f x)

abbrev Comparisons (Y : MonoidalDiagram.{v}) := ∀ n, InverseData (segalMap Y n)
abbrev Param := Σ l : SimplexCategory, (l ⟶ ⦋1⦌)
abbrev SegalIndex := ℕ × (SimplexCategoryᵒᵖ ⊕ Param ⊕ (Param × ℕ))

def comparisonOp (D : Comparisons Y) : SegalIndex → Op (Cell (entries Y))
  | (n,.inl m) => tuplesOp n n m ((D n).inv.app m)
  | (n,.inr (.inl ⟨l,b⟩)) => unary (entries Y) n n (m := op l) (n := op l)
      (fun x => (D n).left.app _ (stdSimplex.objEquiv.symm b,x))
  | (n,.inr (.inr (⟨l,b⟩,j))) => if h : j < n then
      tuplesOp n 1 (op l) (fun x => (D n).right.app _ (stdSimplex.objEquiv.symm b,x) ⟨j,h⟩)
    else unary (entries Y) n n (m := op l) (n := op l) id

lemma restrictedSegal (D : Comparisons Y) {R : Set (Cell (entries Y))}
    (cl : ∀ i, Closed R (comparisonOp D i))
    (hr : ∀ a m (x : (entries Y a).val.obj m), tag (entries Y) a x ∈ R ↔
          ∃ y, (p a).app m y = x) (n : ℕ) :
    CategoricalEquivalence (segalMap (restrict Y p h) n) := by
  have := (X 1).property
  have := (X n).property
  have := Power.quasi (X 1).val n
  have mem (a m) (x : (X a).val.obj m) : tag (entries Y) a ((p a).app m x) ∈ R :=
    (hr _ _ _).mpr ⟨_,rfl⟩
  apply Witness.equivalence _ _ (segalRespects h n) (D n)
  · intro m x
    exact (hr n m _).mp (cl (n,.inl m) (fun j => (p 1).app m (x j))
      (fun j => mem 1 m (x j)))
  · intro l b x
    exact (hr n _ _).mp (cl (n,.inr (.inl ⟨l,b⟩)) ((p n).app _ x) (fun _ => mem _ _ _))
  · intro l b x
    let w := fun j : Fin n => (p 1).app (op l) (x j)
    have hw (j : Fin n) : ∃ y, (p 1).app (op l) y =
        (D n).right.app _ (stdSimplex.objEquiv.symm b,w) j := by
      apply (hr 1 _ _).mp
      have z := cl (n,.inr (.inr (⟨l,b⟩,j.val)))
      simp only [comparisonOp,dite_eq_left j.isLt] at z
      exact z w (fun k => mem _ _ (x k))
    choose y hy using hw
    exact ⟨y,funext hy⟩

/-- Add the Segal inverses and the homotopies witnessing both composites to
the operations used to close the seed. These operations have finite arity. -/
theorem smallSegal {I : Type w} [Small.{u} I] (hy : ∀ n, CategoricalEquivalence (segalMap Y n))
    (seed : Set (Cell (entries Y))) [Small.{u} seed] (extra : I → Op (Cell (entries Y))) :
    ∃ (D : ℕ → InfinityCategory.{u}) (g : ∀ a, Emb (D a).val (entries Y a).val)
      (s : Stable Y g), (∀ n, CategoricalEquivalence (segalMap (restrict Y g s) n)) ∧
      ∃ R : Set (Cell (entries Y)), seed ⊆ R ∧ (∀ i, Closed R (extra i)) ∧
        ∀ a m (x : (entries Y a).val.obj m), tag (entries Y) a x ∈ R ↔
          ∃ y, (g a).app m y = x := by
  have d : Comparisons Y := by
    intro n
    have : (value Y n).Quasicategory := (entries Y n).property
    have : (power (value Y 1) n).Quasicategory :=
      @Power.quasi (value Y 1) (entries Y 1).property n
    exact (existsData (hy n)).some
  have : Small.{u} (SegalIndex ⊕ I) := small_of_surjective
    (Equiv.sumCongr (Equiv.refl SegalIndex) (equivShrink.{u} I).symm).surjective
  obtain ⟨A,g,s,R,le,cl,r⟩ := smallRestriction.{u,v,w} Y seed (Sum.elim (comparisonOp d) extra)
  exact ⟨A,g,s,restrictedSegal s d (fun i => cl (.inl i)) r,R,le,fun i => cl (.inr i),r⟩

end Diagram
end GeoVolumeTwo.MotInverseLargeExtensions
end

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotInverseLargeExtensions.Diagram
open Mot Mot.Inverse Hull SSet MotMappingCore.Pointwise SSet.HomotopyCategory

lemma sameEdge {C : SSet.{v}} [C.Quasicategory] {x y : Vertex C} (h : Same x y) :
    ∃ e : Edge x y, Good e.edge := by
  obtain ⟨i⟩ := h
  obtain ⟨e,k⟩ := representative i.hom
  exact ⟨e,(good_iff e).mpr (by rw [k]; exact ⟨i.inv,i.hom_inv_id,i.inv_hom_id⟩)⟩

lemma sameDown {A : SSet.{u}} {B : SSet.{v}} (p : Emb A B) {x y : Vertex A}
    {a b : Vertex B} (e : Edge a b) (he : Good e.edge)
    (l : p.app _ x = a) (r : p.app _ y = b)
    (h : ∃ z, p.app _ z = e.edge) : Same x y := by
  obtain ⟨z,hz⟩ := h
  have eq (i : Fin 2) : p.app _ (A.δ i z) = B.δ i e.edge := (p.nat _ _).trans
    (congrArg (B.δ i) hz)
  let d : Edge x y := Edge.mk z (p.inj _ ((eq 1).trans (e.src_eq.trans l.symm)))
    (p.inj _ ((eq 0).trans (e.tgt_eq.trans r.symm)))
  have := (good_iff d).mp (p.reflect z (by rw [hz]; exact he))
  exact ⟨asIso (homMk d)⟩

variable {Y : MonoidalDiagram.{v}}

/-- Finitely many witnesses suffice, even if the target has large hom spaces. -/
lemma inverseSeed {x : Vertex (value Y 1)} (h : Inverse.Invertible Y x) :
    ∃ S : Set (Cell (entries Y)), Small.{u} S ∧
    ∀ (D : ℕ → InfinityCategory.{u}) (p : ∀ a, Emb (D a).val (entries Y a).val)
      (s : Stable Y p), (∀ a m (v : (entries Y a).val.obj m),
        tag (entries Y) a v ∈ S → ∃ y, (p a).app m y = v) →
      ∀ u : Vertex (D 1).val, (p 1).app _ u = x → Inverse.Invertible (restrict Y p s) u := by
  have : (value Y 1).Quasicategory := (entries Y 1).property
  obtain ⟨y,e,⟨z,hz⟩,w,hx,hy,hw⟩ := h
  obtain ⟨a,ha⟩ := sameEdge hz
  obtain ⟨b,hb⟩ := sameEdge hx
  obtain ⟨c,hc⟩ := sameEdge hy
  obtain ⟨d,hd⟩ := sameEdge hw
  let t := tag (entries Y)
  let S : Set (Cell (entries Y)) :=
    {t 0 z,t 2 w,t 1 y,t 1 e,t 1 a.edge,t 1 b.edge,t 1 c.edge,t 1 d.edge}
  refine ⟨S,by unfold S; infer_instance,?_⟩
  intro D p s inc u hu
  obtain ⟨z',ez⟩ := inc 0 _ z (by simp [S,t])
  obtain ⟨w',ew⟩ := inc 2 _ w (by simp [S,t])
  obtain ⟨y',ey⟩ := inc 1 _ y (by simp [S,t])
  obtain ⟨e',ee⟩ := inc 1 _ e (by simp [S,t])
  refine ⟨y',e',⟨z',sameDown (p 1) a ha ?_ ee (inc 1 _ a.edge (by simp [S,t]))⟩,
    w',sameDown (p 1) b hb ?_ hu (inc 1 _ b.edge (by simp [S,t])),
    sameDown (p 1) c hc ?_ ey (inc 1 _ c.edge (by simp [S,t])),
    sameDown (p 1) d hd ?_ ee (inc 1 _ d.edge (by simp [S,t]))⟩
  · exact (operationRespects s 0 (fun _ => none) _ z').trans (congrArg ((unitMap Y).app _) ez)
  · exact (projectionRespects s 2 0 _ w').trans (congrArg ((projection Y 2 0).app _) ew)
  · exact (projectionRespects s 2 1 _ w').trans (congrArg ((projection Y 2 1).app _) ew)
  · exact (operationRespects s 2 (fun _ => some 0) _ w').trans
      (congrArg ((Monoidal.fold Y).app _) ew)

end GeoVolumeTwo.MotInverseLargeExtensions.Diagram
end

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotInverseLargeExtensions
open Mot MotMappingCore.Pointwise SSet

namespace Emb
variable {A D : SSet.{u}} {B E : SSet.{v}} (p : Emb A B) (q : Emb D E)

def Onto := ∀ m, Function.Surjective (p.app m)

lemma preserve [A.Quasicategory] (e : A _⦋1⦌) (he : Good e) : Good (p.app _ e) := by
  obtain ⟨a,b,l,r,k,t,s⟩ := Hull.inverseFaces he
  have d {n : ℕ} (i : Fin (n+2)) (x : A _⦋n+1⦌) :
      p.app _ (A.δ i x) = B.δ i (p.app _ x) := p.nat _ _
  have g (x : Vertex A) : p.app _ (A.σ 0 x) = B.σ 0 (p.app _ x) := p.nat _ _
  apply Hull.goodOfFaces (p.app _ a) (p.app _ b)
  · rw [← d,l]
  · rw [← d,r]
  · rw [← d,← d,k]
  · rw [← d,t,g,d]
  · rw [← d,s,g,d]

variable {m : SimplexCategory}
def Related (f : Family m A D) (g : Family m B E) : Prop :=
  ∀ (l : SimplexCategory) (a : l ⟶ m) (x : A.obj (op l)),
    q.app _ (f.app _ (stdSimplex.objEquiv.symm a,x)) =
      g.app _ (stdSimplex.objEquiv.symm a,p.app _ x)

lemma Related.run_eq {f : Family m A D} {g : Family m B E} (h : Related p q f g) x :
    q.app _ (run f x) = run g (p.app _ x) := h _ _ _

def back (s : Onto p) (l) (x : B.obj l) := (s l x).choose

lemma back_app (s : Onto p) (l) (x : B.obj l) : p.app l (p.back s l x) = x :=
  (s l x).choose_spec

def push (s : Onto p) (f : Family m A D) : Family m B E where
  app l := ↾fun z => q.app _ (f.app l (stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.1),
    p.back s l z.2))
  naturality := by
    intro l k a
    ext z
    have eq : p.back s k (B.map a z.2) = A.map a (p.back s l z.2) := by
      apply p.inj; rw [p.nat,back_app,back_app]
    change q.app _ (f.app k (stdSimplex.objEquiv.symm
      (stdSimplex.objEquiv ((stdSimplex.obj m).map a z.1)),p.back s k (B.map a z.2))) =
      E.map a (q.app _ (f.app l (_,p.back s l z.2)))
    rw [eq,← q.nat]
    exact congrArg (q.app _) (NatTrans.naturality_apply f a
      ((stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.1),p.back s l z.2) :
        (stdSimplex.obj m ⊗ A).obj l))

lemma related_push (s : Onto p) (f : Family m A D) : Related p q f (push p q s f) := by
  intro l a x
  have w : p.back s _ (p.app _ x) = x := p.inj _ (back_app _ _ _ _)
  change _ = q.app _ (f.app _ (stdSimplex.objEquiv.symm a,p.back s _ (p.app _ x)))
  rw [w]

lemma core_push [D.Quasicategory] (s : Onto p) (f : Family m A D) (h : CoreFamily f) :
    CoreFamily (push p q s f) := by
  intro a x
  obtain ⟨y,rfl⟩ := s _ x
  rw [← show p.app _ (A.σ 0 y) = B.σ 0 (p.app _ y) from p.nat _ _,
    ← related_push p q s f _ a]
  exact q.preserve _ (h a y)

end Emb

namespace Ascent
open Descent

/-- The last vertices of a mixed prism carry a fixed target diagram.
The earlier vertices are raised without adding simplices. -/
structure Frame {n : SimplexCategory} (X : Simplex.{u} n) (W : Simplex.{v} n)
    (Y : Index n → InfinityCategory.{v}) where
  p : ∀ i, Emb (X.ob i).val (Y i).val
  last : Index n → Prop
  up : ∀ {i j}, i ≤ j → last i → last j
  onto : ∀ i, ¬ last i → (p i).Onto
  q : ∀ i, last i → Emb (Y i).val (W.ob i).val
  full : ∀ i h, (q i h).Onto
  agree : ∀ i j m s d (hi : last i) (hj : last j),
    Emb.Related ((p i).comp (q i hi)) ((p j).comp (q j hj)) (X.act i j m s d) (W.act i j m s d)

namespace Frame
variable {n : SimplexCategory} {X : Simplex.{u} n} {W : Simplex.{v} n}
    {Y : Index n → InfinityCategory.{v}} (R : Frame X W Y)
    {i j : Index n} {m : SimplexCategory} {s : Mot.Flag n m}

lemma next (d : Admissible i j s) (h : R.last i) : R.last j :=
  R.up ((d.2 0).2.2 (d.2 0).1).2 h

open Classical in
def act (d : Admissible i j s) : Family m (Y i).val (Y j).val :=
  if h : R.last i then
    Emb.pull (R.q i h) (R.q j (R.next d h)) (W.act i j m s d)
      (fun _ _ _ => R.full j _ _ _)
  else Emb.push (R.p i) (R.p j) (R.onto i h) (X.act i j m s d)

lemma tail (d : Admissible i j s) (hi : R.last i) (hj : R.last j) :
    Emb.Related (R.q i hi) (R.q j hj) (R.act d) (W.act i j m s d) := by
  rw [act,dite_eq_left hi]
  exact fun _ _ _ => Emb.pull_app _ _ _ _ _ _

lemma small (d : Admissible i j s) :
    Emb.Related (R.p i) (R.p j) (X.act i j m s d) (R.act d) := by
  by_cases h : R.last i
  · intro l a x
    have k := R.next d h
    apply (R.q j k).inj
    rw [R.tail d h k l a]
    exact R.agree _ _ _ _ d h k l a x
  · rw [act,dite_eq_right h]
    exact Emb.related_push _ _ _ _

lemma core (d : Admissible i j s) : CoreFamily (R.act d) := by
  unfold act
  split
  · exact Emb.pull_core _ _ _ _ (W.inv _ _ _ _ d rfl)
  · have := (X.ob j).property
    exact Emb.core_push _ _ _ _ (X.inv _ _ _ _ d rfl)

lemma natural (d : Admissible i j s) {k : SimplexCategory} (a : k ⟶ m)
    (e : Admissible i j (s ∘ a.toOrderHom)) :
    R.act e = (stdSimplex.map a ▷ _) ≫ R.act d := by
  ext r z
  obtain ⟨b,hb⟩ := stdSimplex.objEquiv.symm.surjective z.1
  change (R.act e).app _ (z.1,z.2) = (R.act d).app _ ((stdSimplex.map a).app _ z.1,z.2)
  rw [← hb]
  change _ = (R.act d).app r (stdSimplex.objEquiv.symm (b ≫ a),z.2)
  by_cases h : R.last i
  · have t := R.next d h
    apply (R.q j t).inj
    rw [R.tail e h t _ b,R.tail d h t _ (b ≫ a),W.natural _ _ _ _ d _ a e]
    rfl
  · obtain ⟨x,hx⟩ := R.onto i h r z.2
    rw [← hx,← R.small e _ b,← R.small d _ (b ≫ a),X.natural _ _ _ _ d _ a e]
    rfl

def build : Simplex.{v} n where
  ob := Y
  act _ _ _ _ d := R.act d
  inv _ _ _ _ d _ := R.core d
  natural _ _ _ _ d _ a e := R.natural d a e
  unit := by
    intro i m s d e x
    by_cases h : R.last i
    · apply (R.q i h).inj
      rw [Emb.Related.run_eq _ _ (R.tail d h h),W.unit _ _ _ d e]
    · obtain ⟨y,rfl⟩ := R.onto i h _ x
      rw [← Emb.Related.run_eq _ _ (R.small d), X.unit _ _ _ d e]
  comp := by
    intro i j k m s t r d g f e x
    by_cases h : R.last i
    · have hj := R.next d h
      have hk := R.next g hj
      apply (R.q k hk).inj
      rw [Emb.Related.run_eq _ _ (R.tail f h hk),Emb.Related.run_eq _ _ (R.tail g hj hk),
        Emb.Related.run_eq _ _ (R.tail d h hj), W.comp _ _ _ _ _ _ _ d g f e]
    · obtain ⟨y,rfl⟩ := R.onto i h _ x
      rw [← Emb.Related.run_eq _ _ (R.small f),← Emb.Related.run_eq _ _ (R.small d),
        ← Emb.Related.run_eq _ _ (R.small g), X.comp _ _ _ _ _ _ _ d g f e]

lemma buildStable :
    Descent.Stable (Y := R.build) (X := X.ob) R.p :=
  fun _ _ _ _ d _ a x => ⟨_,R.small d _ a x⟩

lemma recover : cut (Y := R.build) (X := X.ob) R.p R.buildStable = X :=
  (cut_unique (Y := R.build) (X := X.ob) R.p R.buildStable X rfl
    (fun _ _ _ _ d x => R.small d _ (𝟙 _) x)).symm

def reindex {l : SimplexCategory} (a : l ⟶ n) :
    Frame (X.restrict a) (W.restrict a) (Y ∘ a.toOrderHom) where
  p i := R.p (a.toOrderHom i)
  last i := R.last (a.toOrderHom i)
  up h := R.up (a.toOrderHom.monotone h)
  onto i := R.onto (a.toOrderHom i)
  q i := R.q (a.toOrderHom i)
  full i := R.full (a.toOrderHom i)
  agree _ _ _ _ d := R.agree _ _ _ _ (admissible_image a d)

lemma build_reindex {l : SimplexCategory} (a : l ⟶ n) :
    R.build.restrict a = (R.reindex a).build := rfl

end Frame
end Ascent
end GeoVolumeTwo.MotInverseLargeExtensions
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotInverseLargeExtensions
open Mot Mot.Monoidal Mot.Inverse SSet Descent MotMappingCore.Pointwise

namespace Emb
variable {A : SSet.{u}} {B : SSet.{max u v}}

def liftAlong [B.Quasicategory] (h : SSet.uliftFunctor.{v,u}.obj A = B) : Emb A B := by
  subst B
  let p : ∀ m, A.obj m → (SSet.uliftFunctor.{v,u}.obj A).obj m := fun _ x => ULift.up x
  have inj : ∀ m, Function.Injective (p m) := fun _ _ _ e => congrArg ULift.down e
  exact ⟨p,inj,fun _ _ => rfl,reflectGood (A := A) (B := SSet.uliftFunctor.{v,u}.obj A)
    p inj (fun _ _ => rfl) (fun x => ⟨x.down,rfl⟩)⟩

lemma liftAlong_app [B.Quasicategory] (h : SSet.uliftFunctor.{v,u}.obj A = B)
    (m) (x) :
    (liftAlong h).app m x = (eqToHom h).app m (ULift.up x) := by subst B; rfl

lemma liftAlong_onto [B.Quasicategory] (h : SSet.uliftFunctor.{v,u}.obj A = B) :
    (liftAlong h).Onto := by subst B; exact fun _ x => ⟨x.down,rfl⟩

lemma relatedOfRun {n : SimplexCategory} {X : Simplex.{u} n} {Y : Simplex.{v} n}
    (p : ∀ i, Emb (X.ob i).val (Y.ob i).val)
    (h : ∀ i j m s d x, (p j).app _ (run (X.act i j m s d) x) =
      run (Y.act i j m s d) ((p i).app _ x)) (i j m s d) :
    Related (p i) (p j) (X.act i j m s d) (Y.act i j m s d) := by
  intro l f x
  have k : Admissible i j (s ∘ f.toOrderHom) :=
    ⟨d.1.comp f.toOrderHom.monotone,fun _ => d.2 _⟩
  have e := h i j l _ k x
  rw [X.natural _ _ _ _ d _ f k,Y.natural _ _ _ _ d _ f k] at e
  change (p j).app _ ((X.act i j m s d).app _ (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),x)) =
    (Y.act i j m s d).app _ (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),(p i).app _ x) at e
  rw [Category.id_comp] at e
  exact e

theorem lifted {n : SimplexCategory} {X : Simplex.{u} n} {Y : Simplex.{max u v} n}
    (w : LiftSimplex.{u,v} (n := n) X Y) :
    ∃ p : ∀ i, Emb (X.ob i).val (Y.ob i).val,
      (∀ i, (p i).Onto) ∧
      (∀ i, ∃ h : SSet.uliftFunctor.{v,u}.obj (X.ob i).val = (Y.ob i).val,
        ∀ m x, (p i).app m x = (eqToHom h).app m (ULift.up x)) ∧
      ∀ i j m s d, Related (p i) (p j) (X.act i j m s d) (Y.act i j m s d) := by
  obtain ⟨h,k⟩ := w
  have : ∀ i, (Y.ob i).val.Quasicategory := fun i => (Y.ob i).property
  refine ⟨fun i => liftAlong (h i),fun i => liftAlong_onto _,
    fun i => ⟨h i,liftAlong_app _⟩,relatedOfRun (X := X) (Y := Y) _ ?_⟩
  intro i j m s d x
  rw [liftAlong_app,liftAlong_app]
  exact k _ _ _ _ _ _

end Emb

namespace Prism
open GeoVolumeTwo.MotYonedaFree.Transport Diagram

def sample {n : SimplexCategory} (x : Ambient.{u}.obj (op n)) {m : SimplexCategory}
    (a : Ar.{0} m) (t : m ⟶ n) : Simplex.{u} m :=
  (uncurry (SSet.yonedaEquiv.symm x)).app _ (a ⋙ changeArity,stdSimplex.objEquiv.symm t)

lemma raised {i : Relations.Arrow Ambient.{u}} {j : Relations.Arrow Ambient.{max u v}}
    (h : Raises.{u,v} i j) {m : SimplexCategory} (a : Ar.{0} m) (t : m ⟶ ⦋1⦌) :
    LiftSimplex.{u,v} (n := m) (sample (n := ⦋1⦌) i a t) (sample (n := ⦋1⦌) j a t) :=
  h m (a ⋙ changeArity) t

lemma sample_map {n l m : SimplexCategory} (x : Ambient.{u}.obj (op n))
    (a : Ar.{0} m) (t : m ⟶ l) (f : l ⟶ n) :
    sample (Ambient.map f.op x) a t = sample x a (t ≫ f) := by
  unfold sample
  rw [← SSet.yonedaEquiv_symm_naturality_left, uncurry_natural_left]
  rfl

lemma sample_restrict {n l m : SimplexCategory} (x : Ambient.{u}.obj (op n))
    (a : Ar.{0} m) (t : m ⟶ n) (f : l ⟶ m) :
    (sample x a t).restrict f = sample x ((nerve PointedArity.{0}).map f.op a) (f ≫ t) := by
  unfold sample
  generalize uncurry (SSet.yonedaEquiv.symm x) = F
  exact (NatTrans.naturality_apply F f.op
    ((a ⋙ changeArity,stdSimplex.objEquiv.symm t) :
      (nerve PointedArity.{u+1} ⊗ stdSimplex.obj n).obj (op m))).symm

lemma sample_vertex {m : SimplexCategory} (x : Vertex Ambient.{u})
    (a : Ar.{0} m) (t : m ⟶ ⦋0⦌) :
    sample x a t = eval (unname x) a := by
  unfold sample eval unname
  rw [yonedaEquiv_symm_zero]
  have : t = m.const ⦋0⦌ 0 := Subsingleton.elim _ _
  subst t
  rfl

variable {n : SimplexCategory}
abbrev Panels (n : SimplexCategory) :=
  ∀ m, Ar.{0} m → (m ⟶ n) → Simplex.{u} m

def Compatible (F : Panels.{u} n) : Prop :=
  ∀ m a t l (f : l ⟶ m), (F m a t).restrict f =
    F l ((nerve PointedArity.{0}).map f.op a) (f ≫ t)

def assemble (F : Panels.{u} n) (h : Compatible F) : Ambient.{u}.obj (op n) :=
  SSet.yonedaEquiv (curry
    ({
      app m := ↾fun z => F m.unop (z.1 ⋙ changeArity) (stdSimplex.objEquiv z.2)
      naturality := by
        intro m l f
        ext z
        exact (h m.unop (z.1 ⋙ changeArity) (stdSimplex.objEquiv z.2) l.unop f.unop).symm } : nerve PointedArity.{u+1} ⊗ stdSimplex.obj n ⟶ Categories.{u}))

lemma sample_assemble (F : Panels.{u} n) (h : Compatible F) (m : SimplexCategory)
    (a : Ar.{0} m) (t : m ⟶ n) : sample (assemble F h) a t = F m a t := by
  rw [sample,assemble,Equiv.symm_apply_apply,uncurry_curry]
  rfl

lemma sample_ext {x y : Ambient.{u}.obj (op n)}
    (h : ∀ m (a : Ar.{0} m) (t : m ⟶ n), sample x a t = sample y a t) : x = y := by
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  ext m z
  exact h m.unop (z.1 ⋙ changeArity) (stdSimplex.objEquiv z.2)

def corner (x : Ambient.{u}.obj (op n)) (i : Index n) : Vertex Ambient.{u} :=
  Ambient.map (SimplexCategory.const ⦋0⦌ n i).op x

lemma sample_ob (x : Ambient.{u}.obj (op n)) {m : SimplexCategory}
    (a : Ar.{0} m) (t : m ⟶ n) (i : Index m) :
    (sample x a t).ob i = entries (unname (corner x (t.toOrderHom i))) (a.obj i).size := by
  let f := SimplexCategory.const ⦋0⦌ m i
  let b := (nerve PointedArity.{0}).map f.op a
  have k : f ≫ t = 𝟙 ⦋0⦌ ≫ SimplexCategory.const ⦋0⦌ n (t.toOrderHom i) := rfl
  have w := sample_restrict x a t f
  rw [k,← sample_map,sample_vertex] at w
  exact (congrArg (fun z : Simplex ⦋0⦌ => z.ob 0) w).trans
    (Diagram.atVertex (unname (corner x (t.toOrderHom i))) b 0)

lemma valueLift {i : Relations.Arrow Ambient.{u}} {j : Relations.Arrow Ambient.{max u v}}
    (h : Raises.{u,v} i j) (k : Fin 2) (a : ℕ) :
    SSet.uliftFunctor.{v,u}.obj (value (unname (Ambient.δ k i)) a) =
      value (unname (Ambient.δ k j)) a := by
  let b : Ar.{0} ⦋0⦌ := nerveEquiv.symm ⟨a⟩
  have w := raised h b (𝟙 _ ≫ SimplexCategory.δ k)
  rw [← sample_map,← sample_map,sample_vertex,sample_vertex] at w
  obtain ⟨e,_⟩ := w
  exact (congrArg (fun z => SSet.uliftFunctor.{v,u}.obj z.val)
    (Diagram.atVertex _ b 0).symm).trans
    ((e 0).trans (congrArg Subtype.val (Diagram.atVertex _ b 0)))
end Prism
end GeoVolumeTwo.MotInverseLargeExtensions
end

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u v w
namespace GeoVolumeTwo.MotInverseLargeExtensions
open Mot Mot.Inverse SSet Descent Hull Diagram
open GeoVolumeTwo.MotYonedaFree.Transport

namespace Mixed
variable {n : SimplexCategory}

structure Boundary (Y : MonoidalDiagram.{v}) (n : SimplexCategory) where
  arity : Ar.{0} n
  last : Index n → Prop
  up : ∀ {i j}, i ≤ j → last i → last j
  Z : Simplex.{v} n
  ends : ∀ i, last i → Z.ob i = entries Y (arity.obj i).size
  fixed : ∀ f : n ⟶ n, (∀ i, last (f.toOrderHom i)) →
    Z.restrict f = (eval Y arity).restrict f

namespace Boundary
variable {Y : MonoidalDiagram.{v}} (B : Boundary Y n)
    {i j : Index n} {m : SimplexCategory} {s : Mot.Flag n m}

abbrev Short : Prop :=
  ∀ i, ¬ B.last i → ∀ l, Small.{u} ((B.Z.ob i).val.obj l)

def retract (i : Index n) : n ⟶ n :=
  SimplexCategory.Hom.mk ⟨fun j => max i j,fun _ _ h => max_le_max le_rfl h⟩

lemma fixedFlag (d : Admissible i j s) :
    imageFlag (retract i) s = s := by
  funext b
  apply Set.ext
  intro x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change max i y ∈ s b
    rw [max_eq_right ((d.2 b).2.2 hy).1]; exact hy
  · intro hx
    exact ⟨x,hx,max_eq_right ((d.2 b).2.2 hx).1⟩

lemma actionCongr {L R : Simplex.{v} n} (e : L = R) (d : Admissible i j s)
    {A D : InfinityCategory.{v}} (l : L.ob i = A) (r : L.ob j = D)
    (l' : R.ob i = A) (r' : R.ob j = D) (k : SimplexCategory) (b : k ⟶ m)
    (x : A.val.obj (op k)) :
    (eqToHom (congrArg Subtype.val r)).app _
      ((L.act i j m s d).app _ (stdSimplex.objEquiv.symm b,
        (eqToHom (congrArg Subtype.val l).symm).app _ x)) =
    (eqToHom (congrArg Subtype.val r')).app _
      ((R.act i j m s d).app _ (stdSimplex.objEquiv.symm b,
        (eqToHom (congrArg Subtype.val l').symm).app _ x)) := by subst R; rfl

def targetAction (hi : B.last i) (hj : B.last j) (d : Admissible i j s)
    (k : SimplexCategory) (b : k ⟶ m)
    (x : (entries Y (B.arity.obj i).size).val.obj (op k)) :=
  (eqToHom (congrArg Subtype.val (B.ends j hj))).app _
      ((B.Z.act i j m s d).app _ (stdSimplex.objEquiv.symm b,
        (eqToHom (congrArg Subtype.val (B.ends i hi)).symm).app _ x))

lemma targetAction_eq (hi : B.last i) (hj : B.last j) (d : Admissible i j s)
    (k : SimplexCategory) (b : k ⟶ m)
    (x : (entries Y (B.arity.obj i).size).val.obj (op k)) :
    B.targetAction hi hj d k b x = actionAt Y B.arity i j m s d k b x := by
  let f := retract i
  have l : f.toOrderHom i = i := max_self _
  have r : f.toOrderHom j = j := max_eq_right ((d.2 0).2.2 (d.2 0).1).2
  have w := B.fixed f (fun a => B.up (show i ≤ max i a from le_max_left _ _) hi)
  have eq := actionCongr w d
    ((congrArg B.Z.ob l).trans (B.ends i hi)) ((congrArg B.Z.ob r).trans (B.ends j hj))
    ((congrArg (eval Y B.arity).ob l).trans (Diagram.atVertex Y B.arity i))
    ((congrArg (eval Y B.arity).ob r).trans (Diagram.atVertex Y B.arity j)) k b x
  dsimp only [CoherentSimplex.restrict] at eq
  have z : imageFlag f s = s := fixedFlag d
  suffices aux : ∀ (i' j' : Index n) (s' : Mot.Flag n m)
      (l' : i' = i) (r' : j' = j) (_ : s' = s) (d' : Admissible i' j' s'),
      (eqToHom (congrArg Subtype.val ((congrArg B.Z.ob r').trans (B.ends j hj)))).app _
        ((B.Z.act i' j' m s' d').app _ (stdSimplex.objEquiv.symm b,
          (eqToHom (congrArg Subtype.val ((congrArg B.Z.ob l').trans (B.ends i hi))).symm).app _ x)) =
      (eqToHom (congrArg Subtype.val ((congrArg (eval Y B.arity).ob r').trans
          (Diagram.atVertex Y B.arity j)))).app _
        (((eval Y B.arity).act i' j' m s' d').app _ (stdSimplex.objEquiv.symm b,
          (eqToHom (congrArg Subtype.val ((congrArg (eval Y B.arity).ob l').trans
            (Diagram.atVertex Y B.arity i))).symm).app _ x)) →
      B.targetAction hi hj d k b x = actionAt Y B.arity i j m s d k b x from
    aux _ _ _ l r z (admissible_image f d) eq
  rintro _ _ _ rfl rfl rfl _ eq
  exact eq

abbrev Inputs :=
  Σ i : {i // ¬ B.last i}, Σ j : {j // B.last j}, Σ m : SimplexCategory,
    Σ _ : {s : Mot.Flag n m // Admissible i.val j.val s},
    Σ k : SimplexCategory, Σ _ : k ⟶ m, (B.Z.ob i.val).val.obj (op k)

def output : B.Inputs → Cell (entries Y)
  | ⟨i,j,m,⟨s,d⟩,_k,b,x⟩ =>
    tag (entries Y) (B.arity.obj j.val).size
      ((eqToHom (congrArg Subtype.val (B.ends _ j.property))).app _
        ((B.Z.act i.val j.val m s d).app _ (stdSimplex.objEquiv.symm b,x)))

lemma smallOutput (h : B.Short.{u}) : Small.{u} (Set.range B.output) := by
  have : ∀ i : {i // ¬ B.last i}, ∀ k, Small.{u} ((B.Z.ob i.val).val.obj k) :=
    fun i => h i.val i.property
  have : Small.{u} B.Inputs := by unfold Inputs; infer_instance
  infer_instance

variable {D : ℕ → InfinityCategory.{u}} (g : ∀ a, Emb (D a).val (entries Y a).val)

def Matches {F : Index n → InfinityCategory.{u}}
    (p : ∀ i, Emb (F i).val (B.Z.ob i).val) : Prop :=
  (∀ i, ¬ B.last i → (p i).Onto) ∧
  ∀ i (hi : B.last i) m (z : (B.Z.ob i).val.obj m),
    (∃ x, (p i).app m x = z) ↔
      ∃ y, (g (B.arity.obj i).size).app m y =
        (eqToHom (congrArg Subtype.val (B.ends i hi))).app m z

lemma stable (st : Diagram.Stable Y g)
    (inc : ∀ a m (x : (entries Y a).val.obj m), tag (entries Y) a x ∈ Set.range B.output →
      ∃ y, (g a).app m y = x)
    {F : Index n → InfinityCategory.{u}}
    (p : ∀ i, Emb (F i).val (B.Z.ob i).val) (h : B.Matches g p) :
    Descent.Stable (Y := B.Z) (X := F) p := by
  intro i j m s d k b x
  by_cases hj : B.last j
  · apply (h.2 j hj _ _).mpr
    by_cases hi : B.last i
    · obtain ⟨y,hy⟩ := (h.2 i hi _ _).mp ⟨x,rfl⟩
      obtain ⟨z,hz⟩ := st n B.arity i j m s d k b y
      have w : (g (B.arity.obj j).size).app (op k) z =
          actionAt Y B.arity i j m s d k b ((g (B.arity.obj i).size).app _ y) := by
        unfold atIndex at hz
        erw [castEmb_app,castEmb_app] at hz
        have eq := congrArg ((eqToHom (congrArg Subtype.val
          (Diagram.atVertex Y B.arity j))).app (op k)) hz
        simp only [← ConcreteCategory.comp_apply,← NatTrans.comp_app,eqToHom_trans,
          eqToHom_refl,NatTrans.id_app,ConcreteCategory.id_apply] at eq
        exact eq
      rw [← B.targetAction_eq hi hj,hy] at w
      unfold targetAction at w
      simp only [← ConcreteCategory.comp_apply,← NatTrans.comp_app,eqToHom_trans,
        eqToHom_refl,NatTrans.id_app,ConcreteCategory.id_apply] at w
      exact ⟨z,w⟩
    · exact inc _ _ _ ⟨⟨⟨i,hi⟩,⟨j,hj⟩,m,⟨s,d⟩,k,b,(p i).app _ x⟩,rfl⟩
  · exact h.1 j hj _ _

end Boundary

theorem simultaneous {Y : MonoidalDiagram.{v}} {I : Type w} [Small.{u} I]
    (hy : ∀ n, CategoricalEquivalence (segalMap Y n))
    (seed : Set (Cell (entries Y))) [Small.{u} seed]
    (dim : I → SimplexCategory) (B : ∀ i, Boundary Y (dim i)) (hs : ∀ i, (B i).Short.{u}) :
    ∃ (D : ℕ → InfinityCategory.{u}) (g : ∀ a, Emb (D a).val (entries Y a).val)
      (st : Diagram.Stable Y g),
      (∀ n, CategoricalEquivalence (segalMap (Diagram.restrict Y g st) n)) ∧
      (∀ a m (x : (entries Y a).val.obj m), tag (entries Y) a x ∈ seed →
        ∃ y, (g a).app m y = x) ∧
      ∀ i (F : Index (dim i) → InfinityCategory.{u}) (p : ∀ j, Emb (F j).val ((B i).Z.ob j).val),
        (B i).Matches g p → Descent.Stable (Y := (B i).Z) (X := F) p := by
  have : ∀ i, Small.{u} (Set.range (B i).output) := fun i => (B i).smallOutput (hs i)
  let S := seed ∪ ⋃ i, Set.range (B i).output
  have : Small.{u} S := by unfold S; infer_instance
  obtain ⟨D,g,st,sg,R,le,_,hr⟩ := Diagram.smallSegal.{u,v,0} hy S
    (fun i : Empty => i.elim)
  exact ⟨D,g,st,sg,fun a m x h => (hr _ _ _).mp (le (Or.inl h)),
    fun i _ p => (B i).stable g st
      (fun _ _ _ h => (hr _ _ _).mp (le (Or.inr (Set.mem_iUnion.mpr ⟨i,h⟩)))) p⟩

end Mixed
end GeoVolumeTwo.MotInverseLargeExtensions
end

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u v w
namespace GeoVolumeTwo.MotInverseLargeExtensions
open Mot Mot.Inverse Mot.Monoidal SSet Descent Hull Diagram
open GeoVolumeTwo.MotYonedaFree.Transport

namespace Prism
variable {n l m : SimplexCategory}

lemma sample_constant (x : Vertex Ambient.{u}) (a : Ar.{0} m) (t : m ⟶ n) :
    sample (constant x n) a t = eval (unname x) a := by
  rw [constant,sample_map,sample_vertex]

namespace Tile
variable {D : Palette.{v}} (x : Tile D n)

lemma corner_eq (i : Index n) : corner x.val i = D (x.label i) := by
  have h := x.fixed ⦋0⦌ (SimplexCategory.const _ _ i) (x.label i) (fun _ => rfl)
  unfold constant at h
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _,op_id,
    CategoryTheory.Functor.map_id] at h
  exact h

lemma sample_entry (a : Ar.{0} m) (t : m ⟶ n) (i : Index m) :
    (sample x.val a t).ob i =
      entries (unname (D (x.label (t.toOrderHom i)))) (a.obj i).size := by
  rw [sample_ob,corner_eq]

lemma sample_fixed (a : Ar.{0} m) (t : m ⟶ n) (f : l ⟶ m) (k : Fin 3)
    (h : ∀ i, x.label (t.toOrderHom (f.toOrderHom i)) = k) :
    (sample x.val a t).restrict f = (eval (unname (D k)) a).restrict f := by
  rw [sample_restrict,← Category.id_comp (f ≫ t),← sample_map,x.fixed l (f ≫ t) k h]
  rw [sample_constant,← sample_constant (D k) a (𝟙 m),sample_restrict,sample_constant]

def panel (a : Ar.{0} m) (t : m ⟶ n) : Mixed.Boundary (unname (D 2)) m where
  arity := a
  last i := x.label (t.toOrderHom i) = 2
  up := by
    intro i j h e
    exact le_antisymm (Fin.le_last _) (e ▸ x.label.monotone (t.toOrderHom.monotone h))
  Z := sample x.val a t
  ends i e := by rw [sample_entry,e]
  fixed f := x.sample_fixed a t f 2

def ShortHeads (D : Palette.{v}) : Prop :=
  ∀ k, k ≠ 2 → ∀ b r, Small.{u} ((entries (unname (D k)) b).val.obj r)

lemma panelShort (a : Ar.{0} m) (t : m ⟶ n) (hs : ShortHeads.{u,v} D) :
    (x.panel a t).Short.{u} := by
  intro i h r
  change Small.{u} (((sample x.val a t).ob i).val.obj r)
  rw [sample_entry]
  exact hs _ h _ _

end Tile

abbrev Indexing (n : SimplexCategory) := Σ m : SimplexCategory, Ar.{0} m × (m ⟶ n)

theorem chooseTarget {D : Palette.{v}} {I : Type w} [Small.{u} I]
    (hs : Tile.ShortHeads.{u,v} D) (hy : Segal (D 2))
    (seed : Set (Cell (entries (unname (D 2))))) [Small.{u} seed]
    (d : I → SimplexCategory) (x : ∀ i, Tile D (d i)) :
    ∃ (A : ℕ → InfinityCategory.{u}) (g : ∀ a, Emb (A a).val (entries (unname (D 2)) a).val)
      (st : Diagram.Stable (unname (D 2)) g),
      (∀ n, CategoricalEquivalence (segalMap (Diagram.restrict _ g st) n)) ∧
      (∀ a m (z : (entries (unname (D 2)) a).val.obj m), tag _ a z ∈ seed →
        ∃ y, (g a).app m y = z) ∧
      ∀ i m (a : Ar.{0} m) (t : m ⟶ d i) (F : Index m → InfinityCategory.{u})
        (p : ∀ j, Emb (F j).val ((sample (x i).val a t).ob j).val),
        ((x i).panel a t).Matches g p →
          Descent.Stable (Y := sample (x i).val a t) (X := F) p := by
  let J := Σ i, Indexing (d i)
  let B := fun k : J => (x k.1).panel k.2.2.1 k.2.2.2
  obtain ⟨A,g,s,h,r,w⟩ := Mixed.simultaneous.{u,v,w} (I := J) (Y := unname (D 2)) hy seed
    (fun k => k.2.1) B (fun k => (x k.1).panelShort _ _ hs)
  exact ⟨A,g,s,h,r,fun i m a t => w ⟨i,m,a,t⟩⟩

def columns (D : Palette.{u}) (a : Ar.{0} m) (c : Index m → Fin 3) :
    Index m → InfinityCategory.{u} := fun i => entries (unname (D (c i))) (a.obj i).size

structure Comparison (C : Palette.{u}) (D : Palette.{v}) where
  incl : ∀ k b, Emb (entries (unname (C k)) b).val (entries (unname (D k)) b).val
  onto : ∀ k, k ≠ 2 → ∀ b, (incl k b).Onto
  exactOn : ∀ k, ∃ h : Diagram.Stable (unname (D k)) (incl k),
    Diagram.restrict _ _ h = unname (C k)

namespace Comparison
variable {C : Palette.{u}} {D : Palette.{v}} (P : Comparison C D)

def place (x : Tile D n) (a : Ar.{0} m) (t : m ⟶ n) (i : Index m) :
    Emb (columns C a (x.label ∘ t.toOrderHom) i).val ((sample x.val a t).ob i).val :=
  castEmb (x.sample_entry a t i).symm (P.incl _ _)

def Supported (x : Tile D n) : Prop :=
  ∀ m (a : Ar.{0} m) (t : m ⟶ n), Descent.Stable (Y := sample x.val a t)
    (X := columns C a (x.label ∘ t.toOrderHom)) (P.place x a t)

lemma supported_pre {x : Tile D n} (h : P.Supported x) (f : l ⟶ n) :
    P.Supported (x.pre f) := by
  intro m a t
  have aux {Z W : Simplex.{v} m} (e : Z = W) (X : Index m → InfinityCategory.{u})
      (Y : Index m → InfinityCategory.{v})
      (p : ∀ i, Emb (X i).val (Y i).val)
      (l : ∀ i, Y i = Z.ob i) (r : ∀ i, Y i = W.ob i)
      (s : Descent.Stable (Y := W) (X := X) (fun i => castEmb (r i) (p i))) :
      Descent.Stable (Y := Z) (X := X) (fun i => castEmb (l i) (p i)) := by
    subst W; exact s
  exact aux (sample_map x.val a t f) (columns C a (x.label ∘ (t ≫ f).toOrderHom))
    (columns D a (x.label ∘ (t ≫ f).toOrderHom))
    (fun i => P.incl _ _) (fun i => ((x.pre f).sample_entry a t i).symm)
    (fun i => (x.sample_entry a (t ≫ f) i).symm) (h _ a (t ≫ f))

def lowerPanels (x : Tile D n) (h : P.Supported x) : Panels.{u} n :=
  fun _ a t => cut (Y := sample x.val a t) (X := columns C a (x.label ∘ t.toOrderHom))
    (P.place x a t) (h _ a t)

lemma lowerCompatible (x : Tile D n) (h : P.Supported x) :
    Compatible (P.lowerPanels x h) := by
  intro m a t l f
  let b := (nerve PointedArity.{0}).map f.op a
  exact cutCongr (sample_restrict x.val a t f)
    (columns C b (x.label ∘ (f ≫ t).toOrderHom))
    (columns D b (x.label ∘ (f ≫ t).toOrderHom))
    (fun i => P.incl _ _) (fun i => (x.sample_entry a t (f.toOrderHom i)).symm)
    (fun i => (x.sample_entry b (f ≫ t) i).symm)
    (stableRestrict (Y := sample x.val a t) (X := columns C a (x.label ∘ t.toOrderHom))
      (P.place x a t) (h _ a t) f) (h _ b (f ≫ t))

lemma lowerConstant (x : Tile D n) (h : P.Supported x)
    (a : Ar.{0} m) (t : m ⟶ n) (k : Fin 3) (e : ∀ i, x.label (t.toOrderHom i) = k) :
    P.lowerPanels x h m a t = eval (unname (C k)) a := by
  obtain ⟨s,r⟩ := P.exactOn k
  have q : sample x.val a t = eval (unname (D k)) a := by
    simpa only [CoherentSimplex.restrict_id] using x.sample_fixed a t (𝟙 m) k e
  have aux (c : Index m → Fin 3) (w : ∀ i, c i = k)
      (l : ∀ i, (sample x.val a t).ob i = columns D a c i)
      (b : Descent.Stable (Y := sample x.val a t) (X := columns C a c)
        (fun i => castEmb (l i).symm (P.incl _ _))) :
      cut (Y := sample x.val a t) (X := columns C a c) _ b = eval (unname (C k)) a := by
    have : c = fun _ => k := funext w
    subst c
    rw [← r]
    exact cutCongr q (Objects a (entries (unname (C k)))) (Objects a (entries (unname (D k))))
      (fun i => P.incl _ _) (fun i => (l i).symm)
      (fun i => (Diagram.atVertex _ a i).symm) b (s _ a)
  exact aux _ e (x.sample_entry a t) (h _ a t)

def lower (x : Tile D n) (h : P.Supported x) : Tile C n where
  label := x.label
  val := assemble _ (P.lowerCompatible x h)
  fixed := by
    intro l f k e
    apply sample_ext
    intro m a t
    rw [sample_map,sample_assemble,sample_constant]
    exact P.lowerConstant x h a _ k (fun i => e (t.toOrderHom i))

lemma lower_pre (x : Tile D n) (h : P.Supported x) (f : l ⟶ n) :
    (P.lower (x.pre f) (P.supported_pre h f)).val = Ambient.map f.op (P.lower x h).val := by
  apply sample_ext
  intro m a t
  rw [sample_map]
  unfold lower
  dsimp only
  rw [sample_assemble,sample_assemble]
  exact cutCongr (sample_map x.val a t f)
    (columns C a (x.label ∘ (t ≫ f).toOrderHom)) (columns D a (x.label ∘ (t ≫ f).toOrderHom))
    (fun i => P.incl _ _) (fun i => ((x.pre f).sample_entry a t i).symm)
    (fun i => (x.sample_entry a (t ≫ f) i).symm) (P.supported_pre h f _ a t) (h _ a (t ≫ f))

lemma cancelCast {A B : SSet.{v}} (e : A = B) (d : B = A) (b) (x : A.obj b) :
    (eqToHom d).app b ((eqToHom e).app b x) = x := by subst B; rfl

lemma placement (x : Tile D n) (a : Ar.{0} m) (t : m ⟶ n) :
    (x.panel a t).Matches (P.incl 2) (F := columns C a (x.label ∘ t.toOrderHom))
      (P.place x a t) := by
  constructor
  · intro i hi b z
    let e := congrArg Subtype.val (x.sample_entry a t i)
    obtain ⟨y,hy⟩ := P.onto _ hi (a.obj i).size b ((eqToHom e).app _ z)
    refine ⟨y,?_⟩
    unfold place
    erw [castEmb_app,hy]
    exact cancelCast _ _ _ _
  · intro i hi b z
    have aux (k : Fin 3) (hk : k = 2)
        (l : (sample x.val a t).ob i = entries (unname (D k)) (a.obj i).size) :
        (∃ y, (castEmb l.symm (P.incl k (a.obj i).size)).app b y = z) ↔
        ∃ y, (P.incl 2 (a.obj i).size).app b y =
          (eqToHom (congrArg Subtype.val ((x.panel a t).ends i hi))).app b z := by
      subst k
      constructor
      · rintro ⟨y,rfl⟩
        refine ⟨y,?_⟩
        erw [castEmb_app]
        exact (cancelCast _ _ _ _).symm
      · rintro ⟨y,hy⟩
        refine ⟨y,?_⟩
        erw [castEmb_app,hy]
        exact cancelCast _ _ _ _
    exact aux _ hi (x.sample_entry a t i)

end Comparison
end Prism
end GeoVolumeTwo.MotInverseLargeExtensions
end

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v w
namespace GeoVolumeTwo.MotInverseLargeExtensions.Prism
open Mot Mot.Inverse Mot.Monoidal SSet Descent Hull Diagram
open GeoVolumeTwo.MotYonedaFree.Transport

lemma lift_cast {A A' : SSet.{u}} {B B' : SSet.{max u v}}
    (e : A = A') (r : B = B')
    (h : SSet.uliftFunctor.{v,u}.obj A = B) (l : SSet.uliftFunctor.{v,u}.obj A' = B')
    (m) (x : A.obj m) :
    (eqToHom r.symm).app m ((eqToHom l).app m (ULift.up ((eqToHom e).app m x))) =
      (eqToHom h).app m (ULift.up x) := by
  subst A' B' B
  rfl

lemma liftedCut {n : SimplexCategory} {X : Simplex.{u} n} {Y : Simplex.{max u v} n}
    (h : LiftSimplex.{u,v} (n := n) X Y)
    (A : Index n → InfinityCategory.{u}) (B : Index n → InfinityCategory.{max u v})
    (e : X.ob = A) (r : ∀ i, Y.ob i = B i)
    (p : ∀ i, Emb (A i).val (B i).val)
    (l : ∀ i, SSet.uliftFunctor.{v,u}.obj (A i).val = (B i).val)
    (eq : ∀ i m x, (p i).app m x = (eqToHom (l i)).app m (ULift.up x)) :
    ∃ s : Descent.Stable (X := A) (Y := Y) (fun i => castEmb (r i).symm (p i)),
      cut (X := A) (Y := Y) _ s = X := by
  obtain ⟨f,w⟩ := h
  have z (i) (m) (x : (X.ob i).val.obj m) :
      (castEmb (r i).symm (p i)).app m
          ((eqToHom (congrArg Subtype.val (congrFun e i))).app _ x) =
        (eqToHom (f i)).app _ (ULift.up x) := by
    rw [castEmb_app,eq]
    exact lift_cast _ (congrArg Subtype.val (r i)) _ _ m x
  have s : Descent.Stable (X := A) (Y := Y) (fun i => castEmb (r i).symm (p i)) := by
    intro i j m a d k b x
    let y := (Y.act i j m a d).app _ (stdSimplex.objEquiv.symm b,
      (castEmb (r i).symm (p i)).app _ x)
    have := (Y.ob j).property
    obtain ⟨t,ht⟩ := Emb.liftAlong_onto (f j) _ y
    rw [Emb.liftAlong_app] at ht
    exact ⟨_,(z j _ t).trans ht⟩
  refine ⟨s,(cut_unique _ _ X e ?_).symm⟩
  intro i j m a d x
  rw [z,z]; exact w _ _ _ _ _ _

variable {i : Relations.Arrow Ambient.{u}} {j : Relations.Arrow Ambient.{max u v}}
    (h : Raises.{u,v} i j)

def head (k : Fin 2) (a : ℕ) :
    Emb (entries (unname (Ambient.δ k i)) a).val (entries (unname (Ambient.δ k j)) a).val :=
  let _ := (entries (unname (Ambient.δ k j)) a).property
  Emb.liftAlong (valueLift h k a)

lemma head_app (k : Fin 2) (a : ℕ) (m) (x) :
    (head h k a).app m x = (eqToHom (valueLift h k a)).app m (ULift.up x) := by
  have := (entries (unname (Ambient.δ k j)) a).property
  exact Emb.liftAlong_app _ _ _

lemma head_onto (k : Fin 2) (a : ℕ) : (head h k a).Onto := by
  have := (entries (unname (Ambient.δ k j)) a).property
  exact Emb.liftAlong_onto _

lemma headExact (k : Fin 2) :
    ∃ s : Diagram.Stable (unname (Ambient.δ k j)) (head h k),
      Diagram.restrict _ _ s = unname (Ambient.δ k i) := by
  let X := unname (Ambient.δ k i)
  let Y := unname (Ambient.δ k j)
  have eq (n : SimplexCategory) (a : Ar.{0} n) :
      ∃ s : Descent.Stable (Y := eval Y a) (X := Objects a (entries X))
        (atIndex Y (head h k) a), cut (Y := eval Y a) (X := Objects a (entries X)) _ s =
        eval X a := by
    have w := raised h a (n.const ⦋0⦌ 0 ≫ SimplexCategory.δ k)
    rw [← sample_map,← sample_map,sample_vertex,sample_vertex] at w
    exact liftedCut w (Objects a (entries X)) (Objects a (entries Y))
      (funext (Diagram.atVertex X a)) (Diagram.atVertex Y a)
      (fun t => head h k (a.obj t).size) (fun t => valueLift h k (a.obj t).size)
      (fun t => head_app h k (a.obj t).size)
  refine ⟨fun n a => (eq n a).choose,?_⟩
  ext m a
  exact (eq m.unop (a ⋙ changeArity)).choose_spec

include h in
lemma shortHeads (G : Vertex Ambient.{max u v}) :
    Tile.ShortHeads.{u,max u v} (triple j G) := by
  intro k hk a m
  have z (d : Fin 2) : Small.{u} ((entries (unname (Ambient.δ d j)) a).val.obj m) :=
    small_of_surjective (head_onto h d a m)
  fin_cases k
  · exact z 1
  · exact z 0
  · exact False.elim (hk rfl)

lemma unname_named {A B : SSet.{u}} (f : A ⟶ B) : unname (Named f) = f := by
  rw [unname,MotMappingCore.constName,uncurry_natural_left,name,uncurry_curry]
  exact (Iso.inv_hom_id_assoc (ρ_ A) f)

variable {G : Vertex Ambient.{max u v}} {Z : Vertex Ambient.{u}}

def tripleInclusion (g : ∀ a, Emb (entries (unname Z) a).val (entries (unname G) a).val) :
    ∀ k a, Emb (entries (unname (triple i Z k)) a).val (entries (unname (triple j G k)) a).val
  | 0 => head h 1
  | 1 => head h 0
  | 2 => g

def compare (g : ∀ a, Emb (entries (unname Z) a).val (entries (unname G) a).val)
    (s : Diagram.Stable (unname G) g) (e : Diagram.restrict _ g s = unname Z) :
    Comparison (triple i Z) (triple j G) where
  incl := tripleInclusion h g
  onto := by
    intro k hk
    fin_cases k
    · exact head_onto h 1
    · exact head_onto h 0
    · exact False.elim (hk rfl)
  exactOn := by
    intro k
    fin_cases k
    · exact headExact h 1
    · exact headExact h 0
    · exact ⟨s,e⟩

end Prism
end GeoVolumeTwo.MotInverseLargeExtensions
end

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v w
namespace GeoVolumeTwo.MotInverseLargeExtensions.Prism
open Mot Mot.Inverse Mot.Monoidal SSet Descent Hull Diagram
open GeoVolumeTwo.MotYonedaFree.Transport

variable {i : Relations.Arrow Ambient.{u}} {j : Relations.Arrow Ambient.{max u v}}
    {G : Vertex Ambient.{max u v}}

/-- Simultaneous restriction of a small family of simplices. The embeddings
at the first two vertices are fixed by the given lift of the arrow. -/
theorem chooseComparison (h : Raises.{u,v} i j) (hy : Segal G)
    {I : Type w} [Small.{u} I] (d : I → SimplexCategory)
    (z : ∀ k, Tile (triple j G) (d k))
    (seed : Set (Cell (entries (unname G)))) [Small.{u} seed] :
    ∃ (Z : Vertex Ambient.{u}) (P : Comparison (triple i Z) (triple j G)),
      Segal Z ∧ (∀ k, P.Supported (z k)) ∧
      P.incl 0 = head h 1 ∧ P.incl 1 = head h 0 ∧
      ∃ s : Diagram.Stable (unname G) (P.incl 2),
        Diagram.restrict (unname G) (P.incl 2) s = unname Z ∧
        ∀ a m (x : (entries (unname G) a).val.obj m), tag _ a x ∈ seed →
          ∃ y, (P.incl 2 a).app m y = x := by
  obtain ⟨A,g,s,sg,le,cl⟩ := @chooseTarget.{u,max u v,w} (triple j G) I inferInstance (shortHeads h G) hy seed (by assumption) d z
  let Z := Named (Diagram.restrict (unname G) g s)
  let pack := fun F : MonoidalDiagram.{u} =>
    ∃ (p : ∀ a, Emb (entries F a).val (entries (unname G) a).val)
      (b : Diagram.Stable (unname G) p),
      Diagram.restrict (unname G) p b = F ∧
      (∀ a m (x : (entries (unname G) a).val.obj m), tag _ a x ∈ seed →
        ∃ y, (p a).app m y = x) ∧
      ∀ k m (a : Ar.{0} m) (t : m ⟶ d k) (B : Index m → InfinityCategory.{u})
        (e : ∀ r, Emb (B r).val ((sample (z k).val a t).ob r).val),
        ((z k).panel a t).Matches p e →
          Descent.Stable (Y := sample (z k).val a t) (X := B) e
  have hp : pack (unname Z) := by
    unfold Z
    rw [unname_named]
    exact ⟨g,s,rfl,le,cl⟩
  obtain ⟨p,b,e,r,k⟩ := hp
  let P := compare h (G := G) (Z := Z) p b e
  refine ⟨Z,P,?_,?_,rfl,rfl,b,e,r⟩
  · unfold Segal Z
    rw [unname_named]
    exact sg
  · intro a m u t
    exact k a m u t _ (P.place (z a) u t) (P.placement (z a) u t)

end GeoVolumeTwo.MotInverseLargeExtensions.Prism
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v w
namespace GeoVolumeTwo.MotInverseLargeExtensions.Prism
open Mot Mot.Inverse Mot.Monoidal SSet Descent Hull Diagram Ascent
open GeoVolumeTwo.MotYonedaFree.Transport
variable {n m l : SimplexCategory} {C : Palette.{u}} {D : Palette.{v}}


def move {A A' : InfinityCategory.{u}} {B B' : InfinityCategory.{v}}
    (e : A' = A) (r : B' = B) (p : Emb A.val B.val) : Emb A'.val B'.val := by
  subst A' B'; exact p

lemma move_app {A A' : InfinityCategory.{u}} {B B' : InfinityCategory.{v}}
    (e : A' = A) (r : B' = B) (p : Emb A.val B.val) (m x) :
    (move e r p).app m x = (eqToHom (congrArg Subtype.val r).symm).app m
      (p.app m ((eqToHom (congrArg Subtype.val e)).app m x)) := by subst A' B'; rfl

lemma move_onto {A A' : InfinityCategory.{u}} {B B' : InfinityCategory.{v}}
    (e : A' = A) (r : B' = B) (p : Emb A.val B.val) (h : p.Onto) :
    (move e r p).Onto := by subst A' B'; exact h

def eqEmb {A B : InfinityCategory.{u}} (e : A = B) : Emb A.val B.val := by
  subst B
  exact ⟨fun _ x => x,fun _ => Function.injective_id,fun _ _ => rfl,fun _ h => h⟩

lemma eqEmb_app {A B : InfinityCategory.{u}} (e : A = B) (m x) :
    (eqEmb e).app m x = (eqToHom (congrArg Subtype.val e)).app m x := by subst B; rfl

lemma eqEmb_onto {A B : InfinityCategory.{u}} (e : A = B) :
    (eqEmb e).Onto := by subst B; exact fun _ x => ⟨x,rfl⟩

lemma move_comp {A A' : InfinityCategory.{u}} {B B' B'' : InfinityCategory.{v}}
    (e : A' = A) (r : B' = B) (p : Emb A.val B.val) (d : B' = B'') (g : B'' = B) :
    (move e r p).comp (eqEmb d) = move e g p := by subst A' B' B''; rfl

def Rel {X : Simplex.{u} n} {Y : Simplex.{v} n}
    (p : ∀ i, Emb (X.ob i).val (Y.ob i).val) : Prop :=
  ∀ i j m s d, Emb.Related (p i) (p j) (X.act i j m s d) (Y.act i j m s d)

lemma rel_cut {Y : Simplex.{v} n} {A : Index n → InfinityCategory.{u}}
    (p : ∀ i, Emb (A i).val (Y.ob i).val) (s : Descent.Stable (X := A) (Y := Y) p)
    (X : Simplex.{u} n) (e : cut (X := A) (Y := Y) p s = X) (w : ∀ i, X.ob i = A i) :
    Rel (X := X) (Y := Y) (fun i => move (w i) rfl (p i)) := by
  subst X
  exact fun i j m a d l f x => Emb.pull_app (p i) (p j) _ (s i j m a d) f x

lemma move_cast {A A' : InfinityCategory.{u}} {B B' : InfinityCategory.{v}}
    (e : A' = A) (r : B' = B) (p : Emb A.val B.val) :
    move e rfl (castEmb r.symm p) = move e r p := by subst A' B'; rfl

namespace Comparison
variable (P : Comparison C D)

def Links (a : Ar.{0} n) (c : Index n → Fin 3) (X : Simplex.{u} n) (Y : Simplex.{v} n) : Prop :=
  ∃ (e : ∀ i, X.ob i = columns C a c i) (r : ∀ i, Y.ob i = columns D a c i),
    Rel (X := X) (Y := Y) (fun i => move (e i) (r i) (P.incl (c i) (a.obj i).size))

lemma links_cut (a : Ar.{0} n) (c : Index n → Fin 3) (X : Simplex.{u} n) (Y : Simplex.{v} n)
    (e : ∀ i, X.ob i = columns C a c i) (r : ∀ i, Y.ob i = columns D a c i)
    (s : Descent.Stable (X := columns C a c) (Y := Y)
      (fun i => castEmb (r i).symm (P.incl (c i) (a.obj i).size)))
    (z : cut (X := columns C a c) (Y := Y) _ s = X) : P.Links a c X Y := by
  have b := rel_cut _ s X z e
  refine ⟨e,r,?_⟩
  have v : (fun i => move (e i) (r i) (P.incl (c i) (a.obj i).size)) =
      (fun i => move (e i) (rfl : Y.ob i = _) (castEmb (r i).symm (P.incl (c i) (a.obj i).size))) :=
    funext fun i => (move_cast (e i) (r i) _).symm
  rw [v]; exact b

lemma links_constant (a : Ar.{0} n) (k : Fin 3) :
    P.Links a (fun _ => k) (eval (unname (C k)) a) (eval (unname (D k)) a) := by
  obtain ⟨s,r⟩ := P.exactOn k
  exact P.links_cut _ _ _ _ (Diagram.atVertex _ a) (Diagram.atVertex _ a)
    (s n a) (congrArg (fun F => eval F a) r)

lemma links_lower (x : Tile D n) (h : P.Supported x) (a : Ar.{0} m) (t : m ⟶ n) :
    P.Links a (x.label ∘ t.toOrderHom) (sample (P.lower x h).val a t) (sample x.val a t) := by
  unfold lower
  dsimp only
  rw [sample_assemble]
  exact P.links_cut _ _ _ _ (fun _ => rfl) (x.sample_entry a t) (h _ a t) rfl
end Comparison

def Fixed (c : Index n → Fin 3) (X W : Simplex.{u} n) : Prop :=
  ∃ e : ∀ i, c i = 2 → X.ob i = W.ob i,
    ∀ i j m s d (hi : c i = 2) (hj : c j = 2),
      Emb.Related (eqEmb (e i hi)) (eqEmb (e j hj)) (X.act i j m s d) (W.act i j m s d)

lemma Fixed.restrict {c : Index n → Fin 3} {X W : Simplex.{u} n}
    (h : Fixed c X W) (f : l ⟶ n) :
    Fixed (c ∘ f.toOrderHom) (X.restrict f) (W.restrict f) := by
  obtain ⟨e,r⟩ := h
  exact ⟨fun i => e _,fun _ _ _ _ d => r _ _ _ _ (admissible_image f d)⟩

lemma fixed_const (k : Fin 3) (a : Ar.{0} m) :
    Fixed (fun _ => k) (eval (unname (D k)) a) (eval (unname (D 2)) a) := by
  by_cases h : k = 2
  · subst k
    exact ⟨fun _ _ => rfl,fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
  exact ⟨fun _ e => (h e).elim,fun _ _ _ _ _ e => (h e).elim⟩

lemma joinCast {A B E : SSet.{u}} (e : A = B) (r : B = E) (b) (x : A.obj b) :
    (eqToHom r).app b ((eqToHom e).app b x) = (eqToHom (e.trans r)).app b x := by subst B E; rfl

lemma boundaryFixed {Y : MonoidalDiagram.{u}} (B : Mixed.Boundary Y m) :
    ∃ e : ∀ i, B.last i → B.Z.ob i = (eval Y B.arity).ob i,
    ∀ i j l s d (hi : B.last i) (hj : B.last j),
      Emb.Related (eqEmb (e i hi)) (eqEmb (e j hj)) (B.Z.act i j l s d) ((eval Y B.arity).act i j l s d) := by
  let W := eval Y B.arity
  let e : ∀ i, B.last i → B.Z.ob i = W.ob i :=
    fun i h => (B.ends i h).trans (Diagram.atVertex _ B.arity i).symm
  refine ⟨e,?_⟩
  intro i j l s d hi hj k b z
  have w := B.targetAction_eq hi hj d k b
    ((eqToHom (congrArg Subtype.val (B.ends i hi))).app _ z)
  unfold Mixed.Boundary.targetAction Diagram.actionAt at w
  erw [Comparison.cancelCast] at w
  rw [eqEmb_app,eqEmb_app]
  have u := congrArg ((eqToHom (congrArg Subtype.val (Diagram.atVertex Y B.arity j)).symm).app (op k)) w
  erw [Comparison.cancelCast,joinCast,joinCast] at u
  exact u

lemma fixed_sample (x : Tile C n) (a : Ar.{0} m) (t : m ⟶ n) :
    Fixed (x.label ∘ t.toOrderHom) (sample x.val a t) (eval (unname (C 2)) a) :=
  boundaryFixed (x.panel a t)

lemma commute {A B A' B' : InfinityCategory.{u}} {E F : InfinityCategory.{v}}
    {m : SimplexCategory} (e : A = A') (r : B = B')
    (p : Emb A'.val E.val) (q : Emb B'.val F.val)
    {a : Family m A.val B.val} {b : Family m A'.val B'.val} {z : Family m E.val F.val}
    (h : Emb.Related (eqEmb e) (eqEmb r) a b) (k : Emb.Related p q b z) :
    Emb.Related ((eqEmb e).comp p) ((eqEmb r).comp q) a z := by
  intro l f x
  unfold Emb.comp
  dsimp only
  rw [h,k]

namespace Comparison
variable (P : Comparison C D)

lemma linkExists (a : Ar.{0} n) (c : Index n → Fin 3) (mc : Monotone c)
    (X : Simplex.{u} n) (e : ∀ i, X.ob i = columns C a c i)
    (fx : Fixed c X (eval (unname (C 2)) a)) :
    ∃ Y, P.Links a c X Y ∧ Fixed c Y (eval (unname (D 2)) a) := by
  let U := eval (unname (C 2)) a
  let W := eval (unname (D 2)) a
  let A := columns D a c
  let p : ∀ i, Emb (X.ob i).val (A i).val :=
    fun i => move (e i) rfl (P.incl (c i) (a.obj i).size)
  have qeq (i) (h : c i = 2) : A i = W.ob i := by
    unfold A columns W
    rw [h, Diagram.atVertex]
  obtain ⟨w,hw⟩ := fx
  obtain ⟨l,r,hr⟩ := P.links_constant a 2
  have id (i) (hi : c i = 2) : (p i).comp (eqEmb (qeq i hi)) =
      (eqEmb (w i hi)).comp (move (l i) (r i) (P.incl 2 (a.obj i).size)) := by
    have aux (k : Fin 3) (hk : k = 2)
        (s : X.ob i = entries (unname (C k)) (a.obj i).size)
        (t : entries (unname (D k)) (a.obj i).size = W.ob i) :
        (move s rfl (P.incl k (a.obj i).size)).comp (eqEmb t) =
          (eqEmb (w i hi)).comp (move (l i) (r i) (P.incl 2 (a.obj i).size)) := by
      subst k
      rw [move_comp s rfl _ t (r i)]
      have g {L M N : InfinityCategory.{u}} {S T : InfinityCategory.{v}}
          (d : L = M) (j : M = N) (o : S = T) (f : Emb N.val T.val) :
          move (d.trans j) o f = (eqEmb d).comp (move j o f) := by subst L M S; rfl
      exact g (w i hi) (l i) (r i) _
    exact aux _ hi (e i) (qeq i hi)
  let R : Frame X W A := {
    p := p
    last := fun i => c i = 2
    up := fun h hi => le_antisymm (Fin.le_last _) (hi ▸ mc h)
    onto := fun i h => move_onto (e i) rfl _ (P.onto (c i) h _)
    q := fun i h => eqEmb (qeq i h)
    full := fun i h => eqEmb_onto _
    agree := by
      intro i j m s d hi hj
      rw [id i hi,id j hj]
      exact commute _ _ _ _ (hw _ _ _ _ d hi hj) (hr _ _ _ _ d) }
  exact ⟨R.build,⟨e,fun _ => rfl,fun _ _ _ _ d => R.small d⟩,
    ⟨qeq,fun _ _ _ _ d hi hj => R.tail d hi hj⟩⟩

lemma links_unique {a : Ar.{0} n} {c : Index n → Fin 3} (mc : Monotone c)
    {X : Simplex.{u} n} {Y Z : Simplex.{v} n}
    (h : P.Links a c X Y) (k : P.Links a c X Z)
    (fy : Fixed c Y (eval (unname (D 2)) a)) (fz : Fixed c Z (eval (unname (D 2)) a)) :
    Y = Z := by
  obtain ⟨e,l,h⟩ := h
  obtain ⟨_,r,k⟩ := k
  obtain ⟨q,f⟩ := fy
  obtain ⟨q',g⟩ := fz
  have ob : Y.ob = Z.ob := funext fun i => (l i).trans (r i).symm
  cases Y with
  | mk y b inv nat unit comp =>
    cases Z with
    | mk z d inv' nat' unit' comp' =>
      change y = z at ob
      subst z
      refine CoherentSimplex.ext_act rfl ?_
      apply heq_of_eq
      change b = d
      funext i j m s t
      ext u v
      obtain ⟨α,hα⟩ := stdSimplex.objEquiv.symm.surjective v.1
      have hv : v = (stdSimplex.objEquiv.symm α,v.2) := Prod.ext hα.symm rfl
      rw [hv]
      by_cases hi : c i = 2
      · have hj : c j = 2 := le_antisymm (Fin.le_last _)
          (hi ▸ mc ((t.2 0).2.2 (t.2 0).1).2)
        apply (eqEmb (q j hj)).inj
        exact (f i j m s t hi hj _ α v.2).trans (g i j m s t hi hj _ α v.2).symm
      · obtain ⟨x,hx⟩ := move_onto (e i) (l i) _ (P.onto (c i) hi (a.obj i).size) u v.2
        rw [← hx]
        exact (h i j m s t _ α x).symm.trans (k i j m s t _ α x)

lemma links_restrict {a : Ar.{0} n} {c : Index n → Fin 3}
    {X : Simplex.{u} n} {Y : Simplex.{v} n} (h : P.Links a c X Y) (f : l ⟶ n) :
    P.Links ((nerve PointedArity.{0}).map f.op a) (c ∘ f.toOrderHom)
      (X.restrict f) (Y.restrict f) := by
  obtain ⟨s,t,h⟩ := h
  exact ⟨fun i => s (f.toOrderHom i),fun i => t (f.toOrderHom i),
    fun _ _ _ _ d => h _ _ _ _ (admissible_image f d)⟩

def panels (x : Tile C n) : Panels.{v} n := fun _ a t =>
  (P.linkExists a (x.label ∘ t.toOrderHom) (x.label.monotone.comp t.toOrderHom.monotone)
    (sample x.val a t) (x.sample_entry a t) (fixed_sample x a t)).choose

lemma panelProp (x : Tile C n) (a : Ar.{0} m) (t : m ⟶ n) :
    P.Links a (x.label ∘ t.toOrderHom) (sample x.val a t) (P.panels x _ a t) ∧
    Fixed (x.label ∘ t.toOrderHom) (P.panels x _ a t) (eval (unname (D 2)) a) :=
  (P.linkExists a _ (x.label.monotone.comp t.toOrderHom.monotone) _ (x.sample_entry a t) (fixed_sample x a t)).choose_spec

lemma panelCompatible (x : Tile C n) : Compatible (P.panels x) := by
  intro m a t l f
  obtain ⟨h,w⟩ := P.panelProp x a t
  have hf := P.links_restrict h f
  rw [sample_restrict] at hf
  have k := w.restrict f
  rw [← sample_constant (D 2) a (𝟙 m),sample_restrict,sample_constant] at k
  exact P.links_unique ((x.label.monotone.comp t.toOrderHom.monotone).comp
    f.toOrderHom.monotone) hf (P.panelProp x ((nerve PointedArity.{0}).map f.op a) (f ≫ t)).1 k (P.panelProp x ((nerve PointedArity.{0}).map f.op a) (f ≫ t)).2

def upper (x : Tile C n) : Tile D n where
  label := x.label
  val := assemble _ (P.panelCompatible x)
  fixed := by
    intro l f k e
    apply sample_ext
    intro m a t
    rw [sample_map,sample_assemble,sample_constant]
    obtain ⟨h,w⟩ := P.panelProp x a (t ≫ f)
    have eq : x.label ∘ (t ≫ f).toOrderHom = fun _ => k :=
      funext fun i => e (t.toOrderHom i)
    rw [eq] at h w
    rw [← sample_map,x.fixed _ f k e,sample_constant] at h
    exact P.links_unique monotone_const h (P.links_constant a k) w (fixed_const k a)

lemma upper_pre (x : Tile C n) (f : l ⟶ n) :
    (P.upper (x.pre f)).val = Ambient.map f.op (P.upper x).val := by
  apply sample_ext
  intro m a t
  rw [sample_map]
  unfold upper
  dsimp only
  rw [sample_assemble,sample_assemble]
  obtain ⟨h,w⟩ := P.panelProp x a (t ≫ f)
  rw [← sample_map] at h
  exact P.links_unique ((x.pre f).label.monotone.comp t.toOrderHom.monotone)
    (P.panelProp (x.pre f) a t).1 h (P.panelProp (x.pre f) a t).2 w

lemma upper_lower (x : Tile D n) (h : P.Supported x) :
    (P.upper (P.lower x h)).val = x.val := by
  apply sample_ext
  intro m a t
  unfold upper
  dsimp only
  rw [sample_assemble]
  exact P.links_unique (x.label.monotone.comp t.toOrderHom.monotone)
    (P.panelProp (P.lower x h) a t).1 (P.links_lower x h a t)
    (P.panelProp (P.lower x h) a t).2 (fixed_sample x a t)

end Comparison
end GeoVolumeTwo.MotInverseLargeExtensions.Prism
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v w
namespace GeoVolumeTwo.MotInverseLargeExtensions.Prism
open Mot Mot.Inverse Mot.Monoidal SSet Descent Hull Diagram Ascent
open GeoVolumeTwo.MotYonedaFree.Transport
variable {n m l : SimplexCategory} {C : Palette.{u}} {D : Palette.{v}}

variable {i : Relations.Arrow Ambient.{u}} {j : Relations.Arrow Ambient.{max u v}}
    {G : Vertex Ambient.{max u v}} {Z : Vertex Ambient.{u}}

lemma edgeSource (x : Tile C ⦋1⦌) : Ambient.δ 1 x.val = C (x.label 0) := by
  have e : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
    ext i; fin_cases i; rfl
  change Ambient.map (SimplexCategory.δ _).op _ = _
  rw [e]
  exact x.corner_eq 0

lemma edgeTarget (x : Tile C ⦋1⦌) : Ambient.δ 0 x.val = C (x.label 1) := by
  have e : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
    ext i; fin_cases i; rfl
  change Ambient.map (SimplexCategory.δ _).op _ = _
  rw [e]
  exact x.corner_eq 1

lemma first_lower (h : Raises.{u,v} i j)
    (P : Comparison (triple i Z) (triple j G)) (l : P.incl 0 = head h 1)
    (r : P.incl 1 = head h 0) (s : P.Supported (firstTile j G)) :
    (P.lower (firstTile j G) s).val = i := by
  apply sample_ext
  intro m a t
  let c := (firstTile i Z).label ∘ t.toOrderHom
  let A := columns (triple i Z) a c
  let B := columns (triple j G) a c
  let g := fun b => P.incl (c b) (a.obj b).size
  have eq (b) : ∃ e : SSet.uliftFunctor.{v,u}.obj (A b).val = (B b).val,
      ∀ m x, (g b).app m x = (eqToHom e).app m (ULift.up x) := by
    have aux (k : Fin 3) (hk : k ≠ 2) :
        ∃ e : SSet.uliftFunctor.{v,u}.obj
          (entries (unname (triple i Z k)) (a.obj b).size).val =
          (entries (unname (triple j G k)) (a.obj b).size).val,
          ∀ m x, (P.incl k (a.obj b).size).app m x = (eqToHom e).app m (ULift.up x) := by
      fin_cases k
      · change ∃ _, ∀ m x, (P.incl 0 _).app m x = _
        rw [l]; exact ⟨_,head_app h 1 _⟩
      · change ∃ _, ∀ m x, (P.incl 1 _).app m x = _
        rw [r]; exact ⟨_,head_app h 0 _⟩
      · exact False.elim (hk rfl)
    exact aux (c b) ((show ∀ i : Fin 2, time 2 i ≠ 2 by decide) _)
  choose e he using eq
  obtain ⟨st,w⟩ := liftedCut (raised h a t) A B
    (funext ((firstTile i Z).sample_entry a t)) ((firstTile j G).sample_entry a t) g e he
  unfold Comparison.lower
  dsimp only
  rw [sample_assemble]
  exact w
end GeoVolumeTwo.MotInverseLargeExtensions.Prism
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v w
namespace GeoVolumeTwo.MotInverseLargeExtensions.Prism
open Mot Mot.Inverse Mot.Monoidal SSet Descent Hull Diagram Ascent
open GeoVolumeTwo.MotYonedaFree.Transport
variable {n m l : SimplexCategory} {C : Palette.{u}} {D : Palette.{v}}

def one : Ar.{0} ⦋1⦌ :=
  (nerve PointedArity.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
    (nerveEquiv.symm (⟨1⟩ : PointedArity.{0}))

lemma evalEq (x : Relations.Arrow Ambient.{u}) :
    ev.app _ x = sample (n := ⦋1⦌) x one (𝟙 _) := by
  have h := MotMappingCore.Pointwise.Prism.evaluate_un x
    (nerveEquiv.symm (⟨1⟩ : PointedArity.{u+1}))
  have w := congrArg SSet.yonedaEquiv h
  rw [Equiv.apply_symm_apply] at w
  exact w

def sent {A B : Vertex Ambient.{u}} (a : Edge A B) (x : Vertex (Ob A)) : Vertex (Ob B) :=
  (eqToHom (congrArg Ob a.tgt_eq)).app _
    (Inverse.image a.edge ((eqToHom (congrArg Ob a.src_eq).symm).app _ x))

lemma sent_eq {A B : Vertex Ambient.{u}} (a : Edge A B) (x : Vertex (Ob A))
    {Y : Simplex.{u} ⦋1⦌} (w : ev.app _ a.edge = Y)
    (s : (Y.ob 0).val = Ob A) (t : (Y.ob 1).val = Ob B) :
    sent a x = (eqToHom t).app _ ((edgeFunctor Y).app _
      ((eqToHom s.symm).app _ x)) := by
  have aux {A B C D : SSet.{u}} (a : A = B) (b : C = D) (U : Simplex.{u} ⦋1⦌)
      (i : (U.ob 0).val = A) (j : (U.ob 1).val = C) (x : Vertex B) (v : U = Y)
      (k : (Y.ob 0).val = B) (l : (Y.ob 1).val = D) :
      (eqToHom b).app _ ((eqToHom i.symm ≫ edgeFunctor U ≫ eqToHom j).app _
        ((eqToHom a.symm).app _ x)) = (eqToHom l).app _ ((edgeFunctor Y).app _ ((eqToHom k.symm).app _ x)) := by
    subst U A C; rfl
  let d := (Edge.mk' a.edge).map ev
  exact aux (congrArg Ob a.src_eq) (congrArg Ob a.tgt_eq) d.edge
    ((congrArg underlying d.src_eq).trans (obEq _).symm) ((congrArg underlying d.tgt_eq).trans (obEq _).symm) x w s t

lemma edge_related {X : Simplex.{u} ⦋1⦌} {Y : Simplex.{v} ⦋1⦌}
    {p : ∀ i, Emb (X.ob i).val (Y.ob i).val} (h : Rel (X := X) (Y := Y) p)
    (x : Vertex (X.ob 0).val) :
    (p 1).app _ ((edgeFunctor X).app _ x) =
    (edgeFunctor Y).app _ ((p 0).app _ x) := by
  have d : Admissible (0 : Index ⦋1⦌) 1 (m := ⦋0⦌) (fun _ => Set.univ) :=
    ⟨monotone_const,fun _ => ⟨Set.mem_univ _,Set.mem_univ _,fun z _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩
  exact h 0 1 _ _ d ⦋0⦌ (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) x

lemma edge_square {X : Simplex.{u} ⦋1⦌} {Y : Simplex.{v} ⦋1⦌}
    {A : Index ⦋1⦌ → InfinityCategory.{u}} {B : Index ⦋1⦌ → InfinityCategory.{v}}
    (e : ∀ i, X.ob i = A i) (r : ∀ i, Y.ob i = B i)
    (p : ∀ i, Emb (A i).val (B i).val)
    (h : Rel (X := X) (Y := Y) (fun i => move (e i) (r i) (p i)))
    (x : Vertex (A 0).val) :
    (p 1).app _ ((eqToHom (congrArg Subtype.val (e 1))).app _ ((edgeFunctor X).app _
      ((eqToHom (congrArg Subtype.val (e 0)).symm).app _ x))) =
    (eqToHom (congrArg Subtype.val (r 1))).app _ ((edgeFunctor Y).app _
      ((eqToHom (congrArg Subtype.val (r 0)).symm).app _ ((p 0).app _ x))) := by
  have v := edge_related h ((eqToHom (congrArg Subtype.val (e 0)).symm).app _ x)
  dsimp only at v
  rw [move_app,move_app,Comparison.cancelCast] at v
  rw [← v,Comparison.cancelCast]

lemma links_sent (P : Comparison C D)
    (x : Edge (C 0) (C 2)) (y : Edge (D 0) (D 2))
    (h : P.Links one (time 1) (sample (n := ⦋1⦌) x.edge one (𝟙 _))
      (sample (n := ⦋1⦌) y.edge one (𝟙 _))) (T : Vertex (Ob (C 0))) :
    (P.incl 2 1).app _ (sent x T) = sent y ((P.incl 0 1).app _ T) := by
  obtain ⟨e,r,z⟩ := h
  erw [sent_eq x T (evalEq _) (congrArg Subtype.val (e 0)) (congrArg Subtype.val (e 1)),
    sent_eq y _ (evalEq _) (congrArg Subtype.val (r 0)) (congrArg Subtype.val (r 1))]
  exact edge_square e r _ z T

end GeoVolumeTwo.MotInverseLargeExtensions.Prism
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v w
namespace GeoVolumeTwo.MotInverseLargeExtensions.Prism
open Mot Mot.Inverse Mot.Monoidal SSet Descent Hull Diagram Ascent
open GeoVolumeTwo.MotYonedaFree.Transport
variable {n m l : SimplexCategory} {C : Palette.{u}} {D : Palette.{v}}

universe z

structure Transfer (C : Palette.{u}) (D : Palette.{v}) where
  ok : ∀ {n}, Tile C n → Prop
  push : ∀ {n} (x : Tile C n), ok x → Tile D n
  label : ∀ {n} (x : Tile C n) h, (push x h).label = x.label
  nat : ∀ {n l} (x : Tile C n) h (f : l ⟶ n) h', (push x h).pre f = push (x.pre f) h'

def down (P : Comparison C D) : Transfer D C where
  ok := P.Supported
  push := P.lower
  label _ _ := rfl
  nat x h f _ := tile_ext rfl (P.lower_pre x h f).symm

def up (P : Comparison C D) : Transfer C D where
  ok _ := True
  push x _ := P.upper x
  label _ _ := rfl
  nat x _ f _ := tile_ext rfl (P.upper_pre x f).symm

namespace Patch
variable {i e : Tile C ⦋1⦌} {T : SSet.{w}} {U : SSet.{z}} (p : Patch i e T)

def Fits (M : Transfer C D) : Prop :=
  M.ok i ∧ M.ok e ∧ (∀ m a x, M.ok (p.tri m a x)) ∧ ∀ m a b x, M.ok (p.sq m a b x)

lemma transferEq (M : Transfer C D) {x : Tile C m} {y : Tile C l} {f : l ⟶ m}
    (w : x.pre f = y) (h : M.ok x) (k : M.ok y) :
    (M.push x h).pre f = M.push y k := by
  subst y; exact M.nat x h f k

def map (M : Transfer C D) (h : p.Fits M)
    (r : ∀ m, U.obj m → T.obj m)
    (nat : ∀ {a b} (f : a ⟶ b) (x : U.obj a), r _ (U.map f x) = T.map f (r _ x)) :
    Patch (M.push i h.1) (M.push e h.2.1) U where
  tri m a x := M.push (p.tri m a (r _ x)) (h.2.2.1 _ _ _)
  sq m a b x := M.push (p.sq m a b (r _ x)) (h.2.2.2 _ _ _ _)
  labTri _ _ _ := (M.label _ _).trans (p.labTri _ _ _)
  labSq _ _ _ _ := (M.label _ _).trans (p.labSq _ _ _ _)
  natTri _ _ _ _ _ := transferEq M (by rw [p.natTri,nat]) _ _
  natSq _ _ _ _ _ _ := transferEq M (by rw [p.natSq,nat]) _ _
  left _ _ _ := (transferEq M (p.left _ _ _).symm _ _).symm
  start := by
    intro m a x
    exact (show ∀ (z y : Tile C m) (hz : M.ok z) (hy : M.ok y), z = y →
      M.push z hz = M.push y hy from by rintro _ _ _ _ rfl; rfl) _ _ _ _ (p.start _ _ _)
  stop _ _ _ := (transferEq M (p.stop _ _ _).symm _ _).symm

def Fills (i e : Tile C ⦋1⦌) : Prop :=
  ∀ (n : ℕ) (b : Patch i e (∂Δ[n] : SSet.{w})), ∃ f : Patch i e (Δ[n] : SSet.{w}),
    (∀ m a x, (f.tri m a (∂Δ[n].ι.app _ x)).val = (b.tri m a x).val) ∧
    ∀ m a c x, (f.sq m a c (∂Δ[n].ι.app _ x)).val = (b.sq m a c x).val

abbrev Indexing (T : SSet.{w}) :=
  Unit ⊕ Unit ⊕ (Σ m : SimplexCategory, (m ⟶ ⦋2⦌) × T.obj (op m)) ⊕
    (Σ m : SimplexCategory, (m ⟶ ⦋1⦌) × (m ⟶ ⦋1⦌) × T.obj (op m))

def dim : Indexing T → SimplexCategory
  | .inl _ => ⦋1⦌
  | .inr (.inl _) => ⦋1⦌
  | .inr (.inr (.inl x)) => x.1
  | .inr (.inr (.inr x)) => x.1

def tile : ∀ j : Indexing T, Tile C (dim j)
  | .inl _ => i
  | .inr (.inl _) => e
  | .inr (.inr (.inl ⟨m,a,x⟩)) => p.tri m a x
  | .inr (.inr (.inr ⟨m,a,b,x⟩)) => p.sq m a b x

lemma fits_of_tiles (M : Transfer C D) (h : ∀ j, M.ok (p.tile j)) : p.Fits M :=
  ⟨h (.inl ()),h (.inr (.inl ())),fun m a x => h (.inr (.inr (.inl ⟨m,a,x⟩))),
   fun m a b x => h (.inr (.inr (.inr ⟨m,a,b,x⟩)))⟩

def simplexChange (n : ℕ) (m) (x : (Δ[n] : SSet.{w}).obj m) : (Δ[n] : SSet.{z}).obj m :=
  ⟨x.down⟩

def rimChange (n : ℕ) (m) (x : (∂Δ[n] : SSet.{w}).obj m) : (∂Δ[n] : SSet.{z}).obj m :=
  ⟨⟨x.val.down⟩,x.property⟩

lemma smallIndex (n : ℕ) : Small.{u} (Indexing (∂Δ[n] : SSet.{w})) := by
  let j : Indexing (∂Δ[n] : SSet.{u}) → Indexing (∂Δ[n] : SSet.{w}) :=
    Sum.map id (Sum.map id (Sum.map (fun z => ⟨z.1,z.2.1,rimChange n _ z.2.2⟩)
      (fun z => ⟨z.1,z.2.1,z.2.2.1,rimChange n _ z.2.2.2⟩)))
  apply small_of_surjective.{u} (f := j)
  rintro (x|x|⟨m,a,x⟩|⟨m,a,c,x⟩)
  · exact ⟨.inl x,rfl⟩
  · exact ⟨.inr (.inl x),rfl⟩
  · exact ⟨.inr (.inr (.inl ⟨m,a,rimChange n _ x⟩)),rfl⟩
  · exact ⟨.inr (.inr (.inr ⟨m,a,c,rimChange n _ x⟩)),rfl⟩

lemma transferFills {i e : Tile D ⦋1⦌} (P : Comparison C D) (n : ℕ)
    (b : Patch i e (∂Δ[n] : SSet.{z})) (h : b.Fits (down P))
    (small : Fills.{u,w} (P.lower i h.1) (P.lower e h.2.1)) :
    ∃ f : Patch i e (Δ[n] : SSet.{z}),
      (∀ m a x, (f.tri m a (∂Δ[n].ι.app _ x)).val = (b.tri m a x).val) ∧
      ∀ m a c x, (f.sq m a c (∂Δ[n].ι.app _ x)).val = (b.sq m a c x).val := by
  let q := b.map (down P) h (U := (∂Δ[n] : SSet.{w})) (rimChange n) (fun _ _ => rfl)
  obtain ⟨s,ht,hq⟩ := small n q
  have fit : s.Fits (up P) := ⟨trivial,trivial,fun _ _ _ => trivial,fun _ _ _ _ => trivial⟩
  let f := s.map (up P) fit (U := (Δ[n] : SSet.{z})) (simplexChange n) (fun _ _ => rfl)
  have hi : P.upper (P.lower i h.1) = i := tile_ext rfl (P.upper_lower _ _)
  have he : P.upper (P.lower e h.2.1) = e := tile_ext rfl (P.upper_lower _ _)
  suffices aux : ∀ (i' e' : Tile D ⦋1⦌) (f' : Patch i' e' (Δ[n] : SSet.{z})),
      i' = i → e' = e →
      (∀ m a x, (f'.tri m a (∂Δ[n].ι.app _ x)).val = (b.tri m a x).val) →
      (∀ m a c x, (f'.sq m a c (∂Δ[n].ι.app _ x)).val = (b.sq m a c x).val) →
      ∃ f : Patch i e (Δ[n] : SSet.{z}),
        (∀ m a x, (f.tri m a (∂Δ[n].ι.app _ x)).val = (b.tri m a x).val) ∧
        ∀ m a c x, (f.sq m a c (∂Δ[n].ι.app _ x)).val = (b.sq m a c x).val by
    refine aux _ _ f hi he ?_ ?_
    · intro m a x
      have w : s.tri m a (∂Δ[n].ι.app _ (rimChange n _ x)) = q.tri m a (rimChange n _ x) :=
        tile_ext ((s.labTri ..).trans (q.labTri ..).symm) (ht ..)
      exact (congrArg (fun y => (P.upper y).val) w).trans (P.upper_lower _ (h.2.2.1 m a x))
    · intro m a c x
      have w : s.sq m a c (∂Δ[n].ι.app _ (rimChange n _ x)) = q.sq m a c (rimChange n _ x) :=
        tile_ext ((s.labSq ..).trans (q.labSq ..).symm) (hq ..)
      exact (congrArg (fun y => (P.upper y).val) w).trans (P.upper_lower _ (h.2.2.2 m a c x))
  rintro _ _ f' rfl rfl ht hq
  exact ⟨f',ht,hq⟩

end Patch
end GeoVolumeTwo.MotInverseLargeExtensions.Prism
end

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotInverseLargeExtensions.Prism
open Mot Mot.Inverse Mot.Monoidal SSet Descent Hull Diagram
open GeoVolumeTwo.MotYonedaFree.Transport

/-- Convert triangle fillers to patch fillers. The comparison on the boundary
only uses naturality of the two readings. -/
lemma patchOfTriangle (dec : Expected.decode.{u}) (rp : Expected.read_pre.{u+1})
    (sp : Expected.square_pre.{u+1}) (enc : Expected.encode.{u})
    {i : Relations.Arrow Ambient.{u}} {G : Vertex Ambient.{u}}
    (e : Edge (Ambient.δ 1 i) G) {F : Vertex (mappingSpace (Ambient.δ 1 i) G)}
    (hr : (forgetEndpoints _ _).app _ F = Named (SSet.yonedaEquiv.symm e.edge))
    (h : TriangleFill i G F) : Patch.Fills.{u,u+1} (firstTile i G) (longTile i e) := by
  unfold Expected.read_pre at rp
  unfold Expected.square_pre at sp
  intro n b
  obtain ⟨a,t,p,l,r,d,c,bt,bp⟩ := dec i G e F hr _ b
  have s : Spine a t := ⟨l,r⟩
  have hp : PathTo (diagMap s) F p := ⟨MappingUniversal.mapExt d,c⟩
  obtain ⟨a',z,k,q,hq,_,zt,qp⟩ := h n a t s p hp
  obtain ⟨f,fz,fq⟩ := enc i G e F hr _ a' z q k.left k.right
    (congrArg (· ≫ forgetEndpoints (Ambient.δ 1 i) G) hq.1) hq.2
  refine ⟨f,?_,?_⟩
  · intro m a x
    rw [fz,bt,← rp z ∂Δ[n].ι a x,zt]
  · intro m a c x
    rw [fq,bp,← sp q ∂Δ[n].ι a c x,qp]

/-- Recover all three boundary equalities from the underlying readings.
In particular the second edge is determined by the triangle. -/
lemma triangleOfPatch (dec : Expected.decode.{u}) (re : Expected.read_ext.{u+1})
    (rp : Expected.read_pre.{u+1}) (se : Expected.square_ext.{u+1})
    (sp : Expected.square_pre.{u+1}) (enc : Expected.encode.{u})
    {i : Relations.Arrow Ambient.{u}} {G : Vertex Ambient.{u}}
    (e : Edge (Ambient.δ 1 i) G) {F : Vertex (mappingSpace (Ambient.δ 1 i) G)}
    (hr : (forgetEndpoints _ _).app _ F = Named (SSet.yonedaEquiv.symm e.edge))
    (h : Patch.Fills.{u,u+1} (firstTile i G) (longTile i e)) : TriangleFill i G F := by
  unfold Expected.read_ext at re
  unfold Expected.read_pre at rp
  unfold Expected.square_ext at se
  unfold Expected.square_pre at sp
  intro n a t s p hp
  obtain ⟨b,bt,bp⟩ := enc i G e F hr _ a t p s.left s.right
    (congrArg (· ≫ forgetEndpoints (Ambient.δ 1 i) G) hp.1) hp.2
  obtain ⟨f,ft,fp⟩ := h n b
  obtain ⟨a',z,q,l,r,d,c,fz,fq⟩ := dec i G e F hr _ f
  have k : Spine a' z := ⟨l,r⟩
  have hq : PathTo (diagMap k) F q := ⟨MappingUniversal.mapExt d,c⟩
  have zt : ∂Δ[n].ι ≫ z = t := by
    apply re
    intro m a x
    exact (rp z ∂Δ[n].ι a x).trans ((fz m a _).symm.trans ((ft m a x).trans (bt m a x)))
  refine ⟨a',z,k,q,hq,?_,zt,?_⟩
  · apply MappingUniversal.mapExt
    rw [Category.assoc,← r,← Category.assoc,zt,s.right]
  · apply se
    intro m a c x
    exact (sp q ∂Δ[n].ι a c x).trans ((fq m a c _).symm.trans ((fp m a c x).trans (bp m a c x)))

open MotMappingCore.Pointwise.Comparison in
lemma represented {A B : Vertex Ambient.{u}} (e : Edge A B) :
    ∃ F : Vertex (mappingSpace A B),
      (forgetEndpoints _ _).app _ F = Named (SSet.yonedaEquiv.symm e.edge) := by
  let a := SSet.const (X := 𝟙_ SSet) (Named (SSet.yonedaEquiv.symm e.edge))
  have l : a ≫ src _ = SSet.const A := by
    unfold a
    rw [const_comp,src,namedEnd]
    exact congrArg SSet.const e.src_eq
  have r : a ≫ tgt _ = SSet.const B := by
    unfold a
    rw [const_comp,tgt,namedEnd]
    exact congrArg SSet.const e.tgt_eq
  refine ⟨(MappingUniversal.restrictTo a l r).app _ PUnit.unit, ?_⟩
  change a.app (op ⦋0⦌) PUnit.unit = _
  simp [a]

lemma transportInvertible {X Y : MonoidalDiagram.{u}} (e : X = Y)
    (x : Vertex (value X 1)) (y : Vertex (value Y 1))
    (h : (eqToHom (congrArg (fun D => value D 1) e)).app _ x = y)
    (hx : Inverse.Invertible X x) : Inverse.Invertible Y y := by
  subst Y y
  exact hx

variable {i : Relations.Arrow Ambient.{u}} {j : Relations.Arrow Ambient.{max u v}}
    {G : Vertex Ambient.{max u v}} {Z : Vertex Ambient.{u}}

/-- On the long edge compare the actual value on the chosen object by
evaluating the related coherent prisms at arity one. -/
lemma lowerLong (h : Raises.{u,v} i j) (P : Comparison (triple i Z) (triple j G))
    (l : P.incl 0 = head h 1) (e : Edge (Ambient.δ 1 j) G)
    (s : P.Supported (longTile j e)) (T : Vertex (Ob (Ambient.δ 1 i)))
    (r : SSet.uliftFunctor.{v,u}.obj (Ob (Ambient.δ 1 i)) = Ob (Ambient.δ 1 j)) :
    ∃ a : Edge (Ambient.δ 1 i) Z, P.lower (longTile j e) s = longTile i a ∧
      (P.incl 2 1).app _ (sent a T) = sent e ((eqToHom r).app _ (ULift.up T)) := by
  let z := P.lower (longTile j e) s
  let a : Edge (Ambient.δ 1 i) Z := Edge.mk z.val (edgeSource z) (edgeTarget z)
  refine ⟨a,tile_ext rfl rfl,?_⟩
  have w := links_sent P a e (P.links_lower (longTile j e) s one (𝟙 _)) T
  rw [l] at w
  exact w.trans (congrArg (sent e) (head_app h 1 1 _ T))

/-- Each boundary can use its own small Segal target. Keep the two
distinguished edges even when the boundary itself is empty. -/
theorem liftPatch (dec : Expected.decode.{u}) (rp : Expected.read_pre.{u+1})
    (sp : Expected.square_pre.{u+1}) (enc : Expected.encode.{u})
    (h : Raises.{u,v} i j) (T : Vertex (Ob (Ambient.δ 1 i))) (small : TriangleExtensions i T)
    (r : SSet.uliftFunctor.{v,u}.obj (Ob (Ambient.δ 1 i)) = Ob (Ambient.δ 1 j))
    (hg : Segal G) (e : Edge (Ambient.δ 1 j) G)
    (he : Inverse.Invertible (unname G) (sent e ((eqToHom r).app _ (ULift.up T)))) :
    Patch.Fills.{max u v,(max u v)+1} (firstTile j G) (longTile j e) := by
  obtain ⟨seed,hseed,descend⟩ := Diagram.inverseSeed.{u,max u v} he
  intro n b
  have := Patch.smallIndex.{u,(max u v)+1} n
  obtain ⟨Z,P,hz,hs,left,right,st,eqZ,inc⟩ :=
    chooseComparison h hg Patch.dim b.tile seed
  have fit := b.fits_of_tiles (down P) hs
  refine Patch.transferFills.{u,max u v,u+1,(max u v)+1} P n b fit ?_
  have first : P.lower (firstTile j G) fit.1 = firstTile i Z :=
    tile_ext rfl (first_lower h P left right fit.1)
  obtain ⟨a,long,ha⟩ := lowerLong h P left e fit.2.1 T r
  have hinv := descend (entries (unname Z)) (P.incl 2) st inc (sent a T) ha
  have hinv' : Inverse.Invertible (unname Z) (sent a T) :=
    transportInvertible eqZ (sent a T) (sent a T) rfl hinv
  obtain ⟨F,hF⟩ := represented a
  rw [first,long]
  exact patchOfTriangle dec rp sp enc a hF (small Z hz F ⟨a,hF,hinv'⟩)
end GeoVolumeTwo.MotInverseLargeExtensions.Prism
end

namespace GeoVolumeTwo.MotInverseLargeExtensions
open Mot Mot.Inverse Mot.Monoidal Prism

/-- Conditional transfer along any pointwise universe lift of the coherent prism. -/
theorem largeExtensions_conditional.{u,v}
    (dec : Prism.Expected.decode.{u}) (rp : Prism.Expected.read_pre.{u+1})
    (sp : Prism.Expected.square_pre.{u+1}) (enc : Prism.Expected.encode.{u})
    (dec' : Prism.Expected.decode.{max u v}) (re' : Prism.Expected.read_ext.{(max u v)+1})
    (rp' : Prism.Expected.read_pre.{(max u v)+1}) (se' : Prism.Expected.square_ext.{(max u v)+1})
    (sp' : Prism.Expected.square_pre.{(max u v)+1}) (enc' : Prism.Expected.encode.{max u v}) :
    Inverse.Expected.largeExtensions.{u,v} := by
  intro i _ _ T small j h _ _ r
  apply (triangleCriterion j _).mpr
  rintro G hg F ⟨e,hF,he⟩
  exact triangleOfPatch dec' re' rp' se' sp' enc' e hF
    (liftPatch dec rp sp enc h T ((triangleCriterion i T).mp small) r hg e he)

/-- Transfer contractibility of all extension spaces to the larger universe. -/
theorem largeExtensions.{u,v} : Inverse.Expected.largeExtensions.{u,v} :=
  largeExtensions_conditional.{u,v}
    Prism.decode.{u} (@Prism.Raw.read_pre.{u+1}) (@Prism.Raw.square_pre.{u+1})
    Prism.encode.{u}
    Prism.decode.{max u v} (@Prism.Raw.read_ext.{(max u v)+1})
    (@Prism.Raw.read_pre.{(max u v)+1}) (@Prism.Raw.square_ext.{(max u v)+1})
    (@Prism.Raw.square_pre.{(max u v)+1}) Prism.encode.{max u v}

end GeoVolumeTwo.MotInverseLargeExtensions
