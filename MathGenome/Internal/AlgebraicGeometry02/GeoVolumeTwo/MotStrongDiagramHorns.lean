import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotStrongDiagramHorns
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex

/-!
# Relative extension of marked triangles in diagram categories

We work over the fixed parameter map in two cell decompositions. First we
attach parameter simplices relative to the prescribed boundary. Within
each product with a parameter simplex, Mathlib's regular pairing inserts
a copy of the first row-one vertex in row zero. Only the resulting
two-dimensional cells need new marked edges.

The full subcomplex condition tests parameter vertices. It gives no
direct marking on the mixed edges of a family. Before attaching cells,
`normalize` changes those edges by homotopies relative to their vertices.
The square in `slide` uses the maximum of the two interval coordinates
to move a parameter edge to its terminal vertex. After filling, `restore`
extends the homotopy from the other end, keeping the new edges fixed.
This recovers the prescribed boundary exactly.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.DiagramHorns
open Limits HomotopicalAlgebra

section
variable {C : Type u} [Category.{v} C] {X Y E Z : C}

/-- Lifting with a fixed lower arrow, so that the hypotheses can depend on its cells. -/
def LiftOver (p : E ⟶ Z) (j : X ⟶ Y) (b : Y ⟶ Z) : Prop :=
  ∀ a : X ⟶ E, a ≫ p = j ≫ b → ∃ d : Y ⟶ E, j ≫ d = a ∧ d ≫ p = b

lemma attachLift {α : Type*} {A B : α → C} {g : ∀ i, A i ⟶ B i}
    {j : X ⟶ Y} (s : AttachCells g j) (p : E ⟶ Z) (b : Y ⟶ Z)
    (h : ∀ i, LiftOver p (g (s.π i)) (s.cell i ≫ b)) : LiftOver p j b := by
  intro a e
  have w (i : s.ι) : (s.cofan₁.inj i ≫ s.g₁ ≫ a) ≫ p =
      g (s.π i) ≫ s.cell i ≫ b := by
    rw [Category.assoc, Category.assoc, e, s.isPushout.w_assoc, s.hm_assoc, s.cell_def_assoc]
  choose d l r using fun i => h i _ (w i)
  let m := Cofan.IsColimit.desc s.isColimit₂ d
  have dm (i : s.ι) : s.cofan₂.inj i ≫ m = d i := Cofan.IsColimit.fac _ _ _
  have u : s.g₁ ≫ a = s.m ≫ m := by
    apply Cofan.IsColimit.hom_ext s.isColimit₁
    intro i
    rw [s.hm_assoc, dm, l]
  refine ⟨s.isPushout.desc a m u,s.isPushout.inl_desc ..,?_⟩
  apply s.hom_ext
  · rw [← Category.assoc,s.isPushout.inl_desc,e]
  · intro i
    rw [s.cell_def,Category.assoc,← Category.assoc s.g₂,s.isPushout.inr_desc,
      ← Category.assoc,dm,r,s.cell_def_assoc,Category.assoc]

lemma complexLift {α : ℕ → Type*} {A B : ∀ j, α j → C}
    {g : ∀ j i, A j i ⟶ B j i} {j : X ⟶ Y}
    (s : RelativeCellComplex g j) (p : E ⟶ Z) (b : Y ⟶ Z)
    (h : ∀ c : s.Cells, LiftOver p (g c.j c.i) (c.ι ≫ b)) : LiftOver p j b := by
  intro a e
  let L (n : ℕ) := {d : s.F.obj n ⟶ E // d ≫ p = s.incl.app n ≫ b}
  have step (n : ℕ) (d : L n) :
      ∃ d' : L (n+1), s.F.map (homOfLE (Nat.le_succ n)) ≫ d'.val = d.val := by
    let t := s.attachCells n (not_isMax n)
    have hc (i : t.ι) : LiftOver p (g n (t.π i)) (t.cell i ≫ s.incl.app (Order.succ n) ≫ b) := by
      rw [← Category.assoc]
      exact h ⟨n,not_isMax n,i⟩
    obtain ⟨d',l,r⟩ := attachLift t p _ hc d.val (by rw [d.property]; simp)
    exact ⟨⟨d',r⟩,l⟩
  have e₀ : (s.isoBot.hom ≫ a) ≫ p = s.incl.app 0 ≫ b := by
    apply (cancel_epi s.isoBot.inv).mp
    rw [Category.assoc,s.isoBot.inv_hom_id_assoc,e]
    exact (s.fac_assoc b).symm
  let q : ∀ n, L n := Nat.rec ⟨_,e₀⟩ (fun n d => (step n d).choose)
  have compat (n m : ℕ) (le : n ≤ m) :
      s.F.map (homOfLE le) ≫ (q m).val = (q n).val := by
    induction le with
    | refl => simp
    | @step m h ih =>
      rw [show homOfLE (Nat.le.step h) = homOfLE h ≫ homOfLE (Nat.le_succ m) from rfl,
        Functor.map_comp, Category.assoc]
      exact (congrArg (s.F.map (homOfLE h) ≫ ·) (step m (q m)).choose_spec).trans ih
  let z : Cocone s.F :=
    { pt := E
      ι := { app := fun n => (q n).val
             naturality := fun n m f => (compat n m (leOfHom f)).trans (Category.comp_id _).symm } }
  have fac (n : ℕ) : s.incl.app n ≫ s.isColimit.desc z = (q n).val := s.isColimit.fac z n
  refine ⟨s.isColimit.desc z,?_,?_⟩
  · refine (congrArg (· ≫ s.isColimit.desc z) s.fac.symm).trans ?_
    rw [Category.assoc,fac]
    exact s.isoBot.inv_hom_id_assoc a
  · apply s.isColimit.hom_ext
    intro n
    change s.incl.app n ≫ _ ≫ p = _
    rw [← Category.assoc,fac]
    exact (q n).property
end

section
variable {X E Z : SSet.{u}} {A : X.Subcomplex}

lemma pairingLift (P : A.PairingCore) [P.IsRegular] (p : E ⟶ Z) (b : X ⟶ Z)
    (h : ∀ s, LiftOver p (horn _ (P.index s)).ι (yonedaEquiv.symm (P.simplex s) ≫ b)) :
    LiftOver p A.ι b := by
  let f := P.pairing.rankFunction
  apply complexLift f.relativeCellComplex
  intro γ
  let c : f.Cell γ.j := γ.k
  change LiftOver p c.horn.ι (((c.ιSigmaStdSimplex ≫ f.b γ.j) ≫
    (f.filtration (Order.succ γ.j)).ι) ≫ b)
  rw [c.ι_b,c.mapToSucc_ι]
  clear_value c
  obtain ⟨x,hx⟩ := c
  obtain ⟨s,rfl⟩ := P.equivII.surjective x
  unfold Subcomplex.Pairing.RankFunction.Cell.horn
    Subcomplex.Pairing.RankFunction.Cell.index Subcomplex.Pairing.RankFunction.Cell.map
  simp only [Subcomplex.Pairing.RankFunction.Cell.dim]
  generalize_proofs e a₁ a₂ a₃ a₄ a₅
  revert e a₅
  rw [← P.type₁_pairing]
  intros
  change LiftOver p (horn _ ((P.isUniquelyCodimOneFace s).index rfl)).ι (yonedaEquiv.symm (P.simplex s) ≫ b)
  rw [P.isUniquelyCodimOneFace_index]
  exact h s
end

section
variable {X T E Z V : SSet.{u}} (S : X.Subcomplex) (p : E ⟶ Z)

abbrev constraint : Mapping X E ⟶ Mapping S E ⊗ Mapping X Z :=
  CartesianMonoidalCategory.lift ((pre S.ι).app E) ((ihom X).map p)

abbrev dataMap (a : (S : SSet) ⊗ T ⟶ E) (b : X ⊗ T ⟶ Z) :=
  CartesianMonoidalCategory.lift (curry a) (curry b)

lemma constraint_eq (a : (S : SSet) ⊗ T ⟶ E) (b : X ⊗ T ⟶ Z)
    (g : V ⟶ Mapping X E) (i : V ⟶ T) :
    g ≫ constraint S p = i ≫ dataMap S a b ↔
    (S.ι ▷ V) ≫ uncurry g = (S : SSet) ◁ i ≫ a ∧ uncurry g ≫ p = X ◁ i ≫ b := by
  unfold constraint dataMap
  constructor
  · intro h
    have l := congrArg (fun f => uncurry (f ≫ fst _ _)) h
    have r := congrArg (fun f => uncurry (f ≫ snd _ _)) h
    simp only [Category.assoc,lift_fst,lift_snd,uncurry_natural_left,uncurry_curry] at l r
    exact ⟨l,r⟩
  · rintro ⟨l,r⟩
    apply CartesianMonoidalCategory.hom_ext <;> apply uncurry_injective <;>
      simp only [Category.assoc,lift_fst,lift_snd,uncurry_pre_app,uncurry_natural_right]
    · rw [l,uncurry_natural_left,uncurry_curry]
    · rw [r,uncurry_natural_left,uncurry_curry]

open Subcomplex.unionProd in
lemma liftBox (U : T.Subcomplex) (a : (S : SSet) ⊗ T ⟶ E) (b : X ⊗ T ⟶ Z)
    (ha : a ≫ p = S.ι ▷ T ≫ b) (h : LiftOver p (S.unionProd U).ι b) :
    LiftOver (constraint S p) U.ι (dataMap S a b) := by
  intro g hg
  obtain ⟨l,r⟩ := (constraint_eq S p a b g U.ι).mp hg
  let sq := isPushout S U
  let t := sq.desc _ _ l
  have w : t ≫ p = (S.unionProd U).ι ≫ b := by
    apply sq.hom_ext
    · rw [← Category.assoc,show ι₁ S U ≫ t = uncurry g from sq.inl_desc ..,r,ι₁_ι_assoc]
    · rw [← Category.assoc,show ι₂ S U ≫ t = a from sq.inr_desc ..,ha,ι₂_ι_assoc]
  obtain ⟨d,hd,k⟩ := h t w
  refine ⟨curry d,?_,?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,← ι₁_ι S U,Category.assoc,hd]
    exact sq.inl_desc ..
  · rw [← Category.id_comp (dataMap S a b),constraint_eq,uncurry_curry,k]
    simp only [whiskerLeft_id,Category.id_comp,and_true]
    rw [← ι₂_ι S U,Category.assoc,hd]
    exact sq.inr_desc ..

lemma liftParameters (i : V ⟶ T) [Mono i] (a : (S : SSet) ⊗ T ⟶ E) (b : X ⊗ T ⟶ Z)
    (ha : a ≫ p = S.ι ▷ T ≫ b)
    (h : ∀ (n : ℕ) (q : Δ[n] ⟶ T), LiftOver p (S.unionProd ∂Δ[n]).ι (X ◁ q ≫ b)) :
    LiftOver (constraint S p) i (dataMap S a b) := by
  apply complexLift (relativeCellComplexOfMono i)
  intro c
  let q : Δ[c.j] ⟶ T := c.ι
  have e : q ≫ dataMap S a b = dataMap S ((S : SSet) ◁ q ≫ a) (X ◁ q ≫ b) := by
    unfold dataMap
    apply CartesianMonoidalCategory.hom_ext <;> simp [curry_natural_left]
  change LiftOver _ ∂Δ[c.j].ι (q ≫ _)
  rw [e]
  apply liftBox _ _ _ _ _ _ (h _ q)
  rw [Category.assoc,ha,← Category.assoc,MonoidalCategory.whisker_exchange,Category.assoc]
end

section
variable {T E Z V : SSet.{u}} (p : E ⟶ Z) (b : Δ[2] ⊗ T ⟶ Z)

/-- The attaching simplex has adjacent vertices in rows zero and one
with the same parameter and it ends in row two. -/
def PivotFills : Prop :=
  ∀ (d : ℕ) (i : Fin (d+1)) (r : Δ[2] _⦋d+1⦌) (q : Δ[d+1] ⟶ T),
    r i.castSucc = 0 → r i.succ = 1 → r (Fin.last (d+1)) = 2 →
    (∃ (n : ℕ) (v : Δ[n] _⦋d+1⦌) (t : Δ[n] ⟶ T),
      v i.succ = v i.castSucc ∧ q = SSet.yonedaEquiv.symm v ≫ t) →
    LiftOver p (horn _ i.castSucc).ι
      (CartesianMonoidalCategory.lift (SSet.yonedaEquiv.symm r) q ≫ b)

open prodStdSimplex in
lemma pivotBox (h : PivotFills p b) (n : ℕ) (q : Δ[n] ⟶ T) :
    LiftOver p (Subcomplex.unionProd Λ[2,0] ∂Δ[n]).ι (Δ[2] ◁ q ≫ b) := by
  apply pairingLift (prodStdSimplex.pairingCore (m := 1) 0 n)
  intro s
  let r := (s.x.cast s.hd).simplex.1
  let v := (s.x.cast s.hd).simplex.2
  have last : r (Fin.last (s.d+1)) = 2 := by
    obtain ⟨j,hj⟩ := pairingCore.mem_range_left s.x s.hd 2 (by decide)
    have l := stdSimplex.monotone_apply r (Fin.le_last j)
    change r j = 2 at hj
    exact le_antisymm (Fin.le_last _) (hj ▸ l)
  have e := h s.d s.index r (SSet.yonedaEquiv.symm v ≫ q)
    s.isIndex.simplex_fst_castSucc s.isIndex.simplex_fst_succ last
    ⟨n,v,q,s.isIndex.simplex_snd_succ,rfl⟩
  change LiftOver p (horn _ s.index.castSucc).ι
    ((SSet.yonedaEquiv.symm (r,v) : Δ[s.d+1] ⟶ Δ[2] ⊗ Δ[n]) ≫ Δ[2] ◁ q ≫ b)
  rw [← Category.assoc]
  exact e

lemma pivotExtension (h : PivotFills p b) (i : V ⟶ T) [Mono i]
    (a : (Λ[2,0] : SSet) ⊗ T ⟶ E) (g : Δ[2] ⊗ V ⟶ E)
    (ha : a ≫ p = Λ[2,0].ι ▷ T ≫ b)
    (hg : g ≫ p = Δ[2] ◁ i ≫ b)
    (l : Λ[2,0].ι ▷ V ≫ g = (Λ[2,0] : SSet) ◁ i ≫ a) :
    ∃ d : Δ[2] ⊗ T ⟶ E, Δ[2] ◁ i ≫ d = g ∧ Λ[2,0].ι ▷ T ≫ d = a ∧ d ≫ p = b := by
  obtain ⟨w,u,v⟩ := liftParameters _ p i a b ha (pivotBox p b h) (curry g)
    (by rw [constraint_eq,uncurry_curry]; exact ⟨l,hg⟩)
  rw [← Category.id_comp (dataMap _ a b),constraint_eq] at v
  simp only [whiskerLeft_id,Category.id_comp] at v
  exact ⟨uncurry w,by rw [← uncurry_natural_left,u,uncurry_curry],v⟩
end

section Marked
variable {T Y K : SSet.{u}} (a : (Λ[2,0] : SSet) ⊗ T ⟶ Y)
    (R : T _⦋1⦌ → Y _⦋1⦌ → Prop)

abbrev crossing : Δ[2] _⦋1⦌ := (stdSimplex.δ 0).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

def Respects (b : K ⟶ Δ[2] ⊗ T) (h : K ⟶ Y) : Prop :=
  (∀ m (x : K.obj m) (hx : (b.app m x).1 ∈ Λ[2,0].obj m),
    h.app m x = a.app m (⟨_,hx⟩,(b.app m x).2)) ∧
  (∀ x : K _⦋1⦌, (b.app _ x).1 = crossing → R (b.app _ x).2 (h.app _ x))

def allowed : ((Δ[2] ⊗ T) ⊗ Y).Subcomplex where
  obj m := {z | (∀ n (f : m ⟶ n) (hx : Δ[2].map f z.1.1 ∈ Λ[2,0].obj n),
    Y.map f z.2 = a.app n (⟨_,hx⟩,T.map f z.1.2)) ∧
    ∀ f : m ⟶ op ⦋1⦌, Δ[2].map f z.1.1 = crossing → R (T.map f z.1.2) (Y.map f z.2)}
  map := by
    intro m n g z hz
    constructor
    · intro l f
      simpa only [Functor.map_comp,ConcreteCategory.comp_apply] using! hz.1 l (g ≫ f)
    · intro f
      simpa only [Functor.map_comp,ConcreteCategory.comp_apply] using! hz.2 (g ≫ f)

abbrev baseMap := (allowed a R).ι ≫ fst _ _
abbrev outputMap := (allowed a R).ι ≫ snd _ _

lemma respects_iff (b : K ⟶ Δ[2] ⊗ T) (h : K ⟶ Y) :
    Respects a R b h ↔ Subcomplex.range (CartesianMonoidalCategory.lift b h) ≤ allowed a R := by
  constructor
  · rintro ⟨l,r⟩ m _ ⟨x,rfl⟩
    constructor
    · intro n f
      have e := l n (K.map f x)
      rw [NatTrans.naturality_apply,NatTrans.naturality_apply] at e
      exact e
    · intro f
      have e := r (K.map f x)
      rw [NatTrans.naturality_apply,NatTrans.naturality_apply] at e
      exact e
  · intro e
    have aux (m) (x : K.obj m) : ((b.app m x,h.app m x) : ((Δ[2] ⊗ T) ⊗ Y).obj m) ∈
        (allowed a R).obj m := e m ⟨x,rfl⟩
    constructor
    · intro m x
      have hh := (aux m x).1 m (𝟙 m)
      simp at hh
      exact hh
    · intro x
      have hh := (aux _ x).2 (𝟙 _)
      simp at hh
      exact hh

def pack {b : K ⟶ Δ[2] ⊗ T} {h : K ⟶ Y} (e : Respects a R b h) :
    K ⟶ (allowed a R : SSet) :=
  Subcomplex.lift _ ((respects_iff a R b h).mp e)

lemma unpack (f : K ⟶ (allowed a R : SSet)) :
    Respects a R (f ≫ baseMap a R) (f ≫ outputMap a R) := by
  apply (respects_iff ..).mpr
  rintro m _ ⟨x,rfl⟩
  exact (f.app m x).property

lemma pack_ext (f g : K ⟶ (allowed a R : SSet))
    (l : f ≫ baseMap a R = g ≫ baseMap a R)
    (r : f ≫ outputMap a R = g ≫ outputMap a R) : f = g := by
  apply (cancel_mono (allowed a R).ι).mp
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,Category.assoc]; exact l
  · rw [Category.assoc,Category.assoc]; exact r

lemma allowedLift {U : K.Subcomplex} (b : K ⟶ Δ[2] ⊗ T)
    (h : ∀ g : (U : SSet) ⟶ Y, Respects a R (U.ι ≫ b) g →
      ∃ d : K ⟶ Y, U.ι ≫ d = g ∧ Respects a R b d) :
    LiftOver (baseMap a R) U.ι b := by
  intro f e
  have l := unpack a R f
  rw [e] at l
  obtain ⟨d,k,r⟩ := h _ l
  refine ⟨pack a R r,pack_ext a R _ _ ?_ ?_,rfl⟩
  · rw [Category.assoc,e]; rfl
  · rw [Category.assoc]; exact k

lemma crossing_out : crossing.{u} ∉ Λ[2,0].obj (op ⦋1⦌) := by
  rw [mem_horn_iff_notMem_range]
  rintro ⟨j,hj,k⟩
  apply k
  fin_cases j
  · contradiction
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

lemma markedExtension (h : PivotFills (baseMap a R) (𝟙 _)) {V : SSet.{u}}
    (i : V ⟶ T) [Mono i] (g : Δ[2] ⊗ V ⟶ Y) (hg : Respects a R (Δ[2] ◁ i) g) :
    ∃ w : Δ[2] ⊗ T ⟶ Y, Δ[2] ◁ i ≫ w = g ∧ Respects a R (𝟙 _) w := by
  have ha : Respects a R (Λ[2,0].ι ▷ T) a := by
    refine ⟨fun _ _ _ => rfl,fun x e => False.elim (crossing_out ?_)⟩
    rw [← e]
    exact x.1.property
  have l : Λ[2,0].ι ▷ V ≫ pack a R hg = (Λ[2,0] : SSet) ◁ i ≫ pack a R ha := by
    apply pack_ext
    · rfl
    · ext m x
      exact hg.1 m (x.1.val,x.2) x.1.property
  obtain ⟨d,u,_,v⟩ := pivotExtension _ _ h i _ _ (Category.comp_id _).symm
    (Category.comp_id _).symm l
  have k := unpack a R d
  rw [v] at k
  exact ⟨_,by rw [← Category.assoc,u]; rfl,k⟩

lemma initialFaces {d : ℕ} (i : Fin (d+1)) (r : Δ[2] _⦋d+1⦌)
    (r₁ : r i.succ = 1) (r₂ : r (Fin.last (d+1)) = 2)
    {m : SimplexCategoryᵒᵖ} (x : Δ[d+1].obj m)
    (hx : (SSet.yonedaEquiv.symm r).app m x ∈ Λ[2,0].obj m) :
    x ∈ Λ[d+1,i.castSucc].obj m := by
  rw [mem_horn_iff,ne_eq,Set.eq_univ_iff_forall] at hx ⊢
  intro e
  have liftRow (j : Fin (d+2)) (hj : j ≠ i.castSucc) :
      r j ∈ Set.range (stdSimplex.asOrderHom ((SSet.yonedaEquiv.symm r).app m x)) := by
    obtain ⟨l,hl⟩ := (e j).resolve_right hj
    exact ⟨l,congrArg r hl⟩
  apply hx
  intro j
  fin_cases j
  · exact Or.inr rfl
  · have h := liftRow i.succ Fin.castSucc_lt_succ.ne'
    rw [r₁] at h
    exact Or.inl h
  · have h := liftRow (Fin.last _) (Fin.castSucc_lt_last i).ne'
    rw [r₂] at h
    exact Or.inl h

abbrev firstEdge (d : ℕ) : Δ[d+1] _⦋1⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun j : Fin 2 => (⟨j.val, by omega⟩ : Fin (d+2)), fun _ _ h => h⟩)

lemma pivotFirst {d n : ℕ} (v : Δ[n] _⦋d+1⦌) (t : Δ[n] ⟶ T)
    (hv : v (Fin.succ 0) = v (Fin.castSucc 0)) :
    ∃ x, (SSet.yonedaEquiv.symm v ≫ t).app _ (firstEdge d) = T.σ 0 x := by
  let x : Vertex Δ[n] := stdSimplex.const n (v 0) _
  have e : (SSet.yonedaEquiv.symm v).app _ (firstEdge d) = Δ[n].σ 0 x := by
    ext j
    fin_cases j
    · rfl
    · exact congrArg Fin.val hv
  exact ⟨t.app _ x,(congrArg (t.app _) e).trans (NatTrans.naturality_apply t (SimplexCategory.σ 0).op x)⟩

abbrev rows {d : ℕ} (r : Δ[2] _⦋d⦌) (q : Δ[d] ⟶ T) :=
  CartesianMonoidalCategory.lift (SSet.yonedaEquiv.symm r) q

def LargeOuter : Prop :=
  ∀ (d : ℕ) (_ : 2 ≤ d) (r : Δ[2] _⦋d+1⦌) (q : Δ[d+1] ⟶ T),
    r 0 = 0 → r (Fin.succ 0) = 1 → r (Fin.last (d+1)) = 2 →
    (∃ x, q.app _ (firstEdge d) = T.σ 0 x) →
    ∀ h : (Λ[d+1,0] : SSet) ⟶ Y, Respects a R (Λ[d+1,0].ι ≫ rows r q) h →
      ∃ w : Δ[d+1] ⟶ Y, Λ[d+1,0].ι ≫ w = h

lemma largePivot [Quasicategory Y] (ho : LargeOuter a R)
    {d : ℕ} (hd : 2 ≤ d) (i : Fin (d+1)) (r : Δ[2] _⦋d+1⦌) (q : Δ[d+1] ⟶ T)
    (r₀ : r i.castSucc = 0) (r₁ : r i.succ = 1) (r₂ : r (Fin.last (d+1)) = 2)
    (dup : ∃ (n : ℕ) (v : Δ[n] _⦋d+1⦌) (t : Δ[n] ⟶ T),
      v i.succ = v i.castSucc ∧ q = SSet.yonedaEquiv.symm v ≫ t) :
    LiftOver (baseMap a R) (horn _ i.castSucc).ι (rows r q) := by
  apply allowedLift
  intro g hg
  have fill : ∃ w : Δ[d+1] ⟶ Y, Λ[d+1,i.castSucc].ι ≫ w = g := by
    by_cases h : i = 0
    · subst i
      obtain ⟨n,v,t,hv,rfl⟩ := dup
      exact ho d hd r _ r₀ r₁ r₂ (pivotFirst v t hv) g hg
    · obtain ⟨w,hw⟩ := Quasicategory.hornFilling
        (Fin.pos_of_ne_zero (show i.castSucc ≠ 0 by simpa using h)) (Fin.castSucc_lt_last i) g
      exact ⟨w,hw.symm⟩
  obtain ⟨w,rfl⟩ := fill
  refine ⟨w,rfl,?_,?_⟩
  · intro m x hx
    exact hg.1 m ⟨x,initialFaces i r r₁ r₂ x hx⟩ hx
  · intro x hx
    exact hg.2 ⟨x,by rw [horn_obj_eq_univ i.castSucc 1 (by omega)]; trivial⟩ hx

abbrev e02 := horn.face.{u} 0 (1 : Fin 3) (by decide)

lemma sameEnd {T : SSet.{u}} {n : ℕ} (v : Δ[n] _⦋2⦌) (t : Δ[n] ⟶ T)
    (hv : v 1 = v 0) :
    (SSet.yonedaEquiv.symm v ≫ t).app _ crossing = (SSet.yonedaEquiv.symm v ≫ t).app _ e02.val := by
  apply congrArg (t.app _)
  apply DFunLike.ext
  intro i
  fin_cases i
  · exact hv
  · rfl

def SmallOuter : Prop :=
  ∀ (q : Δ[2] ⟶ T), (∃ x, q.app _ (firstEdge 1) = T.σ 0 x) →
    q.app _ crossing = q.app _ e02.val →
    ∃ w : Δ[2] ⟶ Y,
      (∀ j (hj : j ≠ (0 : Fin 3)),
        w.app _ (horn.face 0 j hj).val = a.app _ (horn.face 0 j hj,q.app _ (horn.face 0 j hj).val)) ∧
      R (q.app _ crossing) (w.app _ crossing)

lemma smallPivot (hs : SmallOuter a R)
    (r : Δ[2] _⦋2⦌) (q : Δ[2] ⟶ T)
    (r₀ : r 0 = 0) (r₁ : r 1 = 1) (r₂ : r 2 = 2)
    (dup : ∃ x, q.app _ (firstEdge 1) = T.σ 0 x) (same : q.app _ crossing = q.app _ e02.val) :
    LiftOver (baseMap a R) Λ[2,0].ι (rows r q) := by
  have er : SSet.yonedaEquiv.symm r = 𝟙 Δ[2] := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply DFunLike.ext
    intro j
    fin_cases j
    · exact r₀
    · exact r₁
    · exact r₂
  unfold rows
  rw [er]
  apply allowedLift
  intro g hg
  obtain ⟨w,l,k⟩ := hs q dup same
  have hw : Λ[2,0].ι ≫ w = g := by
    apply horn.hom_ext
    intro j hj
    exact (l j hj).trans (hg.1 _ (horn.face 0 j hj) (horn.face 0 j hj).property).symm
  refine ⟨w,hw,?_,?_⟩
  · intro m x hx
    rw [← hw] at hg
    exact hg.1 m ⟨x,hx⟩ hx
  · intro x hx
    change x = crossing at hx
    subst x
    exact k

theorem extendMarked [Quasicategory Y] (hs : SmallOuter a R) (ho : LargeOuter a R)
    {V : SSet.{u}} (i : V ⟶ T) [Mono i] (g : Δ[2] ⊗ V ⟶ Y)
    (hg : Respects a R (Δ[2] ◁ i) g) :
    ∃ w : Δ[2] ⊗ T ⟶ Y, Δ[2] ◁ i ≫ w = g ∧ Respects a R (𝟙 _) w := by
  apply markedExtension a R _ i g hg
  intro d j r q r₀ r₁ r₂ dup
  rw [Category.comp_id]
  by_cases h : 2 ≤ d
  · exact largePivot a R ho h j r q r₀ r₁ r₂ dup
  have ne : j.succ ≠ Fin.last (d+1) := by
    intro e
    rw [e,r₂] at r₁
    contradiction
  have hj : j.val ≠ d := fun e => ne (Fin.ext (congrArg Nat.succ e))
  obtain rfl : d = 1 := by omega
  obtain rfl : j = 0 := Fin.ext (by change j.val = 0; omega)
  obtain ⟨n,v,t,hv,rfl⟩ := dup
  exact smallPivot a R hs r _ r₀ r₁ r₂ (pivotFirst v t hv) (sameEnd v t hv)
end Marked

section Change
open SSet.relativeCellComplexOfMono
variable {U K E Y : SSet.{u}}

/-- First attach all the missing edges using the specified lifts. The remaining
simplices use ordinary lifting for the projection. -/
lemma prescribeEdges (p : E ⟶ Y) (j : U ⟶ K) [Mono j]
    (allV : Function.Surjective (j.app (op ⦋0⦌)))
    (f : K ⟶ Y) (a : U ⟶ E) (ha : a ≫ p = j ≫ f)
    (e : ∀ x : K _⦋1⦌, x ∉ Set.range (j.app _) → (Δ[1] ⟶ E))
    (he : ∀ x hx, e x hx ≫ p = SSet.yonedaEquiv.symm x ≫ f)
    (hv : ∀ x hx (z : Vertex Δ[1]) (y : Vertex U),
      j.app _ y = (SSet.yonedaEquiv.symm x).app _ z → (e x hx).app _ z = a.app _ y)
    (hp : ∀ (S : K.Subcomplex) (k : U ⟶ (S : SSet)), k ≫ S.ι = j →
      ∀ w : (S : SSet) ⟶ E, k ≫ w = a → w ≫ p = S.ι ≫ f →
      ∃ z : K ⟶ E, S.ι ≫ z = w ∧ z ≫ p = f) :
    ∃ w : K ⟶ E, j ≫ w = a ∧ w ≫ p = f ∧
      ∀ x hx, SSet.yonedaEquiv.symm x ≫ w = e x hx := by
  let L := skeletonOfMono j
  have le : L 1 ≤ Subcomplex.range j := by
    rw [Subcomplex.le_iff_contains_nonDegenerate]
    intro n x h
    rcases (mem_skeletonOfMono_obj_iff_of_nonDegenerate j x 1).mp h with h|h
    · exact h
    · obtain rfl : n = 0 := by omega
      exact allV _
  let g := Subcomplex.homOfLE le ≫ (asIso (Subcomplex.toRange j)).inv
  have gj : g ≫ j = (L 1).ι := by
    have eq : (asIso (Subcomplex.toRange j)).inv ≫ j = (Subcomplex.range j).ι := by
      rw [← cancel_epi (asIso (Subcomplex.toRange j)).hom,Iso.hom_inv_id_assoc]; rfl
    rw [show g = _ from rfl,Category.assoc,eq]; rfl
  let d (c : Cell j 1) := e c.simplex c.notMem
  let m := Sigma.desc d
  have dm (c : Cell j 1) : c.ιSigmaStdSimplex ≫ m = d c := Sigma.ι_comp_desc _ _
  have agree : t j 1 ≫ g ≫ a = l j 1 ≫ m := by
    apply Sigma.hom_ext
    intro c
    change c.ιSigmaBoundary ≫ _ = _
    rw [c.ι_l_assoc,dm]
    apply SSet.boundary.hom_ext
    intro i
    apply SSet.yonedaEquiv.injective
    symm
    apply hv
    change (_ ≫ _ ≫ _ ≫ g ≫ j).app _ _ = _
    rw [gj,c.ι_t_ι_eq_ι_l_b_ι,c.ι_b_ι]
    rfl
  let s := isPushout j 1
  let w := s.desc _ _ agree
  have left : r j 1 ≫ w = g ≫ a := s.inl_desc ..
  have right : b j 1 ≫ w = m := s.inr_desc ..
  have hw : w ≫ p = (L 2).ι ≫ f := by
    apply s.hom_ext
    · rw [← Category.assoc,left,Category.assoc,ha,← Category.assoc,gj]; rfl
    · rw [← Category.assoc,right]
      apply Sigma.hom_ext
      intro c
      change c.ιSigmaStdSimplex ≫ _ = _
      rw [← Category.assoc,dm,c.ι_b_ι_assoc]
      exact he _ _
  let k := Subcomplex.lift j (show Subcomplex.range j ≤ L 1 from le_sup_left)
  have kg : k ≫ g = 𝟙 U := by rw [← cancel_mono j,Category.assoc,gj,Category.id_comp]; rfl
  have kw : (k ≫ r j 1) ≫ w = a := by rw [Category.assoc,left,← Category.assoc,kg,Category.id_comp]
  obtain ⟨z,hz,hf⟩ := hp _ (k ≫ r j 1) rfl w kw hw
  refine ⟨z,?_,hf,?_⟩
  · change ((k ≫ r j 1) ≫ (L 2).ι) ≫ z = _
    rw [Category.assoc,hz,kw]
  · intro x hx
    have nd : x ∈ K.nonDegenerate 1 := by
      rw [mem_nonDegenerate_iff_notMem_degenerate,degenerate_eq_iUnion_range_σ]
      rintro h
      obtain ⟨i,y,rfl⟩ := Set.mem_iUnion.mp h
      obtain ⟨u,rfl⟩ := allV y
      exact hx ⟨U.σ i u,NatTrans.naturality_apply j (SimplexCategory.σ i).op u⟩
    let c : Cell j 1 := ⟨x,nd,hx⟩
    change c.map ≫ z = _
    rw [← c.ι_b_ι,Category.assoc,Category.assoc,hz,right,dm]
end Change

namespace Adjustment
open MotMappingCore Pointwise Comparison MotMappingPointwise MotMappingExistence
open MappingUniversal MotKan MotYonedaFree.Transport
variable {D : SSet.{v}}
open MotMappingPointwise.Border MappingUniversal.Square

abbrev IsEquivArrow (x : Vertex (Arr D)) :=
  Good (SSet.yonedaEquiv (unname x))

lemma constantGood [D.Quasicategory] (x : Vertex (Arr D)) (h : IsEquivArrow x) (T : SSet.{v}) :
    Good ((Pointwise.flip T D 1).symm (SSet.const x)) := by
  have k := readGood (SSet.const (X := 𝟙_ SSet) x) h T
  rwa [comp_const] at k

/-- Relative lifting on the endpoint fibers. Fill the half of the square
with both short sides prescribed, then use invertibility on the other half. -/
lemma endpointLocal [D.Quasicategory] (i : Fin 2) (x y : Vertex (Arr D))
    (hx : IsEquivArrow x) (hy : IsEquivArrow y) : Border.Local (evalAt D 1 i) x y := by
  intro T U a b s t l r w
  fin_cases i
  · obtain ⟨upper,h₂,h₀,k⟩ := liftSpine U.ι b (SSet.const y) (tri a 1)
      (by rw [const_comp]; exact r) ((left a).trans w) (by rw [top,t,comp_const])
    obtain ⟨lower,g₂,g₁,m⟩ := liftLeft U.ι (SSet.const x) (upper ≫ edgeRestriction D 1)
      (tri a 0) (by rw [(faceEnds upper).1,h₂,const_comp]; exact l.symm)
      (constantGood x hx T) (by rw [bottom,s,comp_const]) (by rw [← Category.assoc,k,seam])
    obtain ⟨z,p,q⟩ := Square.glue lower upper g₁
    refine ⟨z,by rw [← bottom,p,g₂],by rw [← top,q,h₀],?_,?_⟩
    · apply Square.ext <;> rw [triPre]
      · rw [p,m]
      · rw [q,k]
    · exact (left z).symm.trans (by rw [q,h₂])
  · obtain ⟨lower,h₂,h₀,k⟩ := liftSpine U.ι (SSet.const x) b (tri a 0)
      (by rw [const_comp]; exact l.symm) (by rw [bottom,s,comp_const]) ((right a).trans w)
    obtain ⟨upper,g₀,g₁,m⟩ := liftRight U.ι (SSet.const y) (lower ≫ edgeRestriction D 1)
      (tri a 1) (by rw [(faceEnds lower).2.1,h₀,const_comp]; exact r.symm)
      (constantGood y hy T) (by rw [top,t,comp_const]) (by rw [← Category.assoc,k,seam])
    obtain ⟨z,p,q⟩ := Square.glue lower upper g₁.symm
    refine ⟨z,by rw [← bottom,p,h₂],by rw [← top,q,g₀],?_,?_⟩
    · apply Square.ext <;> rw [triPre]
      · rw [p,k]
      · rw [q,m]
    · exact (right z).symm.trans (by rw [p,h₀])

lemma innerEnd [D.Quasicategory] (i : Fin 2) : InnerFibration (evalAt D 1 i) := by
  have := endsInner D
  constructor
  rintro _ _ _ ⟨j,l,r⟩
  refine ⟨fun {a b} w => ?_⟩
  have : HasLiftingProperty Λ[_,j].ι (ends (src D) (tgt D)) :=
    mem_innerFibrations _ _ ⟨j,l,r⟩
  fin_cases i
  · obtain ⟨d,h⟩ := Quasicategory.hornFilling l r (a ≫ tgt D)
    have q : CommSq a Λ[_,j].ι (ends (src D) (tgt D)) (lift b d) :=
      ⟨CartesianMonoidalCategory.hom_ext _ _ w.w h⟩
    exact ⟨⟨q.lift,q.fac_left,congrArg (· ≫ fst D D) q.fac_right⟩⟩
  · obtain ⟨d,h⟩ := Quasicategory.hornFilling l r (a ≫ src D)
    have q : CommSq a Λ[_,j].ι (ends (src D) (tgt D)) (lift d b) :=
      ⟨CartesianMonoidalCategory.hom_ext _ _ h w.w⟩
    exact ⟨⟨q.lift,q.fac_left,congrArg (· ≫ snd D D) q.fac_right⟩⟩

lemma diagonalGood (x : Vertex D) : IsEquivArrow (frozen Δ[1] x) := by
  unfold IsEquivArrow unname
  rw [frozenEq,comp_const]
  have e : SSet.yonedaEquiv (SSet.const (X := Δ[1]) x) = D.σ 0 x := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply,← stdSimplex.σ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,comp_const]
  rw [e]
  exact goodConstant _ _

lemma evDiagonal (i : Fin 2) (x : Vertex D) :
    (evalAt D 1 i).app _ (frozen Δ[1] x) = x := by
  have e : diagonal Δ[1] D ≫ evalAt D 1 i = 𝟙 D := by
    rw [← end_uncurry,diagonal,uncurry_curry]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) x

variable {U K Y : SSet.{u}}

def Stationary (f : K ⟶ Y) (h : K ⟶ Arr Y) : Prop :=
  ∀ x : Vertex K, h.app _ x = frozen Δ[1] (f.app _ x)

lemma adjust [Quasicategory Y] (i : Fin 2) (j : U ⟶ K) [Mono j]
    (allV : Function.Surjective (j.app (op ⦋0⦌)))
    (f : K ⟶ Y) (a : U ⟶ Arr Y) (ha : a ≫ evalAt Y 1 i = j ≫ f)
    (va : Stationary (j ≫ f) a)
    (P : K _⦋1⦌ → (Δ[1] ⟶ Arr Y) → Prop)
    (e : ∀ x : K _⦋1⦌, x ∉ Set.range (j.app _) →
      ∃ d : Δ[1] ⟶ Arr Y, d ≫ evalAt Y 1 i = SSet.yonedaEquiv.symm x ≫ f ∧
        Stationary (SSet.yonedaEquiv.symm x ≫ f) d ∧ P x d) :
    ∃ w : K ⟶ Arr Y, j ≫ w = a ∧ w ≫ evalAt Y 1 i = f ∧ Stationary f w ∧
      ∀ x : K _⦋1⦌, x ∉ Set.range (j.app _) → P x (SSet.yonedaEquiv.symm x ≫ w) := by
  choose d hd vd pd using e
  have hv (x) (hx) (z : Vertex Δ[1]) (y : Vertex U)
      (l : j.app _ y = (SSet.yonedaEquiv.symm x).app _ z) :
      (d x hx).app _ z = a.app _ y := by
    rw [va,vd]
    simp only [NatTrans.comp_app,ConcreteCategory.comp_apply,l]
  have hp (S : K.Subcomplex) (k : U ⟶ (S : SSet)) (hk : k ≫ S.ι = j)
      (w : (S : SSet) ⟶ Arr Y) (kw : k ≫ w = a) (hw : w ≫ evalAt Y 1 i = S.ι ≫ f) :
      ∃ z : K ⟶ Arr Y, S.ι ≫ z = w ∧ z ≫ evalAt Y 1 i = f := by
    have vs (x : Vertex (S : SSet)) : w.app _ x = frozen Δ[1] (f.app _ x.val) := by
      obtain ⟨y,hy⟩ := allV x.val
      rw [← hk] at hy
      have l : k.app _ y = x := Subtype.ext hy
      rw [← l]
      change (k ≫ w).app _ y = frozen _ ((k ≫ S.ι ≫ f).app _ y)
      rw [kw,← Category.assoc,hk,va]
    have := innerEnd (D := Y) i
    obtain ⟨z,r,l,_⟩ := relativeLift _ f S w hw (fun x => frozen Δ[1] (f.app _ x))
      (fun _ => evDiagonal i _) vs
      (fun _ _ _ => endpointLocal i _ _ (diagonalGood _) (diagonalGood _))
    exact ⟨z,l,r⟩
  obtain ⟨w,l,r,k⟩ := prescribeEdges _ j allV f a ha d hd hv hp
  refine ⟨w,l,r,?_,fun x hx => by rw [k x hx]; exact pd x hx⟩
  intro x
  obtain ⟨y,rfl⟩ := allV x
  change (j ≫ w).app _ y = _
  rw [l,va]
  rfl
end Adjustment

open Adjustment MotMappingCore.Pointwise.Comparison MotMappingPointwise.Border
section Normalize
variable {T V Y : SSet.{u}} (a : (Λ[2,0] : SSet) ⊗ T ⟶ Y)
    (R : T _⦋1⦌ → Y _⦋1⦌ → Prop) (U : T.Subcomplex)

abbrev leftWall (V : SSet.{u}) := Λ[2,0].ι ▷ V

lemma wallVertices (V : SSet.{u}) :
    Function.Surjective ((leftWall V).app (op ⦋0⦌)) := by
  rintro ⟨x,y⟩
  exact ⟨(⟨x,by rw [horn_obj_zero]; trivial⟩,y),rfl⟩

lemma isCrossing (x : Δ[2] _⦋1⦌) (hx : x ∉ Λ[2,0].obj _) : x = crossing := by
  rw [mem_horn_iff_notMem_range] at hx
  push Not at hx
  obtain ⟨i,hi⟩ := hx 1 (by decide)
  obtain ⟨j,hj⟩ := hx 2 (by decide)
  have l : i < j := lt_of_not_ge (fun e => by
    have : x j ≤ x i := stdSimplex.monotone_apply x e
    rw [hi,hj] at this
    contradiction)
  obtain rfl : i = 0 := by exact Fin.ext (show i.val = 0 by omega)
  obtain rfl : j = 1 := by exact Fin.ext (show j.val = 1 by omega)
  apply DFunLike.ext
  intro k
  fin_cases k
  · exact hi
  · exact hj

def CanMark (g : Δ[2] ⊗ (U : SSet) ⟶ Y) : Prop :=
  ∀ z : (U : SSet) _⦋1⦌,
    let f := (SSet.yonedaEquiv.symm (crossing,z) : Δ[1] ⟶ Δ[2] ⊗ (U : SSet)) ≫ g
    ∃ d : Δ[1] ⟶ Arr Y, d ≫ evalAt Y 1 0 = f ∧ Stationary f d ∧
      R z.val (SSet.yonedaEquiv (d ≫ evalAt Y 1 1))

lemma normalize [Quasicategory Y] (g : Δ[2] ⊗ (U : SSet) ⟶ Y)
    (l : leftWall (U : SSet) ≫ g = (Λ[2,0] : SSet) ◁ U.ι ≫ a)
    (m : CanMark R U g) :
    ∃ w : Δ[2] ⊗ (U : SSet) ⟶ Arr Y,
      leftWall (U : SSet) ≫ w = still ((Λ[2,0] : SSet) ◁ U.ι ≫ a) ∧
      w ≫ evalAt Y 1 0 = g ∧ Stationary g w ∧
      Respects a R (Δ[2] ◁ U.ι) (w ≫ evalAt Y 1 1) := by
  let P (x : (Δ[2] ⊗ (U : SSet)) _⦋1⦌) (d : Δ[1] ⟶ Arr Y) :=
    R x.2.val (SSet.yonedaEquiv (d ≫ evalAt Y 1 1))
  have e (x : (Δ[2] ⊗ (U : SSet)) _⦋1⦌) (hx : x ∉ Set.range ((leftWall (U : SSet)).app _)) :
      ∃ d : Δ[1] ⟶ Arr Y, d ≫ evalAt Y 1 0 = SSet.yonedaEquiv.symm x ≫ g ∧
        Stationary (SSet.yonedaEquiv.symm x ≫ g) d ∧ P x d := by
    obtain ⟨x,z⟩ := x
    obtain rfl := isCrossing x (fun h => hx ⟨(⟨x,h⟩,z),rfl⟩)
    exact m z
  have : Mono (leftWall (U : SSet)) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    rintro ⟨x,y⟩ ⟨z,t⟩ h
    change (x.val,y) = (z.val,t) at h
    exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  obtain ⟨w,k,r,v,h⟩ := adjust 0 _ (wallVertices _) g (still (_ ≫ g))
    (stillEnd _ _) (stillVertex _) P e
  rw [l] at k
  refine ⟨w,k,r,v,?_,?_⟩
  · intro n x hx
    have s : leftWall (U : SSet) ≫ w ≫ evalAt Y 1 1 = (Λ[2,0] : SSet) ◁ U.ι ≫ a := by
      rw [← Category.assoc,k,stillEnd]
    let y : ((Λ[2,0] : SSet) ⊗ (U : SSet)).obj n := (⟨x.1,hx⟩,x.2)
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app s n) y
    change (w ≫ evalAt Y 1 1).app n x = a.app n (⟨x.1,hx⟩,x.2.val)
    exact eq
  · intro x hx
    have ne : x ∉ Set.range ((leftWall (U : SSet)).app _) := by
      rintro ⟨z,rfl⟩
      exact crossing_out (hx ▸ z.1.property)
    have e' := h x ne
    unfold P at e'
    rw [Category.assoc,SSet.yonedaEquiv_symm_comp,Equiv.apply_symm_apply] at e'
    exact e'

lemma detectAtEdge {K : SSet.{u}} (x : K _⦋1⦌) (f g : K ⟶ Y)
    (e : SSet.yonedaEquiv.symm x ≫ f = SSet.yonedaEquiv.symm x ≫ g) :
    f.app _ x = g.app _ x := by
  rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp] at e
  exact SSet.yonedaEquiv.symm.injective e

open Subcomplex.unionProd in
lemma restore [Quasicategory Y] (w : Δ[2] ⊗ (U : SSet) ⟶ Arr Y)
    (hw : leftWall (U : SSet) ≫ w = still ((Λ[2,0] : SSet) ◁ U.ι ≫ a))
    (g : Δ[2] ⊗ (U : SSet) ⟶ Y) (wg : w ≫ evalAt Y 1 0 = g)
    (f : Δ[2] ⊗ T ⟶ Y) (wf : Δ[2] ◁ U.ι ≫ f = w ≫ evalAt Y 1 1)
    (hf : Respects a R (𝟙 _) f) :
    ∃ v : Δ[2] ⊗ T ⟶ Y, Δ[2] ◁ U.ι ≫ v = g ∧ leftWall T ≫ v = a ∧
      ∀ x : T _⦋1⦌, x ∉ U.obj _ → R x (v.app _ (crossing,x)) := by
  let S := Subcomplex.unionProd Λ[2,0] U
  let sq := isPushout Λ[2,0] U
  let t := sq.desc w (still a) (hw.trans (stillPre _ _).symm)
  have l : ι₁ Λ[2,0] U ≫ t = w := sq.inl_desc ..
  have r : ι₂ Λ[2,0] U ≫ t = still a := sq.inr_desc ..
  have wall : leftWall T ≫ f = a := by
    ext m x
    exact hf.1 m (x.1.val,x.2) x.1.property
  have ht : t ≫ evalAt Y 1 1 = S.ι ≫ f := by
    apply sq.hom_ext
    · rw [← Category.assoc,l,← wf]; rfl
    · rw [← Category.assoc,r,stillEnd,← wall]; rfl
  have vs : Function.Surjective ((ι₂ Λ[2,0] U).app (op ⦋0⦌)) := by
    intro x
    obtain ⟨y,hy⟩ := wallVertices T x.val
    exact ⟨y,Subtype.ext hy⟩
  have vt : Stationary (S.ι ≫ f) t := by
    intro x
    obtain ⟨y,rfl⟩ := vs x
    change (ι₂ Λ[2,0] U ≫ t).app _ y = frozen _ ((leftWall T ≫ f).app _ y)
    rw [r,wall,stillVertex]
  have allV : Function.Surjective (S.ι.app (op ⦋0⦌)) := by
    intro x
    obtain ⟨y,rfl⟩ := wallVertices T x
    exact ⟨(ι₂ Λ[2,0] U).app _ y,rfl⟩
  obtain ⟨z,k,_,_,e⟩ := adjust 1 S.ι allV f t ht vt
    (fun x d => d = still (SSet.yonedaEquiv.symm x ≫ f))
    (fun _ _ => ⟨_,stillEnd _ _,stillVertex _,rfl⟩)
  refine ⟨z ≫ evalAt Y 1 0,?_,?_,?_⟩
  · rw [← ι₁_ι Λ[2,0] U,Category.assoc,← Category.assoc S.ι,k,← Category.assoc,l,wg]
  · unfold leftWall
    rw [← ι₂_ι Λ[2,0] U,Category.assoc,← Category.assoc S.ι,k,← Category.assoc,r,stillEnd]
  · intro x hx
    have ne : (crossing,x) ∉ Set.range (S.ι.app (op ⦋1⦌)) := by
      rintro ⟨⟨y,hy⟩,h⟩
      change y = _ at h
      subst y
      exact hy.elim (fun t => hx t.2) (fun t => crossing_out t.1)
    have eq := congrArg (· ≫ evalAt Y 1 0) (e _ ne)
    rw [Category.assoc,stillEnd] at eq
    rw [detectAtEdge _ _ _ eq]
    exact hf.2 (crossing,x) rfl
end Normalize

open MotMappingCore MappingCore MotYonedaFree MotYonedaFree.Transport
section Spread
variable {A Y T P : SSet.{u}} {d : ℕ}

def swapFirst (X A P : SSet.{u}) : X ⊗ (A ⊗ P) ⟶ A ⊗ (X ⊗ P) :=
  (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom

def spread (t : P ⟶ Mapping Δ[d] (Mapping A Y)) : Δ[d] ⊗ (A ⊗ P) ⟶ Y :=
  swapFirst _ _ _ ≫ uncurry (uncurry t)

lemma spread_inj : Function.Injective (@spread A Y P d) := by
  intro s t e
  have eq : swapFirst A Δ[d] P ≫ spread s = swapFirst A Δ[d] P ≫ spread t := by rw [e]
  unfold spread at eq
  rw [← Category.assoc,← Category.assoc (swapFirst A _ _),
    show swapFirst A Δ[d] P ≫ swapFirst Δ[d] A P = 𝟙 _ from rfl,Category.id_comp,Category.id_comp] at eq
  exact uncurry_injective (uncurry_injective eq)

lemma spread_surj (f : Δ[d] ⊗ (A ⊗ P) ⟶ Y) :
    ∃ t : P ⟶ Mapping Δ[d] (Mapping A Y), spread t = f := by
  refine ⟨curry (curry (swapFirst _ _ _ ≫ f)),?_⟩
  rw [spread,uncurry_curry,uncurry_curry,← Category.assoc,
    show swapFirst Δ[d] A P ≫ swapFirst A Δ[d] P = 𝟙 _ from rfl,Category.id_comp]

lemma spread_face (t : P ⟶ Mapping Δ[2] (Mapping A Y)) (i : Fin 3) :
    spread (t ≫ edgeRestriction _ i) = stdSimplex.δ i ▷ (A ⊗ P) ≫ spread t := by
  rw [spread,edgeRestriction,uncurry_pre_app,uncurry_natural_left,spread]
  rfl

lemma spread_pre (t : P ⟶ Mapping Δ[d] (Mapping A Y)) (f : T ⟶ P) :
    spread (f ≫ t) = Δ[d] ◁ (A ◁ f) ≫ spread t := by
  rw [spread,uncurry_natural_left,uncurry_natural_left,spread]
  rfl

lemma spread_const (v : Vertex (Mapping Δ[1] (Mapping A Y))) :
    spread (SSet.const (X := P) v) = Δ[1] ◁ fst A P ≫ (β_ _ _).hom ≫ uncurry (unname v) := by
  rw [spread,unname,uncurry_natural_left,
    ← comp_const (toUnit P) v,uncurry_natural_left,uncurry_natural_left]
  rfl

lemma spread_vertex (a : P ⟶ Mapping Δ[1] (Mapping A Y)) (z : Vertex P)
    (α : A _⦋1⦌) (e : Δ[1] _⦋1⦌) :
    (spread a).app _ (e,α,P.σ 0 z) = (uncurry (unname (a.app _ z))).app _ (α,e) := by
  have k := spread_const (P := 𝟙_ SSet) (a.app _ z)
  rw [← const_comp,spread_pre] at k
  let x : (Δ[1] ⊗ (A ⊗ 𝟙_ SSet)) _⦋1⦌ := (e,α,PUnit.unit)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app k _) x
  have eq : P.σ 0 z = (SSet.const (X := 𝟙_ SSet) z).app (op ⦋1⦌) PUnit.unit := by
    change P.map (SimplexCategory.σ 0).op z = P.map (⦋1⦌.const ⦋0⦌ 0).op z
    rw [Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) (⦋1⦌.const ⦋0⦌ 0)]
  rw [eq]
  exact h

lemma sideEnd {B F : A ⟶ Y} (a : P ⟶ mappingSpace (Named B) (Named F)) :
    atEnd 0 _ ≫ spread (a ≫ forgetEndpoints _ _) = fst A P ≫ B ∧
    atEnd 1 _ ≫ spread (a ≫ forgetEndpoints _ _) = fst A P ≫ F := by
  exact (prismEquiv P B F a).property
end Spread

section Slide
variable {A P Y : SSet.{u}}

def joinTime : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun x => stdSimplex.objMk (stdSimplex.asOrderHom x.1 ⊔ stdSimplex.asOrderHom x.2)
  naturality := by intros; rfl

lemma joinStart : atEnd 0 _ ≫ joinTime.{u} = 𝟙 _ := by
  ext m x
  apply stdSimplex.ext
  intro j
  exact max_eq_right (Fin.zero_le _)

lemma joinFinish : atEnd 1 _ ≫ joinTime.{u} = SSet.const (stdSimplex.const 1 1 _) := by
  ext m x
  apply stdSimplex.ext
  intro j
  exact max_eq_left (Fin.le_last _)

lemma staticVertex (f : Δ[1] ⊗ Δ[1] ⟶ Y) (z : Vertex Δ[1]) (y : Vertex Y)
    (h : Δ[1] ◁ SSet.const (X := 𝟙_ SSet) z ≫ f = SSet.const y) :
    (curry f).app _ z = frozen Δ[1] y := by
  have k : SSet.const (X := 𝟙_ SSet) ((curry f).app _ z) = SSet.const (frozen Δ[1] y) := by
    apply uncurry_injective
    rw [← const_comp,uncurry_natural_left,uncurry_curry,h,frozenEq]
  have m := congrArg (toUnit Δ[0] ≫ ·) k
  rw [comp_const,comp_const] at m
  exact (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv m).trans (SSet.yonedaEquiv_const _))

lemma slide (h : Δ[1] ⊗ (A ⊗ P) ⟶ Y)
    (ends : ∀ i, ∃ b : A ⟶ Y, atEnd i _ ≫ h = fst A P ≫ b)
    (α : A _⦋1⦌) (τ : P _⦋1⦌) :
    let f := (SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),α,τ) :
      Δ[1] ⟶ Δ[1] ⊗ (A ⊗ P)) ≫ h
    ∃ d : Δ[1] ⟶ Arr Y, d ≫ evalAt Y 1 0 = f ∧ Stationary f d ∧
      SSet.yonedaEquiv (d ≫ evalAt Y 1 1) =
      h.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),α,P.σ 0 (P.δ 0 τ)) := by
  let u := SSet.yonedaEquiv.symm α
  let v := SSet.yonedaEquiv.symm τ
  let s := snd (Δ[1] : SSet.{u}) Δ[1]
  let l := CartesianMonoidalCategory.lift s (CartesianMonoidalCategory.lift (s ≫ u) (joinTime ≫ v))
  intro f
  have start : atEnd 0 _ ≫ l ≫ h = f := by
    unfold l
    simp only [comp_lift,← Category.assoc,joinStart,Category.id_comp]
    unfold f
    congr 1
    apply SSet.yonedaEquiv.injective
    erw [Equiv.apply_symm_apply]
    exact Prod.ext rfl (Prod.ext (Equiv.apply_symm_apply SSet.yonedaEquiv α) (Equiv.apply_symm_apply SSet.yonedaEquiv τ))
  refine ⟨curry (l ≫ h),by rw [← end_uncurry,uncurry_curry,start],?_,?_⟩
  · intro z
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    obtain ⟨b,hb⟩ := ends i
    let x : Vertex (Δ[1] : SSet.{u}) := stdSimplex.obj₀Equiv.symm i
    let c := SSet.const (X := 𝟙_ SSet) x
    let t := (Δ[1] ◁ c) ≫ l ≫ snd _ _
    have fact : Δ[1] ◁ c ≫ l = t ≫ atEnd i _ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc,Category.assoc,atEnd,lift_fst,lift_fst,comp_const]
        rfl
      · rw [Category.assoc,atEnd,lift_snd]; rfl
    have k : Δ[1] ◁ c ≫ l ≫ h = SSet.const (b.app _ (u.app _ x)) := by
      rw [← Category.assoc,fact,Category.assoc,hb,← Category.assoc,← const_comp,← const_comp]
      rfl
    have e : f.app _ x = b.app _ (u.app _ x) := by
      have he := congrArg (atEnd 0 _ ≫ ·) k
      rw [comp_const] at he
      have k' : c ≫ f = SSet.const (b.app _ (u.app _ x)) := by
        rw [← start]; exact he
      unfold c at k'
      rw [const_comp] at k'
      have m := congrArg (toUnit Δ[0] ≫ ·) k'
      rw [comp_const,comp_const] at m
      exact (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv m).trans (SSet.yonedaEquiv_const _))
    exact (staticVertex _ x _ k).trans (congrArg (frozen Δ[1]) e.symm)
  · rw [← end_uncurry,uncurry_curry]
    unfold l
    simp only [comp_lift,← Category.assoc,joinFinish]
    rw [SSet.yonedaEquiv_comp]
    apply congrArg (h.app _)
    refine Prod.ext rfl (Prod.ext (Equiv.apply_symm_apply SSet.yonedaEquiv α) ?_)
    change v.app _ (stdSimplex.const 1 1 _) = _
    change P.map _ τ = P.map _ (P.map _ τ)
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
    apply congrArg (fun k : op ⦋1⦌ ⟶ op ⦋1⦌ => P.map k τ)
    apply Quiver.Hom.unop_inj
    ext i : 3
    fin_cases i <;> rfl
end Slide

section Wall
variable {T V Y : SSet.{u}}

lemma makeWall (i b : Δ[1] ⊗ T ⟶ Y) (h : atEnd 0 T ≫ i = atEnd 0 T ≫ b) :
    ∃ a : (Λ[2,0] : SSet) ⊗ T ⟶ Y, horn₂₀.ι₀₁ ▷ T ≫ a = i ∧ horn₂₀.ι₀₂ ▷ T ≫ a = b := by
  apply (horn₂₀.isPushout.map (tensorRight T)).exists_desc
  change stdSimplex.δ 1 ▷ T ≫ i = stdSimplex.δ 1 ▷ T ≫ b
  rw [stdSimplex.δ_one_eq_const]
  exact congrArg (snd Δ[0] T ≫ ·) h

lemma wallEq (a : (Λ[2,0] : SSet) ⊗ T ⟶ Y) (j : V ⟶ T) (g : Δ[2] ⊗ V ⟶ Y)
    (l : stdSimplex.δ 2 ▷ V ≫ g = Δ[1] ◁ j ≫ horn₂₀.ι₀₁ ▷ T ≫ a)
    (r : stdSimplex.δ 1 ▷ V ≫ g = Δ[1] ◁ j ≫ horn₂₀.ι₀₂ ▷ T ≫ a) :
    leftWall V ≫ g = (Λ[2,0] : SSet) ◁ j ≫ a := by
  apply (horn₂₀.isPushout.map (tensorRight V)).hom_ext
  · exact l
  · exact r

lemma fromWall (a : (Λ[2,0] : SSet) ⊗ T ⟶ Y) (g : Δ[2] ⊗ T ⟶ Y)
    (h : leftWall T ≫ g = a) :
    stdSimplex.δ 2 ▷ T ≫ g = horn₂₀.ι₀₁ ▷ T ≫ a ∧
    stdSimplex.δ 1 ▷ T ≫ g = horn₂₀.ι₀₂ ▷ T ≫ a := by
  subst a
  exact ⟨rfl,rfl⟩

lemma extendWall [Quasicategory Y] (a : (Λ[2,0] : SSet) ⊗ T ⟶ Y)
    (R : T _⦋1⦌ → Y _⦋1⦌ → Prop) (U : T.Subcomplex)
    (hs : SmallOuter a R) (ho : LargeOuter a R)
    (g : Δ[2] ⊗ (U : SSet) ⟶ Y)
    (l : leftWall (U : SSet) ≫ g = (Λ[2,0] : SSet) ◁ U.ι ≫ a)
    (m : CanMark R U g) :
    ∃ v : Δ[2] ⊗ T ⟶ Y, Δ[2] ◁ U.ι ≫ v = g ∧ leftWall T ≫ v = a ∧
      ∀ x : T _⦋1⦌, x ∉ U.obj _ → R x (v.app _ (crossing,x)) := by
  obtain ⟨w,hw,wg,_,e⟩ := normalize a R U g l m
  obtain ⟨f,wf,hf⟩ := extendMarked a R hs ho U.ι _ e
  exact restore a R U w hw g wg f wf hf
end Wall

section ApplyLocal
variable {T Y K : SSet.{u}} {a : (Λ[2,0] : SSet) ⊗ T ⟶ Y}
  {R : T _⦋1⦌ → Y _⦋1⦌ → Prop} {b : K ⟶ Δ[2] ⊗ T} {g : K ⟶ Y}

lemma onWall (h : Respects a R b g) {m} (x : K.obj m) (r : (Λ[2,0] : SSet).obj m)
    (e : (b.app m x).1 = r.val) : g.app m x = a.app m (r,(b.app m x).2) := by
  rw [h.1 m x (e.symm ▸ r.property)]
  exact congrArg (fun t : (Λ[2,0] : SSet).obj m => a.app m (t,(b.app m x).2)) (Subtype.ext e)

lemma onFirst (h : Respects a R b g) {m} (x : K.obj m) (r : Δ[1].obj m)
    (e : (b.app m x).1 = (stdSimplex.δ 2).app _ r)
    {p : Δ[1] ⊗ T ⟶ Y} (hp : horn₂₀.ι₀₁ ▷ T ≫ a = p) :
    g.app m x = p.app m (r,(b.app m x).2) := by
  rw [← hp]
  exact onWall h x (horn₂₀.ι₀₁.app m r) e

lemma onLast (h : Respects a R b g) {m} (x : K.obj m)
    (e : (b.app m x).1 = (SSet.const (X := K) (stdSimplex.const 2 2 _)).app m x)
    {p : T ⟶ Y} (hp : atEnd 1 T ≫ horn₂₀.ι₀₂ ▷ T ≫ a = p) :
    g.app m x = p.app m (b.app m x).2 := by
  rw [← hp]
  exact onWall h x (horn₂₀.ι₀₂.app m (stdSimplex.const 1 1 _)) e

abbrev e01 := horn.face.{u} 0 (2 : Fin 3) (by decide)
lemma corner (q : Δ[2] ⟶ T) (dup : ∃ x, q.app _ (firstEdge 1) = T.σ 0 x) :
    q.app _ e01.val = T.σ 0 (T.δ 1 (q.app _ e02.val)) := by
  obtain ⟨x,h⟩ := dup
  have k : T.δ 1 (q.app _ e02.val) = T.δ 1 (q.app _ (firstEdge 1)) := by
    rw [← δ_naturality_apply,← δ_naturality_apply]
    apply congrArg (q.app _)
    apply DFunLike.ext
    intro i; fin_cases i; rfl
  have f : e01.val = firstEdge.{u} 1 := by
    apply DFunLike.ext
    intro i
    fin_cases i <;> rfl
  rw [k,f,h,show T.δ 1 (T.σ 0 x) = x from δ_comp_σ_succ_apply 0 x]

end ApplyLocal


section LocalApplication
variable {T Y : SSet.{u}}

lemma small_of (a : (Λ[2,0] : SSet) ⊗ T ⟶ Y) (R : T _⦋1⦌ → Y _⦋1⦌ → Prop)
    (h : ∀ x : T _⦋1⦌, ∃ d : Y _⦋2⦌, Y.δ 2 d = a.app _ (e01,T.σ 0 (T.δ 1 x)) ∧
      Y.δ 1 d = a.app _ (e02,x) ∧ R x (Y.δ 0 d)) :
    SmallOuter a R := by
  intro q dup same
  obtain ⟨d,l,r,m⟩ := h (q.app _ e02.val)
  refine ⟨SSet.yonedaEquiv.symm d,?_,?_⟩
  · intro j hj
    fin_cases j
    · contradiction
    · exact r
    · change Y.δ 2 d = a.app _ (e01,q.app _ e01.val)
      rw [corner q dup,l]
  · rw [same]; exact m

variable {B F G : SM.{u}} {i : Vertex (strong B F)}
  {L : Vertex (strong F G) → Prop} {R : Marking.{u}}

abbrev mark (R : Marking.{u}) (P : SSet.{u+2}) (x : (J ⊗ P) _⦋1⦌) := R x.1

abbrev fixedI (i : Vertex (strong B F)) (P : SSet.{u+2}) :=
  spread (SSet.const (X := P) i.val.2)

lemma fixedEq (i : Vertex (strong B F)) (P : SSet.{u+2}) :
    fixedI i P = Δ[1] ◁ fst J P ≫ (β_ _ _).hom ≫ prism i := spread_const _

variable {n : ℕ} {a : (Λ[2,0] : SSet) ⊗ (J ⊗ Δ[n]) ⟶ D}
  (h : Local i G L R) (b : Δ[n] ⟶ strong B G)
  (l : horn₂₀.ι₀₁ ▷ _ ≫ a = fixedI i Δ[n])
  (r : horn₂₀.ι₀₂ ▷ _ ≫ a = spread (b ≫ forgetEndpoints _ _))

include h l r in
lemma localSmall : SmallOuter a (mark R Δ[n]) := by
  apply small_of
  intro x
  obtain ⟨d,hd,k,m⟩ := h.triangle n b x.1 x.2
  rw [fixedEq] at l
  have hl := ConcreteCategory.congr_hom (NatTrans.congr_app l (op ⦋1⦌))
    ((unitEdge,(J ⊗ Δ[n]).σ 0 ((J ⊗ Δ[n]).δ 1 x)) : (Δ[1] ⊗ (J ⊗ Δ[n])) _⦋1⦌)
  have hr := ConcreteCategory.congr_hom (NatTrans.congr_app r (op ⦋1⦌))
    ((unitEdge,x) : (Δ[1] ⊗ (J ⊗ Δ[n])) _⦋1⦌)
  exact ⟨d,hd.trans hl.symm,k.trans hr.symm,m⟩

include h l r in
lemma localLarge : LargeOuter a (mark R Δ[n]) := by
  intro d hd ρ q r₀ r₁ r₂ dup g hg
  obtain ⟨x,hx⟩ := dup
  refine h.outer (d+1) (by omega) (q ≫ fst _ _) (SSet.yonedaEquiv.symm ρ)
    (by rw [Equiv.apply_symm_apply]; exact r₀)
    (by rw [Equiv.apply_symm_apply]; exact r₁)
    (by rw [Equiv.apply_symm_apply]; exact r₂)
    ⟨x.1,congrArg Prod.fst hx⟩ g ⟨?_,?_,?_⟩
  · intro m z t e
    rw [fixedEq] at l
    exact onFirst hg z t e l
  · intro m z e
    have k := (sideEnd b).2
    rw [← r] at k
    exact onLast hg z e k
  · exact hg.2
end LocalApplication

section Parameters
variable {A Y P : SSet.{u}} (S : P.Subcomplex)

abbrev params (A : SSet.{u}) := (⊤ : A.Subcomplex).prod S

def extractParam (A : SSet.{u}) : (params S A : SSet) ⟶ A ⊗ (S : SSet) :=
  ((⊤ : A.Subcomplex).prodIso S).hom ≫ (Subcomplex.topIso A).hom ▷ _

def insertParam (A : SSet.{u}) : A ⊗ (S : SSet) ⟶ (params S A : SSet) :=
  (Subcomplex.topIso A).inv ▷ _ ≫ ((⊤ : A.Subcomplex).prodIso S).inv

lemma familyCanMark (g : Δ[2] ⊗ (A ⊗ (S : SSet)) ⟶ Y)
    (R : A _⦋1⦌ → Y _⦋1⦌ → Prop)
    (h : Δ[1] ⊗ (A ⊗ (S : SSet)) ⟶ Y)
    (hg : stdSimplex.δ 0 ▷ _ ≫ g = h)
    (ends : ∀ i, ∃ b : A ⟶ Y, atEnd i _ ≫ h = fst A (S : SSet) ≫ b)
    (hr : ∀ (α : A _⦋1⦌) (z : Vertex (S : SSet)),
      R α (h.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),α,(S : SSet).σ 0 z))) :
    CanMark (fun x : (A ⊗ P) _⦋1⦌ => R x.1) (params S A) (Δ[2] ◁ extractParam S A ≫ g) := by
  intro z
  let τ : (S : SSet) _⦋1⦌ := ⟨z.val.2,z.property.2⟩
  obtain ⟨d,k,v,m⟩ := slide h ends z.val.1 τ
  rw [← hg] at k v
  have eq : d ≫ evalAt Y 1 0 =
      (SSet.yonedaEquiv.symm (crossing,z) : Δ[1] ⟶ Δ[2] ⊗ (params S A : SSet)) ≫
        Δ[2] ◁ extractParam S A ≫ g := by
    rw [k,← Category.assoc,← Category.assoc]
    congr 1
  rw [← k,eq] at v
  exact ⟨d,eq,v,by rw [m]; exact hr _ _⟩

lemma parameterExtension [Quasicategory Y] (a : (Λ[2,0] : SSet) ⊗ (A ⊗ P) ⟶ Y)
    (R : A _⦋1⦌ → Y _⦋1⦌ → Prop)
    (hs : SmallOuter a (fun x => R x.1)) (ho : LargeOuter a (fun x => R x.1))
    (g : Δ[2] ⊗ (A ⊗ (S : SSet)) ⟶ Y)
    (l : leftWall _ ≫ g = (Λ[2,0] : SSet) ◁ (A ◁ S.ι) ≫ a)
    (h : Δ[1] ⊗ (A ⊗ (S : SSet)) ⟶ Y)
    (hg : stdSimplex.δ 0 ▷ _ ≫ g = h)
    (ends : ∀ i, ∃ b : A ⟶ Y, atEnd i _ ≫ h = fst A (S : SSet) ≫ b)
    (hr : ∀ (α : A _⦋1⦌) (z : Vertex (S : SSet)),
      R α (h.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),α,(S : SSet).σ 0 z))) :
    ∃ v : Δ[2] ⊗ (A ⊗ P) ⟶ Y, Δ[2] ◁ (A ◁ S.ι) ≫ v = g ∧ leftWall _ ≫ v = a ∧
      ∀ (α : A _⦋1⦌) (z : Vertex P), z ∉ S.obj _ →
        R α (v.app _ (crossing,α,P.σ 0 z)) := by
  have k := familyCanMark S g R h hg ends hr
  have e : leftWall _ ≫ Δ[2] ◁ extractParam S A ≫ g =
      (Λ[2,0] : SSet) ◁ (params S A).ι ≫ a := by
    have := congrArg ((Λ[2,0] : SSet) ◁ extractParam S A ≫ ·) l
    exact this
  obtain ⟨v,w,u,r⟩ := extendWall a _ _ hs ho _ e k
  refine ⟨v,?_,u,?_⟩
  · exact congrArg (Δ[2] ◁ insertParam S A ≫ ·) w
  · intro α z hz
    apply r (α,P.σ 0 z)
    intro m
    have j := S.map (SimplexCategory.δ (Fin.succ (0 : Fin 1))).op m.2
    change P.δ (Fin.succ 0) (P.σ 0 z) ∈ S.obj _ at j
    rw [δ_comp_σ_succ_apply] at j
    exact hz j
end Parameters

section Assembly
open MappingUniversal
variable {B F G : SM.{u}} {i : Vertex (strong B F)}
  {L : Vertex (strong F G) → Prop} {R : Marking.{u}}

lemma fixedFirst {P : SSet.{u+2}} (i : Vertex (strong B F)) :
    atEnd 0 _ ≫ fixedI i P = fst J P ≫ B.val := by
  have e := (sideEnd (B := B.val) (F := F.val) (SSet.const (X := P) i)).1
  rw [const_comp] at e
  exact e

lemma markedAt {P : SSet.{u+2}} (h : Local i G L R)
    (a : P ⟶ strong F G) (z : Vertex P) :
    L (a.app _ z) ↔ ∀ α : J _⦋1⦌, R α ((spread (a ≫ forgetEndpoints _ _)).app _
      (unitEdge,α,P.σ 0 z)) := by
  rw [h.detect]
  apply forall_congr'
  intro α
  rw [spread_vertex]
  rfl

lemma rawExtension [Quasicategory D.{u}] (h : Local i G L R)
    (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ strong F G) (ha : ∀ z, L (a.app _ z))
    (t : (∂Δ[n] : SSet) ⟶ Mapping Δ[2] H) (b : Δ[n] ⟶ strong B G)
    (l : t ≫ edgeRestriction H 2 = SSet.const i.val.2)
    (m : t ≫ edgeRestriction H 0 = a ≫ forgetEndpoints _ _)
    (r : t ≫ edgeRestriction H 1 = ∂Δ[n].ι ≫ b ≫ forgetEndpoints _ _) :
    ∃ w : Δ[n] ⟶ Mapping Δ[2] H, ∂Δ[n].ι ≫ w = t ∧
      w ≫ edgeRestriction H 2 = SSet.const i.val.2 ∧
      w ≫ edgeRestriction H 1 = b ≫ forgetEndpoints _ _ ∧
      ∀ (α : J _⦋1⦌) (z : Vertex Δ[n]), z ∉ ∂Δ[n].obj _ →
        R α ((spread (w ≫ edgeRestriction H 0)).app _ (unitEdge,α,Δ[n].σ 0 z)) := by
  obtain ⟨c,k,u⟩ := makeWall (fixedI i Δ[n]) (spread (b ≫ forgetEndpoints _ _))
    ((fixedFirst i).trans (sideEnd b).1.symm)
  have wall : leftWall _ ≫ spread t = (Λ[2,0] : SSet) ◁ (J ◁ ∂Δ[n].ι) ≫ c := by
    apply wallEq
    · rw [k,← spread_face,l,fixedI,← spread_pre,comp_const]
    · rw [u,← spread_face,r,spread_pre]
  have mid : stdSimplex.δ 0 ▷ _ ≫ spread t = spread (a ≫ forgetEndpoints _ _) := by
    rw [← spread_face,m]
  obtain ⟨v,hv,hc,hr⟩ := parameterExtension ∂Δ[n] c R (localSmall h b k u)
    (localLarge h b k u) (spread t) wall _ mid (by
      intro j
      fin_cases j
      · exact ⟨F.val,(sideEnd a).1⟩
      · exact ⟨G.val,(sideEnd a).2⟩)
    (fun α z => (markedAt h a z).mp (ha z) α)
  obtain ⟨w,rfl⟩ := spread_surj v
  obtain ⟨s₂,s₁⟩ := fromWall _ _ hc
  refine ⟨w,spread_inj ?_,spread_inj ?_,spread_inj ?_,?_⟩
  · rw [spread_pre,hv]
  · rw [spread_face,s₂,k]
  · rw [spread_face,s₁,u]
  · rw [spread_face]
    exact hr

lemma outputEdge {P : SSet.{u+2}} (i : Vertex (strong B F)) (b : P ⟶ strong B G)
    (w : P ⟶ Mapping Δ[2] H)
    (l : w ≫ edgeRestriction H 2 = SSet.const i.val.2)
    (r : w ≫ edgeRestriction H 1 = b ≫ forgetEndpoints _ _) :
    ∃ d : P ⟶ strong F G, w ≫ edgeRestriction H 0 = d ≫ forgetEndpoints _ _ := by
  have s : (w ≫ edgeRestriction H 0) ≫ src H = SSet.const (Named F.val) := by
    rw [← (faceEnds w).2.2,l]
    have e := (MappingUniversal.mem (SSet.const (X := P) i)).2
    rw [const_comp] at e
    exact e
  have t : (w ≫ edgeRestriction H 0) ≫ tgt H = SSet.const (Named G.val) := by
    rw [← (faceEnds w).2.1,r]
    exact (MappingUniversal.mem b).2
  exact ⟨restrictTo _ s t,rfl⟩

/-- Local outer horns suffice for extension with the entire parameter boundary fixed. -/
theorem extension (hD : Quasicategory D.{u}) {B F G : SM.{u}}
    (i : Vertex (strong B F)) (L : Vertex (strong F G) → Prop) (R : Marking.{u})
    (h : Local i G L R) : BoundaryTriangles i G L := by
  let X := fullPart (strong F G) L
  intro n a t b l m r
  have ha (z : Vertex (∂Δ[n] : SSet)) : L ((a ≫ X.ι).app _ z) := onPart (a.app _ z)
  obtain ⟨w,wt,w₂,w₁,hr⟩ := rawExtension h n (a ≫ X.ι) ha t b l
    (by rw [Category.assoc]; exact m) r
  obtain ⟨d,wd⟩ := outputEdge i b w w₂ w₁
  have hd : ∂Δ[n].ι ≫ d = a ≫ X.ι := by
    apply MappingUniversal.mapExt
    rw [Category.assoc,← wd,← Category.assoc,wt,m,Category.assoc]
  have good (z : Vertex Δ[n]) : L (d.app _ z) := by
    by_cases hz : z ∈ ∂Δ[n].obj _
    · let y : Vertex (∂Δ[n] : SSet) := ⟨z,hz⟩
      change L ((∂Δ[n].ι ≫ d).app _ y)
      rw [hd]
      exact ha y
    · apply (markedAt h d z).mpr
      rw [← wd]
      exact fun α => hr α z hz
  refine ⟨intoPart d good,w,?_,wt,w₂,wd,w₁⟩
  apply (cancel_mono X.ι).mp
  exact hd

end Assembly
end GeoVolumeTwo.Mot.DiagramHorns
