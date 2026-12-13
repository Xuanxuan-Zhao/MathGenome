import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelationsRank
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotFiltered
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelationsRankSimplices
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelationsRankModel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelationsRankUnion
import Batteries.Tactic.OpenPrivate

/-!
Raising the compactness rank uses the original presentations twice.
The presentations of the endpoints bound the new rank. The presentations
of arbitrary objects supply the diagrams of subcomplexes at that rank.

We also prove local smallness from the original generators, keeping the
universe of the indexing sets independent of that of the category.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u v

namespace GeoVolumeTwo.MotRelationsRank
open Mot Mot.MappingCore MotMappingCore
variable {C : SSet.{u}}
lemma compact_mono {κ μ : Cardinal.{v}} (h : κ ≤ μ) {x : Vertex C}
    (hx : CompactAt κ x) : CompactAt μ x := by
  intro J s j f c hc
  exact hx J s ⟨j.1, fun K l => j.2 K (l.trans_le (Cardinal.lift_le.mpr h))⟩ f c hc

/-- Bound all the chosen presentations simultaneously, including the empty family. -/
lemma bound_presentations {I : Type u} [Small.{v} I] (J : I → SSet.{u})
    (hJ : ∀ i, Small.{v} (J i).N) (μ : Cardinal.{v}) (hμ : μ.IsRegular) :
    ∃ κ : Cardinal.{v}, κ.IsRegular ∧ μ < κ ∧ ∀ i, Filtered.Below κ (J i) := by
  let T := Σ i, (J i).N
  let : ∀ i, Small.{v} (J i).N := hJ
  let : Small.{v} T := by unfold T; infer_instance
  let b := Cardinal.mk (Shrink.{v} T)
  refine ⟨Order.succ (max μ b), Cardinal.isRegular_succ
    (hμ.aleph0_le.trans (le_max_left _ _)),
    (le_max_left _ _).trans_lt (Order.lt_succ _), fun i => ?_⟩
  unfold Filtered.Below
  have lt : b < Order.succ (max μ b) :=
    (le_max_right _ _).trans_lt (Order.lt_succ _)
  apply lt_of_le_of_lt _ (Cardinal.lift_lt.mpr lt)
  exact Cardinal.lift_mk_le'.mpr ⟨(Function.Embedding.sigmaMk i).trans
    (equivShrink.{v} T).toEmbedding⟩

variable {κ : Cardinal.{v}} {X : SSet.{u}}

lemma stage_below (hκ : κ.IsRegular) (s : Parts κ X) :
    Filtered.Below κ (stage s).toSSet :=
  MotFilteredCompactClosure.Localization.sumSmall hκ s.property
    (fun i => i.val.subcomplex) (fun i => by infer_instance)

open private nerveSize from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelationsRankUnion

lemma small_nerve (sX : Small.{v} X.N) :
    Small.{v} (nerve (Parts κ X)).N := by
  let := sX
  let : Small.{v} (Parts κ X) := by unfold Parts; infer_instance
  exact nerveSize (Parts κ X)

section Poset
variable {P : Type u} [PartialOrder P] {K : SSet.{u}}
    (f : K ⟶ nerve P) (p : P)
    (hp : ∀ x : Vertex K, (f.app _ x).obj 0 ≤ p)

include hp in
lemma bound_simplex {n : SimplexCategoryᵒᵖ} (x : K.obj n) (i : Fin (n.unop.len+1)) :
    (f.app n x).obj i ≤ p := by
  let a := (SimplexCategory.const ⦋0⦌ n.unop i).op
  have h := hp (K.map a x)
  rw [NatTrans.naturality_apply] at h
  exact h

def contractChain {n : SimplexCategoryᵒᵖ} (x : K.obj n) (t : Δ[1].obj n)
    (b : ∀ i, (f.app n x).obj i ≤ p) : (nerve P).obj n where
  obj i := if SSet.stdSimplex.asOrderHom t i = 0 then (f.app n x).obj i else p
  map {i j} a := homOfLE (by
    have hij := (SSet.stdSimplex.asOrderHom t).monotone (leOfHom a)
    split_ifs with h k k
    · exact leOfHom ((f.app n x).map a)
    · exact b _
    · exact False.elim (h (le_antisymm (hij.trans_eq k) (Fin.zero_le _)))
    · exact le_rfl)

include hp in
lemma poset_cocone : Nonempty (Vertex (cocones f)) := by
  let y : Vertex (nerve P) := ComposableArrows.mk₀ p
  let H : K ⊗ (Δ[1] ⊗ 𝟙_ SSet) ⟶ nerve P :=
    { app := fun _ => ↾fun x => contractChain f p x.1 x.2.1 (bound_simplex f p hp x.1)
      naturality := by
        intro n m a
        ext x i
        change (if SSet.stdSimplex.asOrderHom (Δ[1].map a x.2.1) i = 0 then
          (f.app m (K.map a x.1)).obj i else p) = _
        rw [NatTrans.naturality_apply]
        rfl }
  let h : Prism (𝟙_ SSet) f (SSet.const y) := by
    refine ⟨H, ?_, ?_⟩
    · ext n x i
      rfl
    · ext n x i
      rfl
  let e := ((prismEquiv _ _ _).symm h).app (Opposite.op ⦋0⦌) PUnit.unit
  refine ⟨⟨(y, e.val.2), ?_⟩⟩
  change (Named f, (diagonal K _).app _ y) = _
  rw [diagonalNamed]
  exact e.property

end Poset

lemma parts_filtered (hκ : κ.IsRegular) : FilteredAt κ (nerve (Parts κ X)) := by
  refine ⟨inferInstance, fun K hK f => ?_⟩
  let : Fact κ.IsRegular := ⟨hκ⟩
  have hv : HasCardinalLT (Vertex K) κ := by
    change HasCardinalLT K.N κ at hK
    apply hK.of_injective (fun x => SSet.N.mk x (by simp))
    intro x y e
    rw [SSet.N.ext_iff, SSet.S.ext_iff'] at e
    exact e.choose_spec
  let A := fun x : Vertex K => ((f.app _ x).obj 0).val
  let p : Parts κ X := ⟨⋃ x, A x, hasCardinalLT_iUnion A hv
    (fun x => ((f.app _ x).obj 0).property)⟩
  exact poset_cocone f p (fun x => Set.subset_iUnion A x)

/-- The original generator family together with the rank needed for the relations. -/
theorem chooseRank
    (h : Presentable.{u,v} C) (S : Set (C _⦋1⦌)) (sS : Small.{v} S) :
    ∃ μ κ : Cardinal.{v}, μ < κ ∧ κ.IsRegular ∧ Cardinal.aleph0 < κ ∧
      (∀ a ∈ S, CompactAt κ (C.δ 1 a) ∧ CompactAt κ (C.δ 0 a)) ∧
      ∃ G : Set (Vertex C), Small.{v} G ∧
        (∀ x ∈ G, ∀ y ∈ G, SmallMapping.{u,v} x y) ∧
        (∀ x ∈ G, CompactAt μ x) ∧
        ∀ y : Vertex C, ∃ J : SSet.{u}, Small.{v} J.N ∧ FilteredAt μ J ∧
          ∃ f : J ⟶ C, (∀ j : Vertex J, f.app _ j ∈ G) ∧
            ∃ c, IsColimit f c ∧ apex f c = y := by
  obtain ⟨⟨μ, hC, hμ, _, G, sG, loc, hG, gen⟩, col⟩ := h
  let := hC
  let := sS
  let X : S × Fin 2 → Vertex C := fun t => C.δ t.2 t.1.val
  choose J sJ _ f hf c hc eq using fun t => gen (X t)
  obtain ⟨κ, reg, lt, bound⟩ := bound_presentations J sJ μ hμ
  have endpoints (t) : CompactAt κ (X t) := by
    rw [← eq t]
    exact MotFiltered.compactClosure κ reg C col (J t) (bound t) (f t)
      (fun j => compact_mono lt.le (hG _ (hf t j))) (c t) (hc t)
  exact ⟨μ, κ, lt, reg, hμ.aleph0_le.trans_lt lt,
    fun a ha => ⟨endpoints (⟨a, ha⟩, 1), endpoints (⟨a, ha⟩, 0)⟩,
    G, sG, loc, hG, gen⟩

/-- Even before choosing global representatives, each individual restriction
has a compact colimit and the family of choices for a fixed diagram is small. -/
theorem stage_colimits
    [C.Quasicategory] (col : HasSmallColimits.{u,v} C)
    (reg : κ.IsRegular) (sX : Small.{v} X.N)
    (f : X ⟶ C) (hf : ∀ j : Vertex X, CompactAt κ (f.app _ j)) :
    ∃ B : Set (Vertex C), Small.{v} B ∧ (∀ x ∈ B, CompactAt κ x) ∧
      ∀ s : Parts κ X, ∃ d, IsColimit ((stage s).ι ≫ f) d ∧ apex _ d ∈ B := by
  let := sX
  let : Small.{v} (Parts κ X) := by unfold Parts; infer_instance
  choose d hd using fun s : Parts κ X =>
    col (stage s).toSSet
      (HasCardinalLT.small (X := (stage s).toSSet.N) (κ := κ) (stage_below reg s)) ((stage s).ι ≫ f)
  refine ⟨Set.range (fun s => apex _ (d s)), inferInstance, ?_,
    fun s => ⟨d s, hd s, s, rfl⟩⟩
  rintro _ ⟨s, rfl⟩
  exact MotFiltered.compactClosure κ reg C col (stage s).toSSet (stage_below reg s) ((stage s).ι ≫ f)
    (fun j => hf ((stage s).ι.app _ j)) (d s) (hd s)

/-- A single small collection of representatives must work across *all*
diagrams of the given size with values in the initial generators. -/
def Representatives (C : SSet.{u}) (κ : Cardinal.{v}) (G : Set (Vertex C)) : Prop :=
  ∃ B : Set (Vertex C), Small.{v} B ∧
    (∀ x ∈ B, ∀ y : Vertex C, SmallMapping.{u,v} x y) ∧
    ∀ (K : SSet.{u}), Filtered.Below κ K → ∀ (f : K ⟶ C),
      (∀ j : Vertex K, f.app _ j ∈ G) → ∃ d, IsColimit f d ∧ apex f d ∈ B

namespace Coding

open Opposite

lemma obj_bound (reg : κ.IsRegular) (h : Filtered.Below κ X) (m : SimplexCategoryᵒᵖ) :
    HasCardinalLT (X.obj m) κ := by
  obtain ⟨m⟩ := m
  induction m using SimplexCategory.rec with | _ n
  let : Fact κ.IsRegular := ⟨reg⟩
  have b := hasCardinalLT_sigma (fun s : X.N => (⦋n⦌ ⟶ ⦋s.dim⦌)) κ h
    (fun s => hasCardinalLT_of_finite _ _ reg.aleph0_le)
  apply b.of_surjective (fun a => X.map a.2.op a.1.simplex)
  intro x
  obtain ⟨m, f, _, y, rfl⟩ := X.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.val y.property, f⟩, rfl⟩

def numbering (reg : κ.IsRegular) (h : Filtered.Below κ X) (m : SimplexCategoryᵒᵖ) :
    X.obj m ↪ κ.out := by
  apply Classical.choice
  apply Cardinal.lift_mk_le'.mp
  rw [Cardinal.mk_out]
  exact (obj_bound reg h m).le

variable {D Y : SSet.{u}}

/-- Record every restriction together with the label of its source simplex. -/
abbrev Code (κ : Cardinal.{v}) (D : SSet.{u}) :=
  ∀ m n : SimplexCategoryᵒᵖ, (m ⟶ n) → Set (κ.out × κ.out × D.obj m)

def code (e : ∀ m, X.obj m ↪ κ.out) (f : X ⟶ D) : Code κ D :=
  fun m n a => Set.range (fun x => (e m x, e n (X.map a x), f.app m x))

variable {e : ∀ m, X.obj m ↪ κ.out} {d : ∀ m, Y.obj m ↪ κ.out}
    {f : X ⟶ D} {g : Y ⟶ D}

lemma match_simplex (h : code e f = code d g) (m n : SimplexCategoryᵒᵖ)
    (a : m ⟶ n) (x : X.obj m) :
    ∃ y : Y.obj m, d m y = e m x ∧ d n (Y.map a y) = e n (X.map a x) ∧
      g.app m y = f.app m x := by
  have hx : (e m x, e n (X.map a x), f.app m x) ∈ code e f m n a := ⟨x, rfl⟩
  rw [h] at hx
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, (Prod.mk.inj hy).1, Prod.mk.inj (Prod.mk.inj hy).2⟩

lemma comparison (h : code e f = code d g) :
    ∃ p : X ⟶ Y, p ≫ g = f ∧ ∀ m x, d m (p.app m x) = e m x := by
  choose p hp _ lab using fun m x => match_simplex h m m (𝟙 m) x
  refine ⟨{ app := fun m => ↾(p m)
            naturality := ?_ }, ?_, hp⟩
  · intro m n a
    ext x
    obtain ⟨y, hy, l, _⟩ := match_simplex h m n a x
    have eq := (d m).injective (hy.trans (hp m x).symm)
    subst y
    exact (d n).injective ((hp n _).trans l.symm)
  · ext m x
    exact lab m x

lemma iso_of_code (h : code e f = code d g) : ∃ i : X ≅ Y, i.hom ≫ g = f := by
  obtain ⟨p, hp, a⟩ := comparison h
  obtain ⟨q, _, b⟩ := comparison h.symm
  refine ⟨⟨p, q, ?_, ?_⟩, hp⟩
  · ext m x
    exact (e m).injective ((b m _).trans (a m x))
  · ext m x
    exact (d m).injective ((a m _).trans (b m x))

lemma code_small (κ : Cardinal.{v}) (sD : ∀ m, Small.{v} (D.obj m)) :
    Small.{v} (Code κ D) := by
  let := sD
  unfold Code
  infer_instance

end Coding

namespace Reindex
open MonoidalClosed
variable {A B D Y : SSet.{u}} {f g : A ⟶ C} {h k : A ⟶ D}

def push (r : C ⟶ D) (a : f ≫ r = h) (b : g ≫ r = k) :
    paths f g ⟶ paths h k :=
  MotMappingPointwise.mapPaths (𝟙 A) r ((Category.id_comp h).trans a.symm)
    ((Category.id_comp k).trans b.symm)

lemma cancel_push (r : C ⟶ D) (s : D ⟶ C) (rs : r ≫ s = 𝟙 _)
    (a : f ≫ r = h) (b : g ≫ r = k) (c : h ≫ s = f) (d : k ≫ s = g) :
    push r a b ≫ push s c d = 𝟙 _ := by
  apply over_ext
  · rfl
  · change (second (ends f g) (ends (evalAt C 1 0) (evalAt C 1 1)) ≫ (ihom Δ[1]).map r) ≫ (ihom Δ[1]).map s = second _ _
    rw [Category.assoc, ← Functor.map_comp, rs, (ihom Δ[1]).map_id, Category.comp_id]

def pathsIso (r : C ≅ D) (a : f ≫ r.hom = h) (b : g ≫ r.hom = k) :
    paths f g ≅ paths h k :=
  let c : h ≫ r.inv = f := by rw [← a, Category.assoc, r.hom_inv_id, Category.comp_id]
  let d : k ≫ r.inv = g := by rw [← b, Category.assoc, r.hom_inv_id, Category.comp_id]
  ⟨push _ a b, push _ c d, cancel_push _ _ r.hom_inv_id a b c d,
    cancel_push _ _ r.inv_hom_id c d a b⟩

lemma initial (i : C ≅ D) (x : Vertex C) (hx : ∀ y, Contractible (mappingSpace x y)) :
    ∀ y, Contractible (mappingSpace (i.hom.app _ x) y) := by
  intro y
  obtain ⟨z, rfl⟩ : ∃ z : Vertex C, i.hom.app _ z = y :=
    ⟨i.inv.app _ y, ConcreteCategory.congr_hom (NatTrans.congr_app i.inv_hom_id _) y⟩
  let e : mappingSpace x z ≅ mappingSpace (i.hom.app _ x) (i.hom.app _ z) :=
    pathsIso i (SSet.const_comp _ _) (SSet.const_comp _ _)
  intro n a
  obtain ⟨b, hb⟩ := hx z n (a ≫ e.inv)
  exact ⟨b ≫ e.hom, by rw [← Category.assoc, hb, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

def preIso (i : X ≅ Y) (C : SSet.{u}) : Mapping Y C ≅ Mapping X C where
  hom := (pre i.hom).app C
  inv := (pre i.inv).app C
  hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, i.inv_hom_id, pre_id]; rfl
  inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, i.hom_inv_id, pre_id]; rfl

lemma colimit (i : X ≅ Y) (f : X ⟶ C) (g : Y ⟶ C) (w : i.hom ≫ g = f)
    (c : Vertex (cocones g)) (hc : IsColimit g c) :
    ∃ b, IsColimit f b ∧ apex f b = apex g c := by
  have a : fixedDiagram g ≫ (preIso i C).hom = fixedDiagram f := by
    subst f
    unfold fixedDiagram name preIso
    dsimp only
    rw [Category.assoc]
    congr 1
  have b : diagonal Y C ≫ (preIso i C).hom = diagonal X C := by
    apply uncurry_injective
    change uncurry (diagonal Y C ≫ (pre i.hom).app C) = _
    rw [uncurry_pre_app, diagonal, diagonal, uncurry_curry, uncurry_curry]
    rfl
  exact ⟨_, initial (pathsIso _ a b) c hc, rfl⟩

end Reindex

namespace Coding

variable {D : SSet.{u}}

/-- A small model suffices to bound the collection of chosen colimits.
No cardinality hypothesis on the raw simplices of C is used. -/
theorem small_family (reg : κ.IsRegular) (sD : ∀ m, Small.{v} (D.obj m))
    (i : D ⟶ C) (col : HasSmallColimits.{u,v} C) :
    ∃ B : Set (Vertex C), Small.{v} B ∧
      ∀ K : SSet.{u}, Filtered.Below κ K → ∀ f : K ⟶ D,
        ∃ c, IsColimit (f ≫ i) c ∧ apex _ c ∈ B := by
  let T := {a : Code κ D // ∃ (K : SSet.{u}) (h : Filtered.Below κ K) (f : K ⟶ D),
    code (numbering reg h) f = a}
  let := code_small κ sD
  let : Small.{v} T := by unfold T; infer_instance
  choose J hJ g hg using fun t : T => t.property
  choose c hc using fun t : T =>
    col (J t) (HasCardinalLT.small (X := (J t).N) (κ := κ) (hJ t)) (g t ≫ i)
  refine ⟨Set.range (fun t => apex _ (c t)), inferInstance, ?_⟩
  intro K h f
  let t : T := ⟨code (numbering reg h) f, K, h, f, rfl⟩
  obtain ⟨j, hj⟩ := iso_of_code (f := f) (e := numbering reg h) (hg t).symm
  obtain ⟨d, hd, e⟩ := Reindex.colimit j (f ≫ i) (g t ≫ i)
    (by rw [← Category.assoc, hj]) (c t) (hc t)
  exact ⟨d, hd, t, e.symm⟩

end Coding

lemma representatives_of_model (reg : κ.IsRegular) (col : HasSmallColimits.{u,v} C)
    (loc : ∀ x y : Vertex C, SmallMapping.{u,v} x y)
    {G : Set (Vertex C)} (model : ModelFor.{u,v} C G) : Representatives C κ G := by
  obtain ⟨D, i, sD, lift⟩ := model
  obtain ⟨B, sB, family⟩ := Coding.small_family reg sD i col
  refine ⟨B, sB, fun x _ => loc x, ?_⟩
  intro K h f hf
  obtain ⟨g, hg⟩ := lift K f hf
  obtain ⟨c, hc, mem⟩ := family K h g
  obtain ⟨b, hb, eq⟩ := hg c hc
  exact ⟨b, hb, eq.symm ▸ mem⟩

end GeoVolumeTwo.MotRelationsRank

namespace GeoVolumeTwo.MotRelationsRank.Components
open Mot MotKan SSet
variable {A B : SSet.{u}}

lemma weak_surjective [B.KanComplex] (f : A ⟶ B) (hf : Mot.WeakEquivalence f) :
    Function.Surjective (mapπ₀ f) := by
  obtain ⟨X,Y,i,j,g,hi,hj,e,hg,_⟩ := hf
  have := Y.property
  have s := hg.2.comp (MotFiltered.Pieces.ontoComponents i hi)
  rw [← compZero,e,compZero] at s
  exact Function.Surjective.of_comp_left s (anodyneIso j hj).1.1

lemma group_small_iff {a : Vertex A} (p : A ⟶ B) (h : SphereIso p) (n : ℕ) :
    Small.{v} (homotopyGroup (n+1) a) ↔ Small.{v} (homotopyGroup (n+1) (p.app _ a)) :=
  ⟨fun _ => small_of_surjective (h.2 n a).2, fun _ => small_of_injective (h.2 n a).1⟩

end GeoVolumeTwo.MotRelationsRank.Components

namespace GeoVolumeTwo.MotRelationsRank.Regions
open Mot MotMappingCore MotKan SSet MonoidalClosed Tracks Fillers
open MotFilteredCompactClosure.Localization
open scoped SSet.modelCategoryQuillen
variable {A B X Y : SSet.{u}}

/-- A common homotopy on the boundary transports relative classes injectively. -/
lemma cancel [Y.KanComplex] (m : A ⟶ B) [Mono m] {a b : A ⟶ Y}
    (f g : Ext m a) (s t : Ext m b) (H : A ⊗ Δ[1] ⟶ Y)
    (K L : B ⊗ Δ[1] ⟶ Y) (f₀ : ι₀ ≫ K = f.val) (g₀ : ι₀ ≫ L = g.val)
    (s₁ : ι₁ ≫ K = s.val) (t₁ : ι₁ ≫ L = t.val)
    (k : (m ▷ _) ≫ K = H) (l : (m ▷ _) ≫ L = H)
    (eq : Quot.mk Rel s = Quot.mk Rel t) : Quot.mk Rel f = Quot.mk Rel g := by
  let h := curry ((β_ _ _).hom ≫ H)
  have lift (R : B ⊗ Δ[1] ⟶ Y) (r : (m ▷ _) ≫ R = H) :
      ∃ z : Ext m h, z.val ≫ evalAt Y 1 0 = ι₀ ≫ R ∧ z.val ≫ evalAt Y 1 1 = ι₁ ≫ R := by
    refine ⟨⟨curry ((β_ _ _).hom ≫ R), ?_⟩,?_,?_⟩
    · apply uncurry_injective
      unfold h
      rw [uncurry_natural_left,uncurry_curry,uncurry_curry]
      exact congrArg ((β_ _ _).hom ≫ ·) r
    · dsimp only
      rw [← end_uncurry,uncurry_curry]
      rfl
    · dsimp only
      rw [← end_uncurry,uncurry_curry]
      rfl
  obtain ⟨u,uf,us⟩ := lift K k
  obtain ⟨v,vg,vt⟩ := lift L l
  have e₀ : h ≫ evalAt Y 1 0 = a := by
    rw [← u.property,Category.assoc,uf,f₀,f.property]
  have e₁ : h ≫ evalAt Y 1 1 = b := by
    rw [← u.property,Category.assoc,us,s₁,s.property]
  subst a b
  have q : Quot.mk Rel u = Quot.mk Rel v := by
    apply (trivial_classes (i := m) (a := h) _ (endTrivial Y 1)).1
    change Quot.mk Rel (post _ u) = Quot.mk Rel (post _ v)
    rwa [show post (evalAt Y 1 1) u = s from Subtype.ext (us.trans s₁),
      show post (evalAt Y 1 1) v = t from Subtype.ext (vt.trans t₁)]
  rw [← show post (evalAt Y 1 0) u = f from Subtype.ext (uf.trans f₀),
      ← show post (evalAt Y 1 0) v = g from Subtype.ext (vg.trans g₀)]
  exact congrArg (induced (evalAt Y 1 0)) q

/-- The class of a filler can be recorded by a small label and a relative
class in the Kan space assigned to that label. -/
lemma byLabels [Y.KanComplex] {I : Type u} [Small.{v} I] (V : I → Space.{u})
    (bd : ∀ i, Bounded.{u,v} (V i).val) (e : ∀ i, (V i).val ⟶ Y)
    (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ Y) (b : ∀ i, (∂Δ[n] : SSet) ⟶ (V i).val)
    (H : I → ((∂Δ[n] : SSet) ⊗ Δ[1] ⟶ Y))
    (rep : ∀ f : Ext ∂Δ[n].ι a, ∃ (i : I) (s : Ext ∂Δ[n].ι (b i))
      (K : Δ[n] ⊗ Δ[1] ⟶ Y), ι₀ ≫ K = f.val ∧ ι₁ ≫ K = s.val ≫ e i ∧
      (∂Δ[n].ι ▷ _) ≫ K = H i) : Small.{v} (Classes ∂Δ[n].ι a) := by
  have : ∀ i, Small.{v} (Classes ∂Δ[n].ι (b i)) := by
    intro i
    have := (V i).property
    exact small_boundary (bd i) _
  choose f hf using fun z : Classes ∂Δ[n].ι a => Quot.mk_surjective z
  choose i s K h using fun z => rep (f z)
  let label := Σ i, Classes ∂Δ[n].ι (b i)
  apply small_of_injective (f := fun z => (⟨i z,Quot.mk _ (s z)⟩ : label))
  intro z w eq
  have aux (i j : I) (s : Ext ∂Δ[n].ι (b i)) (t : Ext ∂Δ[n].ι (b j))
      (l : ι₀ ≫ K z = (f z).val ∧ ι₁ ≫ K z = s.val ≫ e i ∧ (∂Δ[n].ι ▷ _) ≫ K z = H i)
      (r : ι₀ ≫ K w = (f w).val ∧ ι₁ ≫ K w = t.val ≫ e j ∧ (∂Δ[n].ι ▷ _) ≫ K w = H j)
      (same : (⟨i,Quot.mk Rel s⟩ : label) = ⟨j,Quot.mk Rel t⟩) :
      Quot.mk Rel (f z) = Quot.mk Rel (f w) := by
    obtain ⟨rfl,q⟩ := Sigma.mk.inj same
    exact cancel _ _ _ (post (e i) s) (post (e i) t) _ _ _ l.1 r.1 l.2.1 r.2.1
      l.2.2 r.2.2 (congrArg (induced (e i)) (eq_of_heq q))
  exact (hf z).symm.trans ((aux _ _ _ _ (h z) (h w) eq).trans (hf w))

/-- Count classes with a fixed boundary in the source of a weak equivalence.
Only a finite part of the index diagram is needed for each representative.
A monomorphism condition ensures the lift of the boundary to that part is unique. -/
lemma byPieces [Y.KanComplex]
    {I : Type u} [SmallCategory I] [IsFiltered I] [Small.{v} I]
    {D : I ⥤ SSet.{u}} {s : Limits.Cocone D} (hs : Limits.IsColimit s)
    (mon : ∀ i, Mono (s.ι.app i)) (p : s.pt ⟶ Y) (hp : Mot.WeakEquivalence p)
    (parts : ∀ i, ∃ (V : Space.{u}) (d : D.obj i ⟶ V.val) (e : V.val ⟶ Y)
      (H : D.obj i ⊗ Δ[1] ⟶ Y),
      ι₀ ≫ H = s.ι.app i ≫ p ∧ ι₁ ≫ H = d ≫ e ∧ Bounded.{u,v} V.val)
    (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ s.pt) : Small.{v} (Classes ∂Δ[n].ι (a ≫ p)) := by
  choose V d e H h using parts
  let Lift (i : I) := {u : (∂Δ[n] : SSet) ⟶ D.obj i // u ≫ s.ι.app i = a}
  have : ∀ i, Subsingleton (Lift i) := by
    intro i
    exact ⟨fun x y => Subtype.ext ((cancel_mono (s.ι.app i)).mp (x.property.trans y.property.symm))⟩
  let L := Σ i, Lift i
  have : Small.{v} L := by unfold L; infer_instance
  refine byLabels (fun l : L => V l.1) (fun l => (h l.1).2.2) (fun l => e l.1)
    n (a ≫ p) (fun l => l.2.val ≫ d l.1) (fun l => (l.2.val ▷ _) ≫ H l.1) ?_
  intro f
  obtain ⟨i,u,hu,m⟩ := support hs p hp n a f.val f.property.symm
  obtain ⟨t,K,ht,k₀,k₁,k⟩ := m (V i) (d i) (e i) (H i) (h i).1 (h i).2.1
  exact ⟨⟨i,u,hu⟩,⟨t,ht⟩,K,k₀,k₁,k⟩

/-- In a Kan complex, use the relative extension classes for the empty
boundary to realize equality of components by a single path. -/
lemma component_path [Y.KanComplex] {x y : Vertex Y} (h : π₀.mk x = π₀.mk y) :
    ∃ H : Δ[0] ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = SSet.const x ∧ ι₁ ≫ H = SSet.const y := by
  let f (z : Vertex Y) : Ext ∂Δ[0].ι (SSet.const x) :=
    ⟨SSet.const z,emptyBoundary _ _⟩
  let c (z : Vertex Y) := Quot.mk Rel (f z)
  have compat {u v : Vertex Y} (e : Edge u v) : c u = c v := by
    obtain ⟨H,l,r⟩ := edgePath e
    exact Quot.sound (show Rel (f u) (f v) from ⟨H,l,r,by
      ext m z
      exact False.elim (z.1.property (fun j => ⟨0, Fin.ext (by omega)⟩))⟩)
  have e : c x = c y := congrArg (π₀.lift c (fun _ _ => compat)) h
  obtain ⟨H,l,r,_⟩ := rel_of_eq (f := f x) (g := f y) e
  exact ⟨H,l,r⟩

/-- A fillable boundary contracts to its first vertex, and that vertex
is connected to the image of a vertex of the source. Transport twice. -/
lemma bounded [Y.KanComplex] (p : X ⟶ Y) (hp : Mot.WeakEquivalence p)
    (h : ∀ n (a : (∂Δ[n] : SSet) ⟶ X), Small.{v} (Classes ∂Δ[n].ι (a ≫ p))) :
    Bounded.{u,v} Y := by
  apply bounded_of_classes
  intro n a
  cases isEmpty_or_nonempty (Ext ∂Δ[n].ι a) with
  | inl e => exact small_of_surjective (Quot.mk_surjective (r := @Rel _ _ _ ∂Δ[n].ι a))
  | inr ex =>
    obtain ⟨f⟩ := ex
    let y := f.val.app _ (stdSimplex.obj₀Equiv.symm 0)
    obtain ⟨z,hz⟩ := Components.weak_surjective p hp (π₀.mk y)
    obtain ⟨x,rfl⟩ := π₀.mk_surjective z
    obtain ⟨H,l,r⟩ := component_path (x := p.app _ x) hz
    let b : (∂Δ[n] : SSet) ⟶ Δ[0] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
    have sy : Small.{v} (Classes ∂Δ[n].ι (SSet.const y)) := by
      apply small_transport ((b ▷ _) ≫ H) _ _ (h n (SSet.const x))
      · rw [ι₀_comp_assoc,l,comp_const,const_comp]
      · rw [ι₁_comp_assoc,r,comp_const]
    apply small_transport ((∂Δ[n].ι ▷ _) ≫ shrink n ≫ f.val) _ _ sy
    · rw [ι₀_comp_assoc,← Category.assoc ι₀,shrink_zero,const_comp,comp_const]
    · rw [ι₁_comp_assoc,← Category.assoc ι₁,shrink_one,Category.id_comp,f.property]

end GeoVolumeTwo.MotRelationsRank.Regions

namespace GeoVolumeTwo.MotRelationsRank
open Mot MotMappingCore MotMappingCore.Pointwise SSet MotFilteredCompactClosure
open MotFilteredCompactClosure.Localization Mot.MappingUniversal
variable {C J : SSet.{u}}

/-- For a compact source, the colimit of a filtered diagram with small
mapping spaces again has a small mapping space from this source. -/
lemma small_compact_target [C.Quasicategory] {μ : Cardinal.{v}} (reg : μ.IsRegular)
    (s : Small.{v} J.N) (fil : FilteredAt μ J) (f : J ⟶ C) (c : Vertex (cocones f))
    (col : IsColimit f c) (x : Vertex C) (hx : CompactAt μ x)
    (loc : ∀ j, SmallMapping.{u,v} x (f.app _ j)) :
    SmallMapping.{u,v} x (apex f c) := by
  classical
  have : Small.{v} (Finset J.N) :=
    small_of_injective (f := fun t : Finset J.N => (t : Set J.N)) Finset.coe_injective
  have : (mappingSpace x (apex f c)).KanComplex := mappingKan _ _
  obtain ⟨t,ht⟩ := splitTrivial _ (incomingTrivial x f c)
  let p := t ≫ comparison x f c
  have hp : Mot.WeakEquivalence p := (testSection x f c t ht).mp (hx J s fil f c col)
  let π := base (SSet.const x) f
  refine Regions.bounded p hp (Regions.byPieces
    (unionColimit (region J) (regionMono J) π (regionCover J)) ?_ p hp ?_)
  · intro i
    change Mono (((region J i).preimage π).ι)
    infer_instance
  intro i
  let R := region J i
  let U := R.preimage π
  have : R.toSSet.Finite := regionFinite J i
  have small : HasCardinalLT R.toSSet.N μ := hasCardinalLT_of_finite _ _ reg.aleph0_le
  obtain ⟨d⟩ := fil.2 R.toSSet small R.ι
  let j := apex R.ι d
  let a : (U : SSet) ⟶ (R : SSet) := Subcomplex.lift (U.ι ≫ π) (by
    rintro m _ ⟨z,rfl⟩
    exact z.property)
  obtain ⟨g,H,l,r⟩ := toTip x f U.ι j (a ≫ legs R.ι d)
    (by rw [Category.assoc,(legEnds _ _).1]; rfl)
    (by rw [Category.assoc,(legEnds _ _).2,comp_const])
  exact ⟨⟨_,mappingKan x (f.app _ j)⟩,g, enter x f j ≫ p,H ≫ p,
    by erw [← Category.assoc,l]; rfl, by erw [← Category.assoc,r,Category.assoc],loc j⟩

end GeoVolumeTwo.MotRelationsRank

namespace GeoVolumeTwo.MotRelationsRank
open scoped SSet.modelCategoryQuillen
open MonoidalClosed Mot Mot.MappingCore Mot.MappingUniversal MotMappingCore Pointwise Comparison
open MotMappingPointwise Border SSet

/-- A homotopy which is stationary on the vertices of a subcomplex
extends from its prescribed starting map. -/
lemma extendFixedVertices {C B : SSet.{u}} [C.Quasicategory] (D : B.Subcomplex)
    (a : B ⟶ C) (H : (D : SSet) ⟶ Arr C) (h : H ≫ src C = D.ι ≫ a)
    (hv : ∀ x : Vertex (D : SSet), H.app _ x = (still (D.ι ≫ a)).app _ x) :
    ∃ G : B ⟶ Arr C, G ≫ src C = a ∧ D.ι ≫ G = H := by
  have := MotRelationsRankModel.sourceInner C
  obtain ⟨G,l,r,_⟩ := relativeLift (src C) a D H h
    (fun x => frozen Δ[1] (a.app _ x)) (fun x => MotRelationsRankModel.frozenEnd (a.app _ x) 0)
    (fun x => (hv x).trans (stillVertex _ x)) (fun _ _ _ => MotRelationsRankModel.localSource _ _)
  exact ⟨G,l,r⟩

end GeoVolumeTwo.MotRelationsRank

namespace GeoVolumeTwo.MotRelationsRank
open Mot Mot.MappingCore Mot.MappingUniversal MotMappingCore Pointwise Comparison
open MotMappingPointwise Border MonoidalClosed SSet Limits relativeCellComplexOfMono
namespace RelativeSections

variable {B C : SSet.{u}} {I : Type u}
set_option maxHeartbeats 600000

lemma range_small {X Y : Type u} (f : I → X) (g : I → Y) [Small.{v} Y]
    (h : ∀ i j, g i = g j → f i = f j) : Small.{v} (Set.range f) := by
  choose r e using fun x : Set.range f => x.property
  apply small_of_injective (f := fun x => g (r x))
  intro x y k
  exact Subtype.ext ((e x).symm.trans ((h _ _ k).trans (e y)))

/-- Choose representatives cell by cell over the small family of already
normalized boundaries. -/
lemma normalize_cell [C.Quasicategory] (D : B.Subcomplex) (F : I → (B ⟶ C))
    (hv : ∀ x : Vertex B, x ∈ D.obj _)
    (loc : ∀ i, ∀ (n : ℕ) (x : B _⦋n+1⦌), x ∉ D.obj _ →
      SmallMapping.{u,v} ((SSet.yonedaEquiv.symm x ≫ F i).app _ (stdSimplex.obj₀Equiv.symm 0))
        ((SSet.yonedaEquiv.symm x ≫ F i).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _))))
    (n : ℕ) (s : Small.{v} (Set.range fun i => (skeletonOfMono D.ι n).ι ≫ F i))
    (c : Cell D.ι n) :
    ∃ H : I → (Δ[n] ⟶ Arr C),
      (∀ i, H i ≫ src C = c.map ≫ F i) ∧
      (∀ i, ∂Δ[n].ι ≫ H i = ∂Δ[n].ι ≫ still (c.map ≫ F i)) ∧
      Small.{v} (Set.range fun i => H i ≫ tgt C) := by
  cases n with
  | zero => exact (c.notMem ⟨⟨_,hv c.simplex⟩,rfl⟩).elim
  | succ n =>
    let a (i : I) := ∂Δ[n+1].ι ≫ c.map ≫ F i
    have sm : Small.{v} (Set.range a) := by
      apply range_small a (Set.rangeFactorization (fun i => (skeletonOfMono D.ι (n+1)).ι ≫ F i))
      intro i j e
      have w : (skeletonOfMono D.ι (n+1)).ι ≫ F i = (skeletonOfMono D.ι (n+1)).ι ≫ F j :=
        congrArg Subtype.val e
      unfold a
      rw [← c.ι_b_ι_assoc,← c.ι_t_ι_eq_ι_l_b_ι_assoc,w,
        c.ι_t_ι_eq_ι_l_b_ι_assoc,c.ι_b_ι_assoc]
    have h (z : Set.range a) : SmallMapping.{u,v}
        (z.val.app _ (point 0)) (z.val.app _ (point (Fin.last _))) := by
      obtain ⟨i,hi⟩ := z.property
      rw [← hi]
      exact loc i n c.simplex (fun hx => c.notMem ⟨⟨_,hx⟩,rfl⟩)
    choose S ss _ rep using fun z : Set.range a =>
      MotRelationsRankSimplices.representatives C n z.val (h z)
    let z := Set.rangeFactorization a
    choose g hg H l r t using fun i => rep (z i) (c.map ≫ F i) rfl
    let G (i : I) := curry ((β_ _ _).hom ≫ H i)
    refine ⟨G,fun i => ?_,fun i => ?_,?_⟩
    · unfold G; rw [src,← end_uncurry,uncurry_curry]; exact l i
    · apply uncurry_injective
      unfold G
      rw [uncurry_natural_left,uncurry_curry,stillPre,still,uncurry_curry]
      have e := congrArg ((β_ Δ[1] (∂Δ[n+1] : SSet)).hom ≫ ·) (t i)
      exact e
    · have e (i) : G i ≫ tgt C = g i := by
        unfold G; rw [tgt,← end_uncurry,uncurry_curry]; exact r i
      apply range_small _ (fun i => (⟨z i, g i, hg i⟩ : Σ w, S w))
      intro i j eq
      rw [e,e]
      exact congrArg (fun u : Σ w, S w => u.2.val) eq

lemma normalize_stage [C.Quasicategory] (D : B.Subcomplex) (F : I → (B ⟶ C))
    (sm : ∀ m, Small.{v} (B.obj m)) (hv : ∀ x : Vertex B, x ∈ D.obj _)
    (loc : ∀ i, ∀ (n : ℕ) (x : B _⦋n+1⦌), x ∉ D.obj _ →
      SmallMapping.{u,v} ((SSet.yonedaEquiv.symm x ≫ F i).app _ (stdSimplex.obj₀Equiv.symm 0))
        ((SSet.yonedaEquiv.symm x ≫ F i).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _))))
    (n : ℕ) (s : Small.{v} (Set.range fun i => (skeletonOfMono D.ι n).ι ≫ F i)) :
    ∃ H : I → ((skeletonOfMono D.ι (n+1) : SSet) ⟶ Arr C),
      (∀ i, H i ≫ src C = (skeletonOfMono D.ι (n+1)).ι ≫ F i) ∧
      (∀ i, r D.ι n ≫ H i = still ((skeletonOfMono D.ι n).ι ≫ F i)) ∧
      Small.{v} (Set.range fun i => H i ≫ tgt C) := by
  choose G hG kG sG using normalize_cell D F hv loc n s
  let K := skeletonOfMono D.ι
  let m (i : I) := Sigma.desc (fun c => G c i)
  have g (c : Cell D.ι n) (i : I) : c.ιSigmaStdSimplex ≫ m i = G c i := by
    simp [m, Cell.ιSigmaStdSimplex]
  let u (i : I) := (K n).ι ≫ F i
  have w (i) : t D.ι n ≫ still (u i) = l D.ι n ≫ m i := by
    apply Sigma.hom_ext
    intro c
    change c.ιSigmaBoundary ≫ _ = c.ιSigmaBoundary ≫ _
    unfold u K
    rw [c.ι_l_assoc, g, kG, stillPre, stillPre, stillPre,
      c.ι_t_ι_eq_ι_l_b_ι_assoc, c.ι_b_ι_assoc]
  let p := isPushout D.ι n
  let H i := p.desc _ _ (w i)
  have a i : r D.ι n ≫ H i = still (u i) := p.inl_desc _ _ _
  have d i : b D.ι n ≫ H i = m i := p.inr_desc _ _ _
  refine ⟨H,fun i => ?_,a,?_⟩
  · apply p.hom_ext
    · rw [← Category.assoc, a, src, stillEnd]
      rfl
    · rw [← Category.assoc, d]
      apply Sigma.hom_ext
      intro c
      change c.ιSigmaStdSimplex ≫ _ = c.ιSigmaStdSimplex ≫ _
      rw [← Category.assoc, g, hG, c.ι_b_ι_assoc]
  · have : Small.{v} (Cell D.ι n) := small_of_injective
      (f := fun c : Cell D.ι n => c.simplex) (fun _ _ e => Cell.ext e)
    let key (i : I) := (Set.rangeFactorization u i, fun c : Cell D.ι n =>
      Set.rangeFactorization (fun j => G c j ≫ tgt C) i)
    apply range_small _ key
    intro i j eq
    apply p.hom_ext
    · have e : u i = u j := congrArg (fun x => x.1.val) eq
      rw [← Category.assoc, ← Category.assoc, a, a, e]
    · rw [← Category.assoc, ← Category.assoc, d, d]
      apply Sigma.hom_ext
      intro c
      change c.ιSigmaStdSimplex ≫ _ = c.ιSigmaStdSimplex ≫ _
      rw [← Category.assoc, ← Category.assoc, g, g]
      exact congrArg (fun x => (x.2 c).val) eq

lemma compose_relative [C.Quasicategory] (D : B.Subcomplex) (H G : B ⟶ Arr C)
    (h : H ≫ tgt C = G ≫ src C)
    (e : D.ι ≫ G = still (D.ι ≫ H ≫ tgt C)) :
    ∃ F : B ⟶ Arr C, F ≫ src C = H ≫ src C ∧ F ≫ tgt C = G ≫ tgt C ∧
      D.ι ≫ F = D.ι ≫ H := by
  obtain ⟨F,fixed,l,r⟩ := MotRelationsRankModel.changeEnd D.ι H (G ≫ tgt C)
    ((β_ _ _).hom ≫ uncurry G) ((end_uncurry G 0).trans h.symm) (end_uncurry G 1) (by
      have k := congrArg uncurry e
      rw [uncurry_natural_left,still,uncurry_curry] at k
      exact congrArg ((β_ (D : SSet) Δ[1]).hom ≫ ·) k)
  exact ⟨F,l,r,fixed⟩

lemma le_stage (D : B.Subcomplex) (n : ℕ) : D ≤ skeletonOfMono D.ι n :=
  le_sup_of_le_left (fun _ _ hx => ⟨⟨_,hx⟩,rfl⟩)

structure Normalized (D : B.Subcomplex) (a : (D : SSet) ⟶ C)
    (f : I → (B ⟶ C)) (n : ℕ) where
  H : I → (B ⟶ Arr C)
  src_eq : ∀ i, H i ≫ src C = f i
  fixed : ∀ i, D.ι ≫ H i = still a
  sm : Small.{v} (Set.range fun i => (skeletonOfMono D.ι n).ι ≫ H i ≫ tgt C)

lemma normalize_more [C.Quasicategory] (D : B.Subcomplex) (a : (D : SSet) ⟶ C)
    (sm : ∀ m, Small.{v} (B.obj m)) (hv : ∀ x : Vertex B, x ∈ D.obj _)
    (loc : ∀ (g : B ⟶ C), D.ι ≫ g = a → ∀ (n : ℕ) (x : B _⦋n+1⦌), x ∉ D.obj _ →
      SmallMapping.{u,v} ((SSet.yonedaEquiv.symm x ≫ g).app _ (stdSimplex.obj₀Equiv.symm 0))
        ((SSet.yonedaEquiv.symm x ≫ g).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _))))
    (f : I → (B ⟶ C)) (n : ℕ) (q : Normalized.{u,v} D a f n) :
    ∃ w : Normalized.{u,v} D a f (n+1), ∀ i,
      (skeletonOfMono D.ι n).ι ≫ w.H i = (skeletonOfMono D.ι n).ι ≫ q.H i := by
  let K := skeletonOfMono D.ι
  let F (i : I) := q.H i ≫ tgt C
  have he (i) : D.ι ≫ F i = a := by unfold F; rw [← Category.assoc,q.fixed,tgt,stillEnd]
  obtain ⟨G,l,rG,s⟩ := normalize_stage D F sm hv (fun i => loc _ (he i)) n q.sm
  have fix (i) (x : Vertex (K (n+1) : SSet)) :
      (G i).app _ x = (still ((K (n+1)).ι ≫ F i)).app _ x := by
    let z : Vertex (K n : SSet) := ⟨x.val,le_stage D n _ (hv x.val)⟩
    have e : r D.ι n ≫ G i = r D.ι n ≫ still ((K (n+1)).ι ≫ F i) := by
      rw [rG,stillPre]; rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e _) z
  choose L lL rL using fun i => extendFixedVertices (K (n+1)) (F i) (G i) (l i) (fix i)
  have e (i) : (K n).ι ≫ L i = still ((K n).ι ≫ q.H i ≫ tgt C) := by
    change (r D.ι n ≫ (K (n+1)).ι) ≫ L i = _
    rw [Category.assoc,rL,rG]
  choose H hH kH tH using fun i => compose_relative (K n) (q.H i) (L i) (lL i).symm (e i)
  refine ⟨⟨H,fun i => (hH i).trans (q.src_eq i), fun i => ?_, ?_⟩,tH⟩
  · exact (congrArg (Subcomplex.homOfLE (le_stage D n) ≫ ·) (tH i)).trans (q.fixed i)
  · have z : (fun i => (K (n+1)).ι ≫ H i ≫ tgt C) = (fun i => G i ≫ tgt C) := by
      funext i
      rw [kH,← Category.assoc,rL]
    rw [← z] at s
    exact s

lemma compatible_limit (D : B.Subcomplex) (H : ℕ → (B ⟶ Arr C))
    (k : ∀ n, (skeletonOfMono D.ι n).ι ≫ H (n+1) = (skeletonOfMono D.ι n).ι ≫ H n) :
    ∃ G : B ⟶ Arr C, ∀ n, (skeletonOfMono D.ι n).ι ≫ G = (skeletonOfMono D.ι n).ι ≫ H n := by
  let R := relativeCellComplexOfMono D.ι
  let K := skeletonOfMono D.ι
  have compat (n m : ℕ) (e : n ≤ m) :
      R.F.map (homOfLE e) ≫ (K m).ι ≫ H m = (K n).ι ≫ H n := by
    induction e with
    | refl => rfl
    | @step m h ih =>
      exact (congrArg (Subcomplex.homOfLE (K.monotone h) ≫ ·) (k m)).trans ih
  let s : Cocone R.F :=
    { pt := Arr C
      ι := { app := fun n => (K n).ι ≫ H n
             naturality := fun n m f => (compat n m (leOfHom f)).trans (Category.comp_id _).symm } }
  exact ⟨R.isColimit.desc s,fun n => R.isColimit.fac s n⟩

lemma normalize [C.Quasicategory] (D : B.Subcomplex) (a : (D : SSet) ⟶ C)
    (sm : ∀ m, Small.{v} (B.obj m)) (hv : ∀ x : Vertex B, x ∈ D.obj _)
    (loc : ∀ (g : B ⟶ C), D.ι ≫ g = a → ∀ (n : ℕ) (x : B _⦋n+1⦌), x ∉ D.obj _ →
      SmallMapping.{u,v} ((SSet.yonedaEquiv.symm x ≫ g).app _ (stdSimplex.obj₀Equiv.symm 0))
        ((SSet.yonedaEquiv.symm x ≫ g).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _))))
    (f : I → (B ⟶ C)) (hf : ∀ i, D.ι ≫ f i = a) :
    ∃ G : I → (B ⟶ Arr C), (∀ i, G i ≫ src C = f i) ∧
      (∀ i, D.ι ≫ G i = still a) ∧ Small.{v} (Set.range fun i => G i ≫ tgt C) := by
  have z : Small.{v} (Set.range fun i => (skeletonOfMono D.ι 0).ι ≫ still (f i) ≫ tgt C) := by
    rw [skeletonOfMono_zero, show Subcomplex.range D.ι = D by simp]
    apply range_small.{u,v} _ (fun _ => PUnit.unit)
    intro i j _
    rw [tgt,stillEnd,stillEnd,hf,hf]
  let q₀ : Normalized.{u,v} D a f 0 :=
    ⟨fun i => still (f i),fun i => stillEnd _ _,fun i => by rw [stillPre,hf],z⟩
  let step := normalize_more D a sm hv loc f
  let q : ∀ n, Normalized.{u,v} D a f n := Nat.rec q₀ (fun n u => (step n u).choose)
  choose G g using fun i => compatible_limit D (fun n => (q n).H i)
    (fun n => (step n (q n)).choose_spec i)
  let K := skeletonOfMono D.ι
  let code (n : ℕ) (i : I) := (K n).ι ≫ (q n).H i ≫ tgt C
  have ss : ∀ n, Small.{v} (Set.range (code n)) := fun n => (q n).sm
  let R := relativeCellComplexOfMono D.ι
  refine ⟨G,fun i => ?_,fun i => ?_,?_⟩
  · apply R.isColimit.hom_ext
    intro n
    change (K n).ι ≫ _ = _
    unfold K
    rw [← Category.assoc,g,Category.assoc,(q n).src_eq]
    rfl
  · exact (congrArg (Subcomplex.homOfLE (le_stage D 0) ≫ ·) (g i 0)).trans ((q 0).fixed i)
  · apply range_small _ (fun i n => Set.rangeFactorization (code n) i)
    intro i j e
    apply R.isColimit.hom_ext
    intro n
    change (skeletonOfMono D.ι n).ι ≫ _ = (skeletonOfMono D.ι n).ι ≫ _
    rw [← Category.assoc,← Category.assoc,g,g,Category.assoc,Category.assoc]
    exact congrArg Subtype.val (congrFun e n)

end RelativeSections

/-- Count extensions relative to a subcomplex containing every vertex.
Only mapping spaces between the ends of the remaining simplices are used. -/
lemma small_extensions {C B : SSet.{u}} [C.Quasicategory] (s : ∀ m, Small.{v} (B.obj m))
    (D : B.Subcomplex) (a : (D : SSet) ⟶ C) (hv : ∀ x : Vertex B, x ∈ D.obj _)
    (loc : ∀ (f : B ⟶ C), D.ι ≫ f = a → ∀ (n : ℕ) (x : B _⦋n+1⦌), x ∉ D.obj _ →
      SmallMapping.{u,v} ((SSet.yonedaEquiv.symm x ≫ f).app _ (stdSimplex.obj₀Equiv.symm 0))
        ((SSet.yonedaEquiv.symm x ≫ f).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _)))) :
    Small.{v} (Fillers.Classes D.ι a) := by
  choose f e using fun i : Fillers.Classes D.ι a => Quot.mk_surjective i
  obtain ⟨G,l,r,sm⟩ := RelativeSections.normalize D a s hv loc
    (fun i => (f i).val) (fun i => (f i).property)
  let g (i) : Fillers.Ext D.ι a := ⟨G i ≫ tgt C,by rw [← Category.assoc,r,tgt,stillEnd]⟩
  have eq (i) : i = Quot.mk Fillers.Rel (g i) := by
    refine (e i).symm.trans (Quot.sound ?_)
    refine ⟨(β_ _ _).hom ≫ uncurry (G i),(end_uncurry _ 0).trans (l i),end_uncurry _ 1,?_⟩
    have h := congrArg uncurry (r i)
    rw [uncurry_natural_left,still,uncurry_curry] at h
    exact congrArg ((β_ (D : SSet) Δ[1]).hom ≫ ·) h
  apply small_of_injective (f := Set.rangeFactorization (fun i => G i ≫ tgt C))
  intro i j h
  have hh := congrArg Subtype.val h
  exact (eq i).trans ((congrArg (Quot.mk Fillers.Rel)
    (show g i = g j from Subtype.ext hh)).trans (eq j).symm)

end GeoVolumeTwo.MotRelationsRank

namespace GeoVolumeTwo.MotRelationsRank.Sections
open Mot Mot.MappingCore MotMappingCore MonoidalClosed SSet

abbrev Box (J T : SSet.{u}) := Δ[1] ⊗ (J ⊗ T)

lemma box_small (J : SSet.{u}) (s : Small.{v} J.N) (n : ℕ) (m : SimplexCategoryᵒᵖ) :
    Small.{v} ((Box J Δ[n]).obj m) := by
  have : Small.{v} (J.obj m) := by
    obtain ⟨m⟩ := m
    induction m using SimplexCategory.rec with | _ k
    apply small_of_surjective (f := fun a : Σ z : J.N, ⦋k⦌ ⟶ ⦋z.dim⦌ =>
      J.map a.2.op a.1.simplex)
    intro x
    obtain ⟨l,f,_,y,rfl⟩ := J.exists_nonDegenerate x
    exact ⟨⟨SSet.N.mk y.val y.property, f⟩,rfl⟩
  have : Small.{v} (Δ[1].obj m) := small_of_injective stdSimplex.objEquiv.injective
  have : Small.{v} (Δ[n].obj m) := small_of_injective stdSimplex.objEquiv.injective
  change Small.{v} (Δ[1].obj m × J.obj m × Δ[n].obj m)
  infer_instance

lemma box_ends {J T C : SSet.{u}} (f : J ⟶ C) (y : Vertex C) (p : Box J T ⟶ C)
    (l : atEnd 0 _ ≫ p = fst _ _ ≫ f) (r : atEnd 1 _ ≫ p = SSet.const y)
    (loc : ∀ j : Vertex J, SmallMapping.{u,v} (f.app _ j) y) (n : ℕ)
    (x : (Box J T) _⦋n+1⦌) (h : ∀ i : Fin 2, x.1 ≠ stdSimplex.const 1 i _) :
    SmallMapping.{u,v} ((SSet.yonedaEquiv.symm x ≫ p).app _ (stdSimplex.obj₀Equiv.symm 0))
      ((SSet.yonedaEquiv.symm x ≫ p).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _))) := by
  let t : Δ[1] _⦋n+1⦌ := x.1
  have h₀ : t 0 = 0 := by
    by_contra ne
    apply h 1
    apply stdSimplex.ext
    intro i
    have w : t 0 ≤ t i := stdSimplex.monotone_apply t (Fin.zero_le i)
    change t i = 1
    revert ne w; generalize t 0 = a; generalize t i = b; fin_cases a <;> fin_cases b <;> decide
  have h₁ : t (Fin.last _) = 1 := by
    by_contra ne
    apply h 0
    apply stdSimplex.ext
    intro i
    have w : t i ≤ t (Fin.last _) := stdSimplex.monotone_apply t (Fin.le_last i)
    change t i = 0
    revert ne w; generalize t (Fin.last _) = a; generalize t i = b; fin_cases a <;> fin_cases b <;> decide
  let z (i : Fin (n+2)) := (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm i)
  have eq (i : Fin (n+2)) (a : Fin 2) (ha : t i = a) :
      z i = (atEnd a (J ⊗ T)).app _ (z i).2 := by
    refine Prod.ext ?_ rfl
    apply stdSimplex.obj₀Equiv.injective
    exact ha
  change SmallMapping.{u,v} (p.app _ (z 0)) (p.app _ (z (Fin.last _)))
  rw [eq 0 0 h₀,eq (Fin.last _) 1 h₁]
  have a := ConcreteCategory.congr_hom (NatTrans.congr_app l _) (z 0).2
  have b := ConcreteCategory.congr_hom (NatTrans.congr_app r _) (z (Fin.last _)).2
  rw [NatTrans.comp_app,ConcreteCategory.comp_apply] at a b
  rw [a,b,MappingUniversal.constVertex]
  exact loc _
end GeoVolumeTwo.MotRelationsRank.Sections

namespace GeoVolumeTwo.MotRelationsRank.Sections
open Mot Mot.MappingCore MotMappingCore MonoidalClosed SSet
variable {J C T U : SSet.{u}} {f : J ⟶ C} {y : Vertex C}

abbrev SectionsTo (f : J ⟶ C) (y : Vertex C) :=
  mappingSpace (Named f) (Named (SSet.const (X := J) y))

def unpack (p : T ⟶ SectionsTo f y) : Box J T ⟶ C :=
  MotMappingCore.swap J T ≫ (prismEquiv T f (SSet.const y) p).val

lemma unpack_ends (p : T ⟶ SectionsTo f y) :
    atEnd 0 _ ≫ unpack p = fst _ _ ≫ f ∧ atEnd 1 _ ≫ unpack p = SSet.const y := by
  have h := (prismEquiv T f (SSet.const y) p).property
  exact ⟨h.1,h.2.trans (comp_const _ _)⟩

lemma unpack_pre (i : U ⟶ T) (p : T ⟶ SectionsTo f y) :
    unpack (i ≫ p) = (Δ[1] ◁ (J ◁ i)) ≫ unpack p := by
  change MotMappingCore.swap J U ≫ uncurry (uncurry (i ≫ (p ≫ second _ _))) = _
  rw [uncurry_natural_left,uncurry_natural_left]
  rfl

lemma unpack_inj {p q : T ⟶ SectionsTo f y} (e : unpack p = unpack q) : p = q := by
  apply (prismEquiv T f (SSet.const y)).injective
  apply Subtype.ext
  let b : J ⊗ (Δ[1] ⊗ T) ⟶ Box J T :=
    (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ T) ≫ (α_ _ _ _).hom
  exact congrArg (b ≫ ·) e

lemma pack (p : Box J T ⟶ C) (l : atEnd 0 _ ≫ p = fst _ _ ≫ f)
    (r : atEnd 1 _ ≫ p = SSet.const y) : ∃ q : T ⟶ SectionsTo f y, unpack q = p := by
  let b : J ⊗ (Δ[1] ⊗ T) ⟶ Box J T :=
    (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ T) ≫ (α_ _ _ _).hom
  let z : Prism T f (SSet.const y) := ⟨b ≫ p, l, by rw [comp_const]; exact r⟩
  refine ⟨(prismEquiv _ _ _).symm z, ?_⟩
  rw [unpack,Equiv.apply_symm_apply]
  rfl

/-- The two ends of a prism, together with the prescribed parameter boundary. -/
def border (J : SSet.{u}) (D : T.Subcomplex) : (Box J T).Subcomplex where
  obj m := {x | (∃ i : Fin 2, x.1 = stdSimplex.const 1 i _) ∨ x.2.2 ∈ D.obj m}
  map a x h := by
    rcases h with ⟨i,e⟩ | h
    · left
      exact ⟨i,congrArg (Δ[1].map a) e⟩
    · exact Or.inr (D.map a h)

variable {D : T.Subcomplex}

lemma vertices (J : SSet.{u}) (D : T.Subcomplex) (x : Vertex (Box J T)) :
    x ∈ (border J D).obj _ := by
  left
  refine ⟨stdSimplex.obj₀Equiv x.1,?_⟩
  exact (stdSimplex.obj₀Equiv.symm_apply_apply x.1).symm

lemma border_eq {p q : Box J T ⟶ C}
    (e : (border J D).ι ≫ p = (border J D).ι ≫ q) :
    (∀ i : Fin 2, atEnd i _ ≫ p = atEnd i _ ≫ q) ∧
      (Δ[1] ◁ (J ◁ D.ι)) ≫ p = (Δ[1] ◁ (J ◁ D.ι)) ≫ q := by
  have h {m} (x : (Box J T).obj m) (hx : x ∈ (border J D).obj _) :
      p.app m x = q.app m x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e _) ⟨x,hx⟩
  constructor
  · intro i
    ext m x
    exact h _ (Or.inl ⟨i,rfl⟩)
  · ext m x
    exact h _ (Or.inr x.2.2.property)

lemma unpack_border {p q : T ⟶ SectionsTo f y} (e : D.ι ≫ p = D.ι ≫ q) :
    (border J D).ι ≫ unpack p = (border J D).ι ≫ unpack q := by
  have g : (Δ[1] ◁ (J ◁ D.ι)) ≫ unpack p = (Δ[1] ◁ (J ◁ D.ι)) ≫ unpack q := by
    rw [← unpack_pre,e,unpack_pre]
  have ends (i : Fin 2) : atEnd i _ ≫ unpack p = atEnd i _ ≫ unpack q := by
    fin_cases i
    · exact (unpack_ends p).1.trans (unpack_ends q).1.symm
    · exact (unpack_ends p).2.trans (unpack_ends q).2.symm
  ext m x
  obtain ⟨⟨t,j,z⟩,hx⟩ := x
  change (unpack p).app m (t,j,z) = (unpack q).app m (t,j,z)
  change (∃ i : Fin 2, t = stdSimplex.const 1 i m) ∨ z ∈ D.obj m at hx
  rcases hx with ⟨i,rfl⟩ | h
  · exact congrArg (fun p : J ⊗ T ⟶ C => p.app m (j,z)) (ends i)
  · exact congrArg (fun p : Box J D ⟶ C => p.app m (t,j,⟨z,h⟩)) g

open Fillers
variable {a : (D : SSet) ⟶ SectionsTo f y}

lemma pack_extension (b : Ext D.ι a)
    (p : Ext (border J D).ι ((border J D).ι ≫ unpack b.val)) :
    ∃ d : Ext D.ι a, unpack d.val = p.val := by
  obtain ⟨ends,bd⟩ := border_eq p.property
  obtain ⟨q,eq⟩ := pack p.val ((ends 0).trans (unpack_ends b.val).1)
    ((ends 1).trans (unpack_ends b.val).2)
  refine ⟨⟨q,?_⟩,eq⟩
  apply unpack_inj
  rw [unpack_pre,eq,bd,← unpack_pre,b.property]

def align (J T : SSet.{u}) : Box J (T ⊗ Δ[1]) ⟶ Box J T ⊗ Δ[1] :=
  (Δ[1] ◁ (α_ J T Δ[1]).inv) ≫ (α_ _ _ _).inv

lemma pack_homotopy {p q : Ext D.ι a} (H : Box J T ⊗ Δ[1] ⟶ C)
    (l : ι₀ ≫ H = unpack p.val) (r : ι₁ ≫ H = unpack q.val)
    (fixed : ((border J D).ι ▷ Δ[1]) ≫ H = fst _ _ ≫ (border J D).ι ≫ unpack p.val) :
    Fillers.Rel p q := by
  have fix {m} (x : (Box J T).obj m) (hx : x ∈ (border J D).obj _) (t : Δ[1].obj m) :
      H.app m (x,t) = (unpack p.val).app m x :=
    congrArg (fun g : (border J D : SSet) ⊗ Δ[1] ⟶ C => g.app m (⟨x,hx⟩,t)) fixed
  have ends (i : Fin 2) :
      atEnd i _ ≫ align J T ≫ H = (J ◁ fst T Δ[1]) ≫ atEnd i _ ≫ unpack p.val := by
    ext m x
    exact fix (stdSimplex.const 1 i _,x.1,x.2.1) (Or.inl ⟨i,rfl⟩) x.2.2
  obtain ⟨h,eh⟩ := pack (f := f) (y := y) (align J T ≫ H)
    (by rw [ends,(unpack_ends p.val).1]; rfl)
    (by rw [ends,(unpack_ends p.val).2,comp_const])
  refine ⟨h,unpack_inj ?_,unpack_inj ?_,unpack_inj ?_⟩
  · rw [unpack_pre,eh]
    exact l
  · rw [unpack_pre,eh]
    exact r
  · rw [unpack_pre,eh,unpack_pre,← p.property,unpack_pre]
    ext m x
    exact fix (x.1,x.2.1,x.2.2.1.val) (Or.inr x.2.2.1.property) x.2.2.2

lemma small_classes (b : Ext D.ι a)
    (h : Small.{v} (Classes (border J D).ι ((border J D).ι ≫ unpack b.val))) :
    Small.{v} (Classes D.ι a) := by
  choose d hd using pack_extension b
  let toClass : Classes (border J D).ι ((border J D).ι ≫ unpack b.val) → Classes D.ι a :=
    Quot.map d (by
      rintro p q ⟨H,l,r,fixed⟩
      refine pack_homotopy H (l.trans (hd p).symm) (r.trans (hd q).symm) ?_
      rw [hd,p.property]
      exact fixed)
  apply small_of_surjective (f := toClass)
  intro x
  induction x using Quot.inductionOn with
  | _ p =>
    let z : Ext (border J D).ι ((border J D).ι ≫ unpack b.val) :=
      ⟨unpack p.val,unpack_border (p.property.trans b.property.symm)⟩
    exact ⟨Quot.mk _ z,congrArg (Quot.mk _) (show d z = p from Subtype.ext (unpack_inj (hd z)))⟩

end GeoVolumeTwo.MotRelationsRank.Sections

namespace GeoVolumeTwo.MotRelationsRank
open Mot MotMappingCore MotMappingCore.Pointwise MotKan SSet Tracks Components
variable {A B C J : SSet.{u}}

open Sections in
/-- A transformation into a constant diagram has a prism model. With the
ends and parameter boundary fixed, all remaining simplices run from a
diagram vertex to the given target. -/
lemma small_sections [C.Quasicategory] (s : Small.{v} J.N) (f : J ⟶ C) (y : Vertex C)
    (loc : ∀ j : Vertex J, SmallMapping.{u,v} (f.app _ j) y) :
    SmallMapping.{u,v} (Named f) ((diagonal J C).app _ y) := by
  rw [diagonalNamed]
  apply Fillers.bounded_of_classes
  intro n a
  cases isEmpty_or_nonempty (Fillers.Ext ∂Δ[n].ι a) with
  | inl e => exact small_of_surjective (Quot.mk_surjective (r := @Fillers.Rel _ _ _ ∂Δ[n].ι a))
  | inr h =>
    obtain ⟨b⟩ := h
    apply small_classes b
    apply small_extensions (box_small J s n) _ _ (vertices _ _)
    intro g hg k x hx
    have ends := (border_eq hg).1
    apply box_ends f y g ((ends 0).trans (unpack_ends b.val).1)
      ((ends 1).trans (unpack_ends b.val).2) loc k x
    exact fun i hi => hx (Or.inl ⟨i,hi⟩)

lemma bounded_source [A.KanComplex] [B.KanComplex] (p : A ⟶ B)
    (hp : Mot.WeakEquivalence p) (b : Bounded.{u,v} B) : Bounded.{u,v} A := by
  have h := (weakIso p).mp hp
  have := b.1
  exact ⟨small_of_injective h.1.1,fun n x => (group_small_iff p h n).mpr (b.2 n _)⟩

/-- For smallness of maps *out* of colimits it suffices to bound the space
of transformations to a constant diagram. -/
lemma colimit_source [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cocones f))
    (hc : IsColimit f c) (y : Vertex C)
    (h : SmallMapping.{u,v} (Named f) ((diagonal J C).app _ y)) :
    SmallMapping.{u,v} (apex f c) y := by
  obtain ⟨p,_,hp,_⟩ := (MappingUniversal.universalMaps f y).1 c hc
  have := mappingKan (apex f c) y
  have := mappingKan (Named f) ((diagonal J C).app _ y)
  exact bounded_source p hp h

/-- Extend local smallness first along filtered presentations of the target
and then along presentations of the source. -/
lemma accessible_local (h : Accessible.{u,v} C) (x y : Vertex C) :
    SmallMapping.{u,v} x y := by
  obtain ⟨μ,qc,reg,_,G,_,loc,comp,gen⟩ := h
  obtain ⟨K,sK,_,d,hd,b,hb,rfl⟩ := gen x
  obtain ⟨L,sL,fil,f,hf,c,hc,rfl⟩ := gen y
  apply colimit_source d b hb
  apply small_sections sK
  intro j
  exact small_compact_target reg sL fil f c hc _ (comp _ (hd j))
    (fun l => loc _ (hd j) _ (hf l))

/-- A single regular uncountable rank makes both ends of every given arrow
compact and supplies a small family of compact generators at that rank. -/
theorem raised : Mot.RelationsRank.Expected.raised.{u,v} := by
  intro C h S sS
  obtain ⟨μ, κ, lt, reg, unct, ends, G, sG, loc, hG, gen⟩ := chooseRank h S sS
  have qc := h.1.choose_spec.1
  have cg : ∀ x ∈ G, CompactAt κ x := fun x hx => compact_mono lt.le (hG x hx)
  -- Choose one small set of colimit apices valid for all the original presentations.
  obtain ⟨B, sB, sm, get⟩ := representatives_of_model reg h.2 (accessible_local h.1)
    (MotRelationsRankModel.models C h G sG loc)
  let A := {x ∈ B | CompactAt κ x}
  let := sB
  have sa : Small.{v} A := small_of_injective
    (Set.inclusion_injective (show A ⊆ B from fun _ hx => hx.1))
  refine ⟨κ, reg, unct, ends, A, sa, fun x hx => sm x hx.1, fun _ hx => hx.2, ?_⟩
  intro y
  obtain ⟨J, sJ, _, f, hf, c, hc, eq⟩ := gen y
  choose d hd mem using fun s : Parts κ J =>
    get (stage s).toSSet (stage_below reg s) ((stage s).ι ≫ f)
      (fun j => hf ((stage s).ι.app _ j))
  -- Assemble the chosen restrictions while keeping the apex of the given colimit.
  obtain ⟨g, hg, b, hb, e⟩ := MotRelationsRankUnion.unions C h κ reg unct J sJ f c hc d hd
  refine ⟨nerve (Parts κ J), small_nerve sJ, parts_filtered reg, g, ?_, b, hb, e.trans eq⟩
  intro j
  rw [hg j]
  let s := j.obj 0
  exact ⟨mem s, MotFiltered.compactClosure κ reg C h.2 (stage s).toSSet (stage_below reg s)
    ((stage s).ι ≫ f) (fun k => cg _ (hf ((stage s).ι.app _ k))) (d s) (hd s)⟩

/-- For a family of vertices use its identity arrows. The index type may
live in any universe and the family may be empty. -/
theorem raised_vertices {I : Type*} [Small.{v} I] (h : Presentable.{u,v} C) (x : I → Vertex C) :
    ∃ κ : Cardinal.{v}, κ.IsRegular ∧ Cardinal.aleph0 < κ ∧
      (∀ i, CompactAt κ (x i)) ∧
      ∃ G : Set (Vertex C), Small.{v} G ∧
        (∀ z ∈ G, ∀ y : Vertex C, SmallMapping.{u,v} z y) ∧
        (∀ z ∈ G, CompactAt κ z) ∧
        ∀ y : Vertex C, ∃ J : SSet.{u}, Small.{v} J.N ∧ FilteredAt κ J ∧
          ∃ f : J ⟶ C, (∀ j : Vertex J, f.app _ j ∈ G) ∧
            ∃ c, IsColimit f c ∧ apex f c = y := by
  let a (i : I) := C.σ 0 (x i)
  obtain ⟨κ,reg,unc,ends,gen⟩ := raised C h (Set.range a) inferInstance
  refine ⟨κ,reg,unc,fun i => ?_,gen⟩
  have e : C.δ 0 (a i) = x i :=
    ConcreteCategory.congr_hom (C.δ_comp_σ_self (i := (0 : Fin 1))) (x i)
  exact e ▸ (ends (a i) (Set.mem_range_self i)).2

end GeoVolumeTwo.MotRelationsRank
