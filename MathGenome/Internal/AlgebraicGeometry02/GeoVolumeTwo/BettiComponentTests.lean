import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiFundamental
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiComponentTests
import Mathlib.AlgebraicGeometry.PullbackCarrier

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Set
open P202Specs P202Specs.RelativeSingularChains
open GeoVolumeTwo.Analytification
namespace GeoVolumeTwo.Betti.ComponentTests
open Fundamental TopologicalSpace IrreducibleCloseds
local instance schemeOrder (X : Scheme.{0}) : PartialOrder X := specializationOrder X

variable {Y Z : Variety} {d : ℕ}

/-- A closed embedding identifies the specializations of each point with
those of its image. The height of the generic image is thus the dimension. -/
lemma genericHeight (f : Z ⟶ Y) (hf : IsClosedImmersion f.left)
    (hd : IntegralDim Z d) (η : Y.left) (he : range f.left.base = closure {η}) :
    Order.height η = d := by
  have emb := f.left.isClosedEmbedding
  have lt (a b : Z.left) : f.left a < f.left b ↔ a < b :=
    and_congr emb.isInducing.specializes_iff (not_congr emb.isInducing.specializes_iff)
  have eq : ∀ a, Order.height a = Order.height (f.left a) := by
    apply Order.height_eq_of_strictMono f.left (fun {a b} h => (lt a b).mpr h)
    intro a b h
    have hb : b ∈ range f.left := (show f.left a ⤳ b from h.le).mem_closed
      emb.isClosed_range (mem_range_self a)
    obtain ⟨c,rfl⟩ := hb
    exact ⟨c,(lt c a).mp h,rfl⟩
  have dim : Order.krullDim Z.left = d :=
    (Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints).symm.trans hd.2.2
  have hη : η ∈ range f.left.base := he.symm ▸ subset_closure (mem_singleton η)
  obtain ⟨a,ha⟩ := hη
  apply le_antisymm
  · change f.left a = η at ha
    rw [← ha, ← eq]
    exact WithBot.coe_le_coe.mp ((Order.height_le_krullDim a).trans dim.le)
  · have hh : Order.krullDim Z.left ≤ (Order.height η : WithBot ℕ∞) := by
      rw [Order.krullDim_eq_iSup_height]
      refine iSup_le fun b => WithBot.coe_le_coe.mpr ?_
      rw [eq]
      exact Order.height_mono (specializes_iff_mem_closure.mpr (he ▸
        (show f.left b ∈ range f.left.base from mem_range_self b)))
    rw [dim] at hh
    exact WithBot.coe_le_coe.mp hh

/-- The largest member of a chain in the closed remainder has a generic
point strictly below one of the given points in the specialization order. -/
lemma dimensionDrop {I : Type} (η : I → Y.left)
    (hh : ∀ i, Order.height (η i) = d)
    (hc : ∀ y : Y.left, ∃ i, y ∈ closure {η i})
    {S : Set Y.left} (hs : IsClosed S) (hne : ∀ i, η i ∉ S) :
    topologicalKrullDim S < (d : WithBot ℕ∞) := by
  apply Order.krullDim_lt_coe_iff.mpr
  intro l
  let f := IrreducibleCloseds.map (Subtype.val : S → Y.left) continuous_subtype_val
  let L := l.map f (map_strictMono_of_isInducing IsInducing.subtypeVal)
  let e : IrreducibleCloseds Y.left ≃o Y.left := irreducibleSetEquivPoints
  let y := e L.last
  have hy : y ∈ S := by
    have hm : y ∈ (f l.last : Set Y.left) :=
      (L.last.2.isGenericPoint_genericPoint L.last.3).mem
    rw [IrreducibleCloseds.coe_map] at hm
    exact closure_minimal (show Subtype.val '' (l.last : Set S) ⊆ S from
      fun _ ⟨a,_,he⟩ => he ▸ a.property) hs hm
  obtain ⟨i,hi⟩ := hc y
  have hlt : y < η i := lt_of_le_of_ne (specializes_iff_mem_closure.mpr hi)
    (fun h => hne i (h ▸ hy))
  have hfin : Order.height y < ⊤ := (Order.height_mono hlt.le).trans_lt
    (by rw [hh]; exact ENat.natCast_lt_top _)
  have hl : (l.length : ℕ∞) ≤ Order.height y :=
    Order.length_le_height_last (p := L.map e e.strictMono)
  have hl' := hl.trans_lt (Order.height_strictMono hlt hfin)
  rw [hh,Nat.cast_lt] at hl'
  exact hl'

/-- Over an open contained in the component, the base change of its
closed immersion is surjective, hence an isomorphism by reducedness. -/
lemma liftOpen {W : Scheme.{0}} [IsReduced W] (g : W ⟶ Y.left)
    [IsOpenImmersion g] (f : Z ⟶ Y) [IsClosedImmersion f.left]
    (h : range g ⊆ range f.left) :
    ∃ k : W ⟶ Z.left, IsOpenImmersion k ∧ k ≫ f.left = g := by
  let a := pullback.fst g f.left
  let b := pullback.snd g f.left
  have : Surjective a := by
    rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_fst]
    exact eq_univ_of_forall fun x => h (mem_range_self x)
  have : IsIso a := isIso_of_isClosedImmersion_of_surjective a
  refine ⟨inv a ≫ b, inferInstance, ?_⟩
  rw [Category.assoc, show b ≫ f.left = a ≫ g from pullback.condition.symm,
    IsIso.inv_hom_id_assoc]

lemma smoothPatch {W : Scheme.{0}} [IsReduced W] (g : W ⟶ Y.left)
    [IsOpenImmersion g] (f : Z ⟶ Y) [IsClosedImmersion f.left]
    {V : Variety} (j : V ⟶ Z) [IsOpenImmersion j.left]
    (hs : SmoothOfRelativeDimension d V.hom)
    (h : range g ⊆ range f.left)
    (hr : ∀ x, f.left x ∈ range g → x ∈ range j.left) :
    SmoothOfRelativeDimension d (g ≫ Y.hom) := by
  obtain ⟨k,hk,e⟩ := liftOpen g f h
  have sub : range k ⊆ range j.left := by
    rintro _ ⟨x,rfl⟩
    apply hr
    change (k ≫ f.left) x ∈ range g
    rw [e]
    exact mem_range_self x
  let l := IsOpenImmersion.lift j.left k sub
  have hl : l ≫ j.left = k := IsOpenImmersion.lift_fac _ _ _
  rw [← e, Category.assoc, Over.w, ← hl, Category.assoc, Over.w]
  exact IsZariskiLocalAtSource.comp hs l

lemma smoothUnion {I : Type} (V : I → Y.left.Opens)
    (h : ∀ i, SmoothOfRelativeDimension d ((V i).ι ≫ Y.hom)) :
    SmoothOfRelativeDimension d ((iSup V).ι ≫ Y.hom) := by
  let O := iSup V
  let U := fun i => O.ι ⁻¹ᵁ V i
  have hu : iSup U = ⊤ := by
    refine top_le_iff.mp fun x _ => ?_
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (show x.val ∈ iSup V from x.property)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,hi⟩
  apply IsZariskiLocalAtSource.of_iSup_eq_top U hu
  intro i
  let g := (U i).ι ≫ O.ι
  have sub : range g ⊆ range (V i).ι := by
    rw [(V i).range_ι]
    rintro _ ⟨x,rfl⟩
    exact x.property
  let l := IsOpenImmersion.lift (V i).ι g sub
  have hl : l ≫ (V i).ι = g := IsOpenImmersion.lift_fac _ _ _
  rw [← Category.assoc]
  change SmoothOfRelativeDimension d (g ≫ Y.hom)
  rw [← hl, Category.assoc]
  exact IsZariskiLocalAtSource.comp (h i) l

/-- Remove the other components and the closed image of the complement
of the prescribed smooth patch on this component. -/
lemma shrink
    [IsReduced Y.left] {I : Type} [Finite I] (Z : I → Variety) (f : ∀ i, Z i ⟶ Y)
    (η : I → Y.left) (hd : ∀ i, IntegralDim (Z i) d)
    (hf : ∀ i, IsClosedImmersion (f i).left)
    (hin : Function.Injective η) (he : ∀ i, range (f i).left.base = closure {η i})
    (hc : ∀ y : Y.left, ∃ i, y ∈ range (f i).left.base)
    (U : ∀ i, (Z i).left.Opens) (hu : ∀ i, (U i : Set (Z i).left).Nonempty)
    (i : I) :
    ∃ V : Y.left.Opens, η i ∈ V ∧ SmoothOfRelativeDimension d (V.ι ≫ Y.hom) ∧
      (∀ y ∈ V, y ∈ range (f i).left.base ∧
        ∀ j, j ≠ i → y ∉ range (f j).left.base) ∧
      ∀ x, (f i).left x ∈ V → x ∈ U i := by
  have height := fun j => genericHeight (f j) (hf j) (hd j) (η j) (he j)
  let B := ⋃ j : {j // j ≠ i}, range (f j.val).left.base
  have hb : IsClosed B := isClosed_iUnion_of_finite fun j =>
    (f j.val).left.isClosedEmbedding.isClosed_range
  have hbi : η i ∉ B := by
    intro h
    obtain ⟨⟨j,hji⟩,hj⟩ := mem_iUnion.mp h
    change η i ∈ range (f j).left.base at hj
    rw [he] at hj
    have hlt : η i < η j := lt_of_le_of_ne (specializes_iff_mem_closure.mpr hj)
      (fun e => hji (hin e.symm))
    have bad := Order.height_strictMono hlt (by rw [height]; exact ENat.natCast_lt_top _)
    rw [height,height] at bad
    exact lt_irrefl _ bad
  obtain ⟨W,j,_,hj,hn,hs,_⟩ := RegularOpen.smoothOpen (Z i) d (hd i).1 (hd i).2.1 (hd i).2.2
  let A := (U i : Set (Z i).left) ∩ range j.left.base
  have ha : IsOpen A := (U i).isOpen.inter j.left.isOpenEmbedding.isOpen_range
  have : IsIntegral (Z i).left := (hd i).2.1
  have ha' : A.Nonempty := nonempty_preirreducible_inter (U i).isOpen
    j.left.isOpenEmbedding.isOpen_range (hu i) (range_nonempty j.left.base)
  let C := (f i).left.base '' Aᶜ
  have hC : IsClosed C := (f i).left.isClosedEmbedding.isClosedMap _ ha.isClosed_compl
  have hci : η i ∉ C := by
    intro h
    have sub : range (f i).left.base ⊆ C := by
      rw [he]
      exact closure_minimal (singleton_subset_iff.mpr h) hC
    obtain ⟨a,ha⟩ := ha'
    obtain ⟨b,hb,eb⟩ := sub (mem_range_self a)
    exact hb ((f i).left.isClosedEmbedding.injective eb ▸ ha)
  let V : Y.left.Opens := ⟨(B ∪ C)ᶜ,(hb.union hC).isOpen_compl⟩
  have other (y : Y.left) (hy : y ∈ V) (j : I) (hne : j ≠ i)
      (h : y ∈ range (f j).left.base) : False :=
    hy (Or.inl (mem_iUnion.mpr ⟨⟨j,hne⟩,h⟩))
  have sub (y : Y.left) (hy : y ∈ V) : y ∈ range (f i).left.base := by
    obtain ⟨j,hj⟩ := hc y
    by_cases h : j = i
    · exact h ▸ hj
    exact (other y hy j h hj).elim
  have inside (x) (hx : (f i).left x ∈ V) : x ∈ A := by
    by_contra h
    exact hx (Or.inr ⟨x,h,rfl⟩)
  refine ⟨V,fun h => h.elim hbi hci,?_,fun y hy => ⟨sub y hy,other y hy⟩,
    fun x hx => (inside x hx).1⟩
  apply smoothPatch V.ι (f i) j hs
  · rw [V.range_ι]
    exact fun y hy => sub y hy
  · rw [V.range_ι]
    exact fun x hx => (inside x hx).2

theorem onComponentsThm : onComponents := by
  intro Y P M d hy hred I hI Z f η hd hf hin he hc U hu z w test
  choose V hv hs hsub hinside using shrink Z f η hd hf hin he hc U hu
  let O := iSup V
  let W : Variety := Over.mk (O.ι ≫ Y.hom)
  let j : W ⟶ Y := Over.homMk O.ι rfl
  have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion O.ι)
  have drop : topologicalKrullDim ((range j.left.base)ᶜ : Set Y.left) <
      (d : WithBot ℕ∞) := by
    apply dimensionDrop η (fun i => genericHeight (f i) (hf i) (hd i) (η i) (he i))
    · intro y
      obtain ⟨i,hi⟩ := hc y
      exact ⟨i,he i ▸ hi⟩
    · exact j.left.isOpenEmbedding.isOpen_range.isClosed_compl
    · intro i hi
      apply hi
      change η i ∈ range O.ι
      rw [O.range_ι]
      exact Opens.mem_iSup.mpr ⟨i,hv i⟩
  apply determinationThm Y W j P M d hy hj (smoothUnion V hs) drop z w
  intro x
  have hx : underlying (Analytification.push j x) ∈ iSup V := (underlying x).property
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  have mem : Analytification.push j x ∈ range (Analytification.push (f i)) := by
    rw [(immersion_points (f i)).2]
    exact (hsub i _ hi).1
  obtain ⟨a,ha⟩ := mem
  rw [← ha] at hi ⊢
  exact test i a (hinside i _ hi) (hsub i _ hi).2

theorem nearGenericsThm : nearGenerics := by
  intro Y P M d hy hred I hI Z f η hd hf hin he hc z w test
  choose V hv eq using test
  let U := fun i => (f i).left ⁻¹ᵁ V i
  have hu (i) : (U i : Set (Z i).left).Nonempty := by
    have hm : η i ∈ range (f i).left.base := by
      rw [he]
      exact subset_closure (mem_singleton _)
    obtain ⟨a,ha⟩ := hm
    refine ⟨a,?_⟩
    change (f i).left.base a ∈ V i
    rw [ha]
    exact hv i
  apply onComponentsThm Y P M d hy hred I Z f η hd hf hin he hc U hu z w
  intro i x hx ho
  exact eq i _ hx ho

end GeoVolumeTwo.Betti.ComponentTests
