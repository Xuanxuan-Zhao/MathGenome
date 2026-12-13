import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineTwistSectionProducts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCorr
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOT01
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowModification

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ChowFirstChernAction (cycleClass)
open scoped TensorProduct AlgebraicGeometry
universe u
noncomputable section
namespace GeoVolumeTwo.MOT01
open MotProduct MotCorr
variable {k : Type u} [Field k] {X Y Z : Variety k}

def fg (f : Mor X Y) : Mor X (XY X Y) :=
  ⟨forward f, by change _ ≫ pullback.fst X.p Y.p ≫ X.p = _; simp [forward]⟩

instance fgClosed (f : Mor X Y) : IsClosedImmersion (fg f).val := by
  have : IsClosedImmersion ((fg f).val ≫ pullback.fst X.p Y.p) := by
    simp only [fg, forward, pullback.lift_fst]
    infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.fst X.p Y.p)

theorem forward_seq (f : Mor X Y) (g : Mor Y Z) :
    MotCorr.join (send (fg f) (fundamental X)) (send (fg g) (fundamental Y)) =
      send (fg (seq f g)) (fundamental X) := by
  unfold MotCorr.join
  rw [MotCorr.baseChange (fg g) (second X (XY Y Z)) (second X Y) (lift X (fg g))
    rfl (liftSquare X (fg g)), take_fundamental]
  have h : (lift X (fg g)).val ≫ (along X (first Y Z)).map.val = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [lift, fg, forward, along, first]
  have e : seq (seq (fg f) (lift X (fg g))) (lift X (second Y Z).map) =
      fg (seq f g) := by
    apply Subtype.ext
    apply pullback.hom_ext <;> simp [lift, fg, forward, second]
  rw [sectionProduct _ _ h, send_seq (fg f), send_seq, e]

variable {m n : ℤ}
theorem graph_exists (f : Mor X Y) (d : (X.dim : ℤ) = Y.dim - (n-m)) :
    ∃ a : Arrow X Y m n, tag a = send (fg f) (fundamental X) := by
  rw [send_fundamental]
  exact ⟨regrade _ d _, Sigma.ext d.symm (regrade_heq d _)⟩

theorem isGraph_of_tag (f : Mor X Y) {a : Arrow X Y m n}
    (h : tag a = send (fg f) (fundamental X)) : IsGraph f a := by
  rw [send_fundamental] at h
  exact ⟨fgClosed f, (Sigma.mk.inj h).2⟩

theorem pointPure (k : Type u) [Field k] : PureDimensional (Spec (.of k)) 0 := by
  intro x _
  have : Nonempty (closure ({x} : Set (Spec (.of k)))) :=
    ⟨⟨x, subset_closure (Set.mem_singleton x)⟩⟩
  let : Nonempty (TopologicalSpace.IrreducibleCloseds (closure ({x} : Set (Spec (.of k))))) :=
    ⟨⟨closure {this.some}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  rw [Nat.cast_zero]
  exact le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) Order.krullDim_nonneg

theorem vanish (X : Variety k) (i : ℤ) (h : i < 0 ∨ (X.dim : ℤ) < i)
    (a : ChowQ X.space i) : a = 0 := by
  induction a using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [ha, hb, add_zero]
  | tmul q a =>
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X.space i) a
    have hc : c = 0 := by
      ext x
      exfalso
      have b : pointDim x.val ≤ (X.dim : WithBot ℕ∞) :=
        (topologicalKrullDim_subspace_le _ _).trans (pure_bound X.pure)
      rw [x.property.2] at b
      have : i.toNat ≤ X.dim := by exact_mod_cast b
      have := x.property.1
      omega
    rw [hc, map_zero]
    exact TensorProduct.tmul_zero _ _

def SplitWith (R : Prop) (D : Operations k) {C S : Variety k}
    (r : Arrow C S 0 0) (i : Arrow S C 0 0)
    (s : Arrow C S 0 (-1)) (j : Arrow S C (-1) 0) : Prop :=
  let a := D.comp r i
  let b := D.comp s j
  let Δ := D.trans (ident C) 0
  let e := Δ - a - b
  D.comp i r = D.trans (ident S) 0 ∧ D.comp j s = D.trans (ident S) (-1) ∧
  D.comp i s = 0 ∧ D.comp j r = 0 ∧
  D.comp a a = a ∧ D.comp b b = b ∧ D.comp a b = 0 ∧ D.comp b a = 0 ∧
  D.comp e e = e ∧ D.comp i e = 0 ∧ D.comp j e = 0 ∧
  D.comp e r = 0 ∧ D.comp e s = 0 ∧ a + e + b = Δ ∧
  (R → e = 0)

theorem splitMaps {R : Prop} {D : Operations k} (H : MotCorr.Laws D) {C S : Variety k}
    (r : Arrow C S 0 0) (i : Arrow S C 0 0)
    (s : Arrow C S 0 (-1)) (j : Arrow S C (-1) 0)
    (ir : D.comp i r = D.trans (ident S) 0)
    (js : D.comp j s = D.trans (ident S) (-1))
    (is0 : D.comp i s = 0) (jr : D.comp j r = 0)
    (line : R →
      D.trans (ident C) 0 - D.comp r i - D.comp s j = 0) :
    SplitWith R D r i s j := by
  let a := D.comp r i
  let b := D.comp s j
  let e := D.trans (ident C) 0 - a - b
  have aa : D.comp a a = a := by
    unfold a
    rw [H.assoc, ← H.assoc i, ir, H.left]
  have bb : D.comp b b = b := by
    unfold b
    rw [H.assoc, ← H.assoc j, js, H.left]
  have ab : D.comp a b = 0 := by
    unfold a b
    rw [H.assoc, ← H.assoc i, is0, map_zero, LinearMap.zero_apply, map_zero]
  have ba : D.comp b a = 0 := by
    unfold a b
    rw [H.assoc, ← H.assoc j, jr, map_zero, LinearMap.zero_apply, map_zero]
  have ie : D.comp i e = 0 := by
    unfold e a b
    rw [map_sub, map_sub, H.right, ← H.assoc i, ir, H.left, ← H.assoc i, is0,
      map_zero, LinearMap.zero_apply, sub_self i, sub_zero]
  have je : D.comp j e = 0 := by
    unfold e a b
    rw [map_sub, map_sub, H.right, ← H.assoc j, jr, map_zero, LinearMap.zero_apply,
      sub_zero, ← H.assoc j, js, H.left, sub_self]
  have er : D.comp e r = 0 := by
    unfold e a b
    simp only [map_sub, LinearMap.sub_apply, H.left, H.assoc, ir, jr, H.right,
      map_zero, sub_self]
  have es : D.comp e s = 0 := by
    unfold e a b
    simp only [map_sub, LinearMap.sub_apply, H.left, H.assoc, js, is0, H.right,
      map_zero, sub_zero, sub_self]
  have ee : D.comp e e = e := by
    change D.comp e (D.trans (ident C) 0 - D.comp r i - D.comp s j) = e
    rw [map_sub, map_sub, H.right, ← H.assoc e, er, ← H.assoc e, es]
    simp
  refine ⟨ir, js, is0, jr, aa, bb, ab, ba, ee, ie, je, er, es, ?_, line⟩
  abel

open SchemeFoundations.ChowModification
open private projective_id from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowModification

abbrev point (k : Type u) [Field k] := pt k (projective_id _) (pointPure k)
abbrev structureMor (C : Variety k) : Mor C (point k) := ⟨C.p, Category.comp_id _⟩

def LineRelation (C : Variety k) (c : Mor (point k) C) : Prop :=
  let f := seq (structureMor C) c
  closedCycle C.dim (gr (ident C)).val - closedCycle C.dim (gr f).val -
    closedCycle C.dim (fg f).val ∈ RationalEquivalence (MotCorr.pair C C) C.dim

theorem diagonal_eq {C : Variety k} (c : Mor (point k) C)
    (rel : LineRelation C c) (b : Arrow C C 0 0)
    (hb : tag b = send (fg (seq (structureMor C) c)) (fundamental C)) :
    (operations k).trans (ident C) 0 -
      (operations k).trans (seq (structureMor C) c) 0 - b = 0 := by
  let f := seq (structureMor C) c
  let A := closedCycle C.dim (gr (ident C)).val
  let B := closedCycle C.dim (gr f).val
  let E := closedCycle C.dim (fg f).val
  let q := QuotientAddGroup.mk' (RationalEquivalence (MotCorr.pair C C) C.dim)
  have h : q (A - B - E) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr rel
  rw [map_sub, map_sub, sub_eq_zero] at h
  have he : cycle (XY C C) C.dim E =
      cycle (XY C C) C.dim (A - B) := by
    unfold cycle
    congr 1
    exact congrArg (fun a => (1 : ℚ) ⊗ₜ[ℤ] a) (by rw [map_sub]; exact h.symm :
      q E = q (A - B))
  rw [sub_eq_zero]
  apply tag_inj
  rw [hb, send_fundamental, he]
  have ha := tag_trans (ident C) 0
  have hb' := tag_trans f 0
  rw [send_fundamental] at ha
  rw [send_fundamental] at hb'
  have aux {S : Scheme.{u}} [IsNoetherian S] {i j : ℤ} (e : i = j)
      {a b : ChowQ S i} {x y : ChowQ S j} (u : HEq a x) (v : HEq b y) :
      HEq (a-b) (x-y) := by subst j; rw [eq_of_heq u, eq_of_heq v]
  refine Sigma.ext (Sigma.mk.inj ha).1 ?_
  change HEq _ ((1 : ℚ) ⊗ₜ[ℤ] q (A-B))
  rw [map_sub, TensorProduct.tmul_sub]
  exact aux (S := MotCorr.pair C C) (Sigma.mk.inj ha).1
    (Sigma.mk.inj ha).2 (Sigma.mk.inj hb').2

def ProjectiveLineFormula : Prop :=
  ∀ {k : Type u} [Field k] (C : Variety k), C.dim = 1 → GeometricallyConnected C.p →
    ∀ c : Mor (point k) C, Nonempty (Over.mk C.p ≅ projectiveSpace (Spec (.of k)) 1) →
      LineRelation C c

theorem curveSplitting (C : Variety k) (dim : C.dim = 1) (c : Mor (point k) C) :
    let S := point k
    let p := structureMor C
    let D := operations k
    ∃ (s : Arrow C S 0 (-1)) (j : Arrow S C (-1) 0),
      IsGraph p s ∧ IsGraph c j ∧
      D.comp (D.trans c 0) (D.trans p 0) = D.trans (seq p c) 0 ∧
      IsGraph (seq p c) (D.comp s j) ∧
      SplitWith (LineRelation C c) D (D.trans c 0) (D.trans p 0) s j := by
  intro S p D
  have zero : S.dim = 0 := rfl
  have cp : seq c p = ident S := Subtype.ext c.property
  obtain ⟨s, hs⟩ := graph_exists (m := 0) (n := -1) p (by
    change (C.dim : ℤ) = (S.dim : ℤ) - _
    omega)
  obtain ⟨j, hj⟩ := graph_exists (m := -1) (n := 0) c (by
    change (S.dim : ℤ) = (C.dim : ℤ) - _
    omega)
  have sj : tag ((operations k).comp s j) =
      send (fg (seq p c)) (fundamental C) := by
    rw [tag_comp, hs, hj, forward_seq]
  have H := categoryLaws k
  refine ⟨s, j, isGraph_of_tag p hs, isGraph_of_tag c hj, H.functorial p c 0,
    isGraph_of_tag (seq p c) sj, splitMaps H _ _ _ _ ?_ ?_ ?_ ?_ ?_⟩
  · exact (H.functorial c p 0).trans (congrArg (fun f => (operations k).trans f 0) cp)
  · apply tag_inj
    rw [tag_comp, hj, hs, forward_seq, cp, tag_trans]
    rfl
  · apply vanish (XY S S) ((S.dim : ℤ) - (-1 - 0))
    change _ ∨ ((S.dim + S.dim : ℕ) : ℤ) < _
    omega
  · apply vanish (XY S S) ((S.dim : ℤ) - (0 - -1))
    left
    omega
  · intro e
    rw [H.functorial]
    exact diagonal_eq c e _ sj

theorem reduction (line : ProjectiveLineFormula.{u}) :
    Specs.GeoVolumeTwo.MOT01.statement.{u} := by
  refine ⟨multiplication, good, fun k _ =>
    ⟨products k, operations k, formula k, graphFormula k,
      categoryLaws k, completion (categoryLaws k), projective_id _, pointPure k, ?_⟩⟩
  intro S C dim conn c p
  obtain ⟨s,j,hs,hj,ha,hb,h⟩ := curveSplitting C dim c
  refine ⟨s,j,hs,hj,ha,hb,?_⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,
    fun e => h15 (line C dim conn c e)⟩

open SchemeFoundations.RationalEquivalenceByFibres
open SchemeFoundations.CartierAndWeilDivisors (principalWeil principalWeil_apply)
open private principalImage_id_eq_cut from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres

theorem relation_of_orders (C : Variety k) (dim : C.dim = 1) (c : Mor (point k) C)
    [IsIntegral (MotCorr.pair C C)] (u : (MotCorr.pair C C).functionFieldˣ)
    (hu : ∀ x : CyclePoint (MotCorr.pair C C) C.dim,
      let f := seq (structureMor C) c
      Scheme.ord u.val x.val =
        closedCycle C.dim (gr (ident C)).val x - closedCycle C.dim (gr f).val x -
        closedCycle C.dim (fg f).val x) : LineRelation C c := by
  let T := XY C C
  have hd : HasDimension (topologicalKrullDim T.space) ((C.dim : ℤ) + 1) := by
    rw [pure_eq T.pure]
    change HasDimension (((C.dim + C.dim : ℕ)) : WithBot ℕ∞) _
    rw [dim]
    exact ⟨by decide, rfl⟩
  let D := principalWeil T.space (Additive.ofMul u)
  apply AddSubgroup.subset_closure
  refine ⟨T.space, 𝟙 _, inferInstance, inferInstance, hd, D, ⟨u, principalWeil_apply u⟩, ?_⟩
  rw [principalImage_id_eq_cut T.p hd D]
  ext x
  exact (hu x).symm


open SchemeFoundations.ChowIntersectionRing
open private disjoint_irreducible_components_of_domains from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowIntersectionRing

theorem integralConnected (V : Variety k) [ConnectedSpace V.space] : IsIntegral V.space := by
  classical
  let X := V.space
  have (x : X) : IsDomain (X.presheaf.stalk x) := by
    have := SchemeFoundations.ProperIntersectionTorCycle.smoothStalks V.p x
    exact P103.RegularDomain.domain _
      ((IsRegularLocalRing.iff_finrank_cotangentSpace _).mp inferInstance)
  have : IsReduced X := isReduced_of_isReduced_stalk X
  let x : X := Classical.arbitrary X
  let U := irreducibleComponent x
  have hu : U ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x
  have hclosed : IsClosed U := isClosed_of_mem_irreducibleComponents _ hu
  have hop : IsOpen U := by
    rw [← isClosed_compl_iff]
    have he : Uᶜ = ⋃ W ∈ irreducibleComponents X \ {U}, W := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hy
        exact ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y,
          fun h => hy (h ▸ mem_irreducibleComponent)⟩, mem_irreducibleComponent⟩
      · rintro ⟨W, ⟨hw, hn⟩, hy⟩
        exact Set.disjoint_left.mp (disjoint_irreducible_components_of_domains (X := X)
          (i := ⟨W,hw⟩) (j := ⟨U,hu⟩) (fun h => hn (congrArg Subtype.val h))) hy
    rw [he]
    have hfin : (irreducibleComponents X).Finite := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    exact hfin.sdiff.isClosed_biUnion
      fun W hw => isClosed_of_mem_irreducibleComponents _ hw.1
  have he := IsClopen.eq_univ ⟨hclosed,hop⟩ hu.1.nonempty
  have hi := hu.1
  rw [he] at hi
  have : IrreducibleSpace X := (irreducibleSpace_def X).mpr hi
  exact isIntegral_of_irreducibleSpace_of_isReduced X

theorem integralSquare (C : Variety k) [GeometricallyConnected C.p] :
    IsIntegral (MotCorr.pair C C) := by
  have : ConnectedSpace C.space := GeometricallyConnected.connectedSpace_of_subsingleton C.p
  exact integralConnected (XY C C)

open SchemeFoundations.SpecializationCycleTransport
open private closedCycle_apply_at closedCycle_apply_of_not_mem from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationCycleTransport

open scoped Classical in
theorem graph_coeff {C T : Scheme.{u}} [IsIntegral C] [IsNoetherian T]
    (i : C ⟶ T) [IsClosedImmersion i] {r : ℤ} (x : CyclePoint T r) :
    closedCycle r i x = if x.val = i (genericPoint C) then 1 else 0 := by
  classical
  by_cases h : x.val ∈ Set.range i
  · obtain ⟨z,hz⟩ := h
    rw [closedCycle_apply_at r i x z hz, genericPoints_eq_singleton,
      Set.mem_singleton_iff, ← hz, i.isClosedEmbedding.injective.eq_iff]
    split
    · subst z
      rw [Module.length_eq_one]
      rfl
    · rfl
  · rw [closedCycle_apply_of_not_mem r i x h, ite_eq_right (fun e => h ⟨_,e.symm⟩)]


open scoped Classical in
def DiagonalOrders : Prop :=
  ∀ {k : Type u} [Field k] (C : Variety k), C.dim = 1 → GeometricallyConnected C.p →
    ∀ c : Mor (point k) C, Nonempty (Over.mk C.p ≅ projectiveSpace (Spec (.of k)) 1) →
    ∀ [IsIntegral C.space] [IsIntegral (MotCorr.pair C C)],
    ∃ u : (MotCorr.pair C C).functionFieldˣ,
    ∀ x : CyclePoint (MotCorr.pair C C) C.dim,
      let f := seq (structureMor C) c
      let η := genericPoint C.space
      Scheme.ord u.val x.val =
        (if x.val = (gr (ident C)).val η then 1 else 0) -
        (if x.val = (gr f).val η then 1 else 0) -
        (if x.val = (fg f).val η then 1 else 0)

theorem projectiveLine_of_orders (h : DiagonalOrders.{u}) : ProjectiveLineFormula.{u} := by
  intro k _ C dim conn c iso
  have : ConnectedSpace C.space := GeometricallyConnected.connectedSpace_of_subsingleton C.p
  have := integralConnected C
  have := integralSquare C
  obtain ⟨u,hu⟩ := h C dim conn c iso
  refine relation_of_orders C dim c u (fun x => ?_)
  simp only [graph_coeff]
  exact hu x


open SchemeFoundations.ProjectiveLineTwistSectionProducts
open private ord_eq_one_of_maximal_generator germ_isUnit_iff_notMem from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineTwistSectionProducts

section Local
variable {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T]

def LocalEquation (x z : T) (a : T.functionField) : Prop :=
  ∃ (U : T.Opens) (_ : Nonempty U) (h : IsAffineOpen U) (hx : x ∈ U) (r : Γ(T,U)),
    r ≠ 0 ∧ a = T.germToFunctionField U r ∧
    (x = z → (h.primeIdealOf ⟨x,hx⟩).asIdeal = Ideal.span {r}) ∧
    (x ≠ z → r ∉ (h.primeIdealOf ⟨x,hx⟩).asIdeal)

open scoped Classical in
attribute [local instance] specializationOrder in
theorem LocalEquation.order {x z : T} {a : T.functionField} (H : LocalEquation x z a) :
    a ≠ 0 ∧ Scheme.ord a x = if x = z then 1 else 0 := by
  obtain ⟨U,hU,h,hx,r,hr,rfl,hp,hn⟩ := H
  have ne := (map_ne_zero_iff _ (T.germToFunctionField_injective U)).mpr hr
  refine ⟨ne, ?_⟩
  split
  · exact ord_eq_one_of_maximal_generator ⟨x,hx⟩ r hr h (hp ‹_›)
  · by_cases hc : Order.coheight x = 1
    · have := krullDimLE_of_coheight_le hc.le
      rw [Scheme.ord_eq_iff hc ne, ← T.algebraMap_germ_eq_germToFunctionField hx r]
      exact Ring.ordFrac_of_isUnit ((germ_isUnit_iff_notMem h ⟨x,hx⟩ r).mpr (hn ‹_›))
    · exact Scheme.ord_eq_zero_of_coheight_neq_one hc _

open scoped Classical in
theorem ratioOrder {x d l r : T} (u : T.functionFieldˣ)
    {a b e : T.functionField} (ha : LocalEquation x d a)
    (hb : LocalEquation x l b) (he : LocalEquation x r e) (eq : u.val * b * e = a) :
    Scheme.ord u.val x = (if x = d then 1 else 0) - (if x = l then 1 else 0) -
      (if x = r then 1 else 0) := by
  have h := congrArg (fun t => Scheme.ord t x) eq
  rw [Scheme.ord_mul (mul_ne_zero u.ne_zero hb.order.1) he.order.1,
    Scheme.ord_mul u.ne_zero hb.order.1, ha.order.2, hb.order.2, he.order.2] at h
  omega

end Local

def DiagonalEquations : Prop :=
  ∀ {k : Type u} [Field k] (C : Variety k), C.dim = 1 → GeometricallyConnected C.p →
    ∀ c : Mor (point k) C, Nonempty (Over.mk C.p ≅ projectiveSpace (Spec (.of k)) 1) →
    ∀ [IsIntegral C.space] [IsIntegral (MotCorr.pair C C)],
    ∃ u : (MotCorr.pair C C).functionFieldˣ,
    ∀ x : CyclePoint (MotCorr.pair C C) C.dim,
      let f := seq (structureMor C) c
      let η := genericPoint C.space
      ∃ a b e : (MotCorr.pair C C).functionField,
        LocalEquation x.val ((gr (ident C)).val η) a ∧
        LocalEquation x.val ((gr f).val η) b ∧
        LocalEquation x.val ((fg f).val η) e ∧ u.val * b * e = a

theorem ofDiagonalEquations (h : DiagonalEquations.{u}) :
    Specs.GeoVolumeTwo.MOT01.statement.{u} := by
  apply reduction
  apply projectiveLine_of_orders
  intro k _ C d conn c iso i j
  obtain ⟨u,hu⟩ := h C d conn c iso
  refine ⟨u, fun x => ?_⟩
  obtain ⟨a,b,e,ha,hb,he,eq⟩ := hu x
  exact ratioOrder u ha hb he eq


section Charts
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts CoordinateIndices)
open SchemeFoundations.RelativeProjectiveSpace (standardCharts_overlapOpen standardCharts)
open private inclusion_appLE_top from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace

variable {S W V : Scheme.{u}} (A : StandardCharts S 1)
  {i j : Fin 2} {f g : W ⟶ (projectiveSpace S 1).left}

def coordPair (h : ⊤ ≤ f ⁻¹ᵁ A.opens i) (l : Fin 2) : Γ(W,⊤) :=
  f.appLE _ _ h (A.coord i l)

lemma coord_self (h : ⊤ ≤ f ⁻¹ᵁ A.opens i) : coordPair A h i = 1 := by
  rw [coordPair, A.self, map_one]

lemma coord_change (h : ⊤ ≤ f ⁻¹ᵁ A.opens i) (h' : ⊤ ≤ f ⁻¹ᵁ A.opens j) (l : Fin 2) :
    coordPair A h' l * coordPair A h j = coordPair A h l := by
  let U := A.opens i ⊓ A.opens j
  have H : ⊤ ≤ f ⁻¹ᵁ U := le_inf h h'
  have e := congrArg (fun t => f.appLE U ⊤ H t) (A.overlap i j l)
  rw [map_mul, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
    ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
    ← CommRingCat.comp_apply, Scheme.Hom.map_appLE] at e
  exact e

lemma coord_ext (h : ⊤ ≤ f ⁻¹ᵁ A.opens i) (h' : ⊤ ≤ g ⁻¹ᵁ A.opens i)
    (base : f ≫ (projectiveSpace S 1).hom = g ≫ (projectiveSpace S 1).hom)
    (eq : ∀ l, coordPair A h l = coordPair A h' l) : f = g := by
  let U := A.opens i
  obtain ⟨e, he, hc⟩ := A.affineCoordinates i
  have lift (m : W ⟶ (projectiveSpace S 1).left) (hm : ⊤ ≤ m ⁻¹ᵁ U) :
      ∃ a : W ⟶ U.toScheme, a ≫ U.ι = m ∧
        ∀ l : CoordinateIndices i,
        (a ≫ (A.affineIso i).hom ≫ e.hom).appTop (AffineSpace.coord S (ULift.up l)) =
          coordPair A hm l := by
    have r : Set.range m ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x,rfl⟩
      exact hm (Set.mem_univ x)
    let a := IsOpenImmersion.lift U.ι m r
    have ha : a ≫ U.ι = m := IsOpenImmersion.lift_fac _ _ _
    refine ⟨a,ha,fun l => ?_⟩
    have b := Scheme.Hom.appLE_comp_appLE a U.ι U ⊤ ⊤ (by simp) (by simp)
    have t : a.appLE ⊤ ⊤ (by simp) = a.appTop := by
      unfold Scheme.Hom.appTop Scheme.Hom.appLE
      simp
      exact Category.comp_id _
    rw [inclusion_appLE_top,t] at b
    have b' : U.topIso.inv ≫ a.appTop = m.appLE U ⊤ hm := by
      refine b.trans ?_
      congr 1
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, coordPair, ← hc l]
    change _ = m.appLE U ⊤ hm (U.topIso.hom _)
    rw [← b', CommRingCat.comp_apply]
    apply congrArg (fun z => a.appTop z)
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id]
    rfl
  obtain ⟨a,ha,ca⟩ := lift f h
  obtain ⟨b,hb,cb⟩ := lift g h'
  have hab : a = b := by
    apply (cancel_mono ((A.affineIso i).hom ≫ e.hom)).mp
    apply AffineSpace.hom_ext
    · simp only [Category.assoc, he, A.over]
      rw [← Category.assoc, ← Category.assoc b, ha,hb,base]
    · rintro ⟨l⟩
      rw [ca,cb,eq]
  rw [← ha, ← hb, hab]

def bracket {R : Type u} [CommRing R] (a b : Fin 2 → R) := a 0 * b 1 - a 1 * b 0

lemma bracket_zero {R : Type u} [CommRing R] {a b : Fin 2 → R}
    (h : bracket a b = 0) (l m : Fin 2) : a l * b m = a m * b l := by
  have e := sub_eq_zero.mp h
  fin_cases l <;> fin_cases m
  · rfl
  · exact e
  · exact e.symm
  · rfl

/-- The determinant tests equality on arbitrary test schemes, including nonreduced ones. -/
lemma bracket_iff (h : ⊤ ≤ f ⁻¹ᵁ A.opens i) (h' : ⊤ ≤ g ⁻¹ᵁ A.opens j)
    (base : f ≫ (projectiveSpace S 1).hom = g ≫ (projectiveSpace S 1).hom) :
    bracket (coordPair A h) (coordPair A h') = 0 ↔ f = g := by
  constructor
  · intro eq
    have u := bracket_zero eq i j
    rw [coord_self, coord_self, one_mul] at u
    have unit : IsUnit (coordPair A h' i) := ⟨⟨_, coordPair A h j, (mul_comm _ _).trans u.symm, u.symm⟩, rfl⟩
    have hi : ⊤ ≤ g ⁻¹ᵁ A.opens i := by
      have t := W.basicOpen_of_isUnit unit
      rw [coordPair, Scheme.basicOpen_appLE, standardCharts_overlapOpen, top_inf_eq] at t
      exact t.ge.trans (show g ⁻¹ᵁ (A.opens j ⊓ A.opens i) ≤ g ⁻¹ᵁ A.opens i from fun _ hx => hx.2)
    apply coord_ext A h hi base
    intro l
    apply unit.mul_left_inj.mp
    rw [coord_change A h' hi, bracket_zero eq, coord_self, one_mul]
  · rintro rfl
    unfold bracket
    rw [← coord_change A h' h 0, ← coord_change A h' h 1]
    ring

end Charts

section Test
open private inclusion_appLE_top from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
variable {T D : Scheme.{u}} {U : T.Opens} (hU : IsAffineOpen U)
  (i : D ⟶ T) (r : Γ(T,U))

/-- A section cutting out the given immersion on the open, tested by factorization. -/
def Cuts : Prop :=
  ∀ {W : Scheme.{u}} (m : W ⟶ T) (hm : ⊤ ≤ m ⁻¹ᵁ U),
    m.appLE U ⊤ hm r = 0 ↔ ∃ a : W ⟶ D, a ≫ i = m

include hU in
lemma test_quotient (I : Ideal Γ(T,U)) :
    ∃ (m : Spec (.of (Γ(T,U) ⧸ I)) ⟶ T) (hm : ⊤ ≤ m ⁻¹ᵁ U),
      (∀ s, m.appLE U ⊤ hm s = 0 ↔ s ∈ I) ∧
      ∀ x : U, I ≤ (hU.primeIdealOf x).asIdeal → x.val ∈ Set.range m := by
  let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have e : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U := hU.fromSpec_preimage_self.ge
  have a : hU.fromSpec.appLE U ⊤ e = (Scheme.ΓSpecIso _).inv := by
    rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    simp
  let m := Spec.map q ≫ hU.fromSpec
  have H : ⊤ ≤ m ⁻¹ᵁ U := fun x _ => e (Set.mem_univ (Spec.map q x))
  refine ⟨m,H,?_,?_⟩
  · intro s
    have b := Scheme.Hom.appLE_comp_appLE (Spec.map q) hU.fromSpec U ⊤ ⊤ e (by simp)
    have t : (Spec.map q).appLE ⊤ ⊤ (by simp) = (Spec.map q).appTop := by
      unfold Scheme.Hom.appTop Scheme.Hom.appLE
      simp
      all_goals exact Category.comp_id _
    rw [a,t, ← Scheme.ΓSpecIso_inv_naturality] at b
    change (Spec.map q ≫ hU.fromSpec).appLE U ⊤ H s = 0 ↔ _
    rw [← b, CommRingCat.comp_apply, map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1]
    exact Ideal.Quotient.eq_zero_iff_mem
  · intro x hx
    have h : hU.primeIdealOf x ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
        Ideal.mk_ker, PrimeSpectrum.mem_zeroLocus]
      exact hx
    obtain ⟨y,hy⟩ := h
    refine ⟨y,?_⟩
    change hU.fromSpec (PrimeSpectrum.comap (Ideal.Quotient.mk I) y) = _
    rw [hy, hU.fromSpec_primeIdealOf]

lemma Cuts.vanish (hr : Cuts i r) : i.app U r = 0 := by
  let V := i ⁻¹ᵁ U
  have hv : ⊤ ≤ (V.ι ≫ i) ⁻¹ᵁ U := fun x _ => x.property
  have b := Scheme.Hom.appLE_comp_appLE V.ι i U V ⊤ le_rfl (by simp)
  rw [inclusion_appLE_top, ← Scheme.Hom.app_eq_appLE] at b
  have e := (hr _ hv).mpr ⟨V.ι,rfl⟩
  rw [← b, CommRingCat.comp_apply, map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1] at e
  exact e

include hU in
lemma Cuts.kernel (hr : Cuts i r) : RingHom.ker (i.app U).hom = Ideal.span {r} := by
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (hr.vanish i r))
  obtain ⟨m,hm,he,_⟩ := test_quotient hU (Ideal.span {r})
  obtain ⟨a,ha⟩ := (hr m hm).mp ((he r).mpr (Ideal.mem_span_singleton_self _))
  intro s hs
  subst m
  rw [← he]
  have b := Scheme.Hom.appLE_comp_appLE a i U (i ⁻¹ᵁ U) ⊤ le_rfl hm
  rw [← Scheme.Hom.app_eq_appLE] at b
  change i.app U s = 0 at hs
  rw [← b, CommRingCat.comp_apply, hs, map_zero]

include hU in
lemma Cuts.range (hr : Cuts i r) (x : U) (hx : r ∈ (hU.primeIdealOf x).asIdeal) :
    x.val ∈ Set.range i := by
  obtain ⟨m,hm,he,hh⟩ := test_quotient hU (Ideal.span {r})
  obtain ⟨a,ha⟩ := (hr m hm).mp ((he r).mpr (Ideal.mem_span_singleton_self _))
  obtain ⟨y,hy⟩ := hh x ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  exact ⟨a y, by rw [← Scheme.Hom.comp_apply, ha,hy]⟩

include hU in
lemma Cuts.prime [IsIntegral D] (hr : Cuts i r) (x : U) (hx : x.val = i (genericPoint D)) :
    (hU.primeIdealOf x).asIdeal = Ideal.span {r} := by
  rw [← hr.kernel hU i r]
  ext s
  change s ∈ (hU.primeIdealOf x).asIdeal ↔ i.app U s = 0
  rw [← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen,
    ← TopologicalSpace.Opens.not_nonempty_iff_eq_bot]
  have e := (genericPoint_spec D).mem_open_set_iff (i ⁻¹ᵁ T.basicOpen s).isOpen
  rw [Set.univ_inter] at e
  rw [← e]
  change _ ↔ i (genericPoint D) ∉ T.basicOpen s
  rw [← hx, Scheme.mem_basicOpen T s x.val x.property, hU.primeIdealOf_eq_map_closedPoint]
  exact (IsLocalRing.mem_maximalIdeal _)
end Test

section Forms
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
variable {S T D : Scheme.{u}} (A : StandardCharts S 1)
  {i j : Fin 2} {f g : T ⟶ (projectiveSpace S 1).left} {U : T.Opens}

def coords (h : U ≤ f ⁻¹ᵁ A.opens i) (l : Fin 2) : Γ(T,U) :=
  f.appLE _ _ h (A.coord i l)

lemma cuts_bracket (h : U ≤ f ⁻¹ᵁ A.opens i) (h' : U ≤ g ⁻¹ᵁ A.opens j)
    (base : f ≫ (projectiveSpace S 1).hom = g ≫ (projectiveSpace S 1).hom)
    (d : D ⟶ T)
    (H : ∀ {W : Scheme.{u}} (m : W ⟶ T), m ≫ f = m ≫ g ↔ ∃ a : W ⟶ D, a ≫ d = m) :
    Cuts d (bracket (coords A h) (coords A h')) := by
  intro W m hm
  have hf : ⊤ ≤ (m ≫ f) ⁻¹ᵁ A.opens i := fun x hx => h (hm hx)
  have hg : ⊤ ≤ (m ≫ g) ⁻¹ᵁ A.opens j := fun x hx => h' (hm hx)
  rw [← H m, ← bracket_iff A hf hg (by simp only [Category.assoc,base])]
  simp only [bracket, coords, coordPair, map_sub, map_mul, ← CommRingCat.comp_apply,
    Scheme.Hom.appLE_comp_appLE]

variable [IsIntegral T]

def genCoord (h : f (genericPoint T) ∈ A.opens i) (l : Fin 2) : T.functionField :=
  f.stalkMap (genericPoint T)
    ((projectiveSpace S 1).left.presheaf.germ (A.opens i) _ h (A.coord i l))

lemma genCoord_change (h : f (genericPoint T) ∈ A.opens i)
    (h' : f (genericPoint T) ∈ A.opens j) (l : Fin 2) :
    genCoord A h' l * genCoord A h j = genCoord A h l := by
  let P := (projectiveSpace S 1).left
  have e := congrArg (fun t => (projectiveSpace S 1).left.presheaf.germ (A.opens i ⊓ A.opens j)
    (f (genericPoint T)) ⟨h,h'⟩ t) (A.overlap i j l)
  have res {V : P.Opens} (hV : A.opens i ⊓ A.opens j ≤ V) (s : Γ(P,V)) :=
    P.presheaf.germ_res_apply (homOfLE hV) (f (genericPoint T)) ⟨h,h'⟩ s
  rw [map_mul, res inf_le_right (A.coord j l), res inf_le_left (A.coord i j),
    res inf_le_left (A.coord i l)] at e
  unfold genCoord
  rw [← map_mul, e]

lemma genCoord_self (h : f (genericPoint T) ∈ A.opens i) : genCoord A h i = 1 := by
  rw [genCoord,A.self,map_one,map_one]

lemma genCoord_eq [Nonempty U] (h : U ≤ f ⁻¹ᵁ A.opens i)
    (hf : f (genericPoint T) ∈ A.opens i) (l : Fin 2) :
    genCoord A hf l = T.germToFunctionField U (coords A h l) := by
  rw [genCoord, Scheme.Hom.germ_stalkMap_apply, coords, Scheme.Hom.appLE,
    CommRingCat.comp_apply, Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]

lemma genBracket_eq [Nonempty U] (h : U ≤ f ⁻¹ᵁ A.opens i) (h' : U ≤ g ⁻¹ᵁ A.opens j)
    (hf : f (genericPoint T) ∈ A.opens i) (hg : g (genericPoint T) ∈ A.opens j) :
    bracket (genCoord A hf) (genCoord A hg) =
      T.germToFunctionField U (bracket (coords A h) (coords A h')) := by
  simp only [bracket, map_sub, map_mul, genCoord_eq A h hf, genCoord_eq A h' hg]

lemma genBracket_change {i' j' : Fin 2}
    (hf : f (genericPoint T) ∈ A.opens i) (hg : g (genericPoint T) ∈ A.opens j)
    (hf' : f (genericPoint T) ∈ A.opens i') (hg' : g (genericPoint T) ∈ A.opens j') :
    bracket (genCoord A hf) (genCoord A hg) =
      bracket (genCoord A hf') (genCoord A hg') * genCoord A hf i' * genCoord A hg j' := by
  unfold bracket
  rw [← genCoord_change A hf hf' 0, ← genCoord_change A hf hf' 1,
    ← genCoord_change A hg hg' 0, ← genCoord_change A hg hg' 1]
  ring
end Forms

open SchemeFoundations.ChowCycleGroups hiding CyclePoint pointDim
open SchemeFoundations.ProperIntersectionTorCycle
open private pointDim_closedImmersion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private pointDim_lt_of_strictSpecialization from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle

section Square
variable {C : Variety k} [IsIntegral C.space] [IsIntegral (MotCorr.pair C C)]
lemma cutLocal (dim : C.dim = 1) (i : C.space ⟶ MotCorr.pair C C) [IsClosedImmersion i]
    (x : CyclePoint (MotCorr.pair C C) C.dim)
    {U : (MotCorr.pair C C).Opens} [Nonempty U] (hU : IsAffineOpen U) (hx : x.val ∈ U)
    (r : Γ(MotCorr.pair C C,U)) (hr : Cuts i r) :
    LocalEquation x.val (i (genericPoint C.space)) ((MotCorr.pair C C).germToFunctionField U r) := by
  let T := XY C C
  have hd : pointDim (i (genericPoint C.space)) = (C.dim : WithBot ℕ∞) := by
    refine (pointDim_closedImmersion i (genericPoint C.space)).trans ?_
    exact C.pure _ (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)
  have specialization {z : T.space} (hz : z ∈ Set.range i) :
      i (genericPoint C.space) ⤳ z := by
    obtain ⟨y,rfl⟩ := hz
    exact (genericPoint_specializes y).map i.continuous
  refine ⟨U, inferInstance, hU, hx, r, ?_, rfl, hr.prime hU i r ⟨_,hx⟩, ?_⟩
  · intro e
    have hy : genericPoint T.space ∈ U :=
      ((genericPoint_spec T.space).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
    have h := specialization (hr.range hU i r ⟨_,hy⟩ (by rw [e]; exact Ideal.zero_mem _))
    have he := (h.antisymm (genericPoint_specializes _)).eq
    have ht := T.pure (genericPoint T.space) (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)
    rw [he, ht] at hd
    change ((C.dim + C.dim : ℕ) : WithBot ℕ∞) = _ at hd
    have : C.dim + C.dim = C.dim := by exact_mod_cast hd
    omega
  · intro hne hm
    have lt := pointDim_lt_of_strictSpecialization T.p
      (specialization (hr.range hU i r ⟨_,hx⟩ hm)) hne
    have eq : pointDim x.val = (C.dim : WithBot ℕ∞) := by simpa using x.property.2
    exact (ne_of_lt lt) (eq.trans hd.symm)
end Square

open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open SchemeFoundations.RelativeProjectiveSpace (standardCharts)

lemma chartAt {S : Scheme.{u}} (A : StandardCharts S 1) (x : (projectiveSpace S 1).left) :
    ∃ i, x ∈ A.opens i := by
  apply TopologicalSpace.Opens.mem_iSup.mp
  rw [A.cover]
  exact Set.mem_univ _

section Common
variable {C : Variety k} [IsIntegral C.space] [IsIntegral (MotCorr.pair C C)]
  {S : Scheme.{u}} (A : StandardCharts S 1)
  (f g b : MotCorr.pair C C ⟶ (projectiveSpace S 1).left)
  (d l r : C.space ⟶ MotCorr.pair C C)
  [IsClosedImmersion d] [IsClosedImmersion l] [IsClosedImmersion r]

def Equalizes {D T P : Scheme.{u}} (d : D ⟶ T) (f g : T ⟶ P) : Prop :=
  ∀ {W : Scheme.{u}} (m : W ⟶ T), m ≫ f = m ≫ g ↔ ∃ a : W ⟶ D, a ≫ d = m

lemma commonEquations (dim : C.dim = 1)
    (base : f ≫ (projectiveSpace S 1).hom = g ≫ (projectiveSpace S 1).hom)
    (base' : f ≫ (projectiveSpace S 1).hom = b ≫ (projectiveSpace S 1).hom)
    (D : Equalizes d f g) (L : Equalizes l f b) (R : Equalizes r g b)
    {t : Fin 2} (ht : ⊤ ≤ b ⁻¹ᵁ A.opens t)
    (x : CyclePoint (MotCorr.pair C C) C.dim) :
    let η := genericPoint C.space
    let z := genericPoint (MotCorr.pair C C)
    let B := genCoord A (f := b) (i := t) (ht (Set.mem_univ z))
    ∃ (i j : Fin 2) (hi : f z ∈ A.opens i) (hj : g z ∈ A.opens j),
      LocalEquation x.val (d η) (bracket (genCoord A hi) (genCoord A hj)) ∧
      LocalEquation x.val (l η) (bracket (genCoord A hi) B) ∧
      LocalEquation x.val (r η) (bracket (genCoord A hj) B) := by
  intro η z B
  obtain ⟨i,hi⟩ := chartAt A (f x.val)
  obtain ⟨j,hj⟩ := chartAt A (g x.val)
  let O := (f ⁻¹ᵁ A.opens i) ⊓ (g ⁻¹ᵁ A.opens j)
  obtain ⟨_,⟨U,hU,rfl⟩,hx,hu⟩ := (MotCorr.pair C C).isBasis_affineOpens.exists_subset_of_mem_open
    (show x.val ∈ O from ⟨hi,hj⟩) O.isOpen
  have : Nonempty U := ⟨⟨_,hx⟩⟩
  have hz : z ∈ U := ((genericPoint_spec _).mem_open_set_iff U.isOpen).mpr (by simpa using this)
  have hf : U ≤ f ⁻¹ᵁ A.opens i := fun _ h => (hu h).1
  have hg : U ≤ g ⁻¹ᵁ A.opens j := fun _ h => (hu h).2
  have hb : U ≤ b ⁻¹ᵁ A.opens t := le_top.trans ht
  refine ⟨i,j,hf hz,hg hz,?_,?_,?_⟩
  · rw [genBracket_eq A hf hg (hf hz) (hg hz)]
    exact cutLocal dim d x hU hx _ (cuts_bracket A hf hg base d D)
  · unfold B
    rw [genBracket_eq A hf hb (hf hz) (hb hz)]
    exact cutLocal dim l x hU hx _ (cuts_bracket A hf hb base' l L)
  · unfold B
    rw [genBracket_eq A hg hb (hg hz) (hb hz)]
    exact cutLocal dim r x hU hx _ (cuts_bracket A hg hb (base.symm.trans base') r R)

/-- Changing either chart scales the determinant and its corresponding point form equally. -/
lemma commonRatio (dim : C.dim = 1)
    (base : f ≫ (projectiveSpace S 1).hom = g ≫ (projectiveSpace S 1).hom)
    (base' : f ≫ (projectiveSpace S 1).hom = b ≫ (projectiveSpace S 1).hom)
    (D : Equalizes d f g) (L : Equalizes l f b) (R : Equalizes r g b)
    {t : Fin 2} (ht : ⊤ ≤ b ⁻¹ᵁ A.opens t) :
    ∃ u : (MotCorr.pair C C).functionFieldˣ,
    ∀ x : CyclePoint (MotCorr.pair C C) C.dim,
      let η := genericPoint C.space
      ∃ a v w : (MotCorr.pair C C).functionField,
        LocalEquation x.val (d η) a ∧ LocalEquation x.val (l η) v ∧
        LocalEquation x.val (r η) w ∧ u.val * v * w = a := by
  have H := commonEquations A f g b d l r dim base base' D L R ht
  by_cases ne : Nonempty (CyclePoint (MotCorr.pair C C) C.dim)
  · obtain ⟨i,j,hi,hj,ha,hv,hw⟩ := H ne.some
    let z := genericPoint (MotCorr.pair C C)
    have hb : b z ∈ A.opens t := ht (Set.mem_univ z)
    let a := bracket (genCoord A hi) (genCoord A hj)
    let v := bracket (genCoord A hi) (genCoord A hb)
    let w := bracket (genCoord A hj) (genCoord A hb)
    have h : v * w ≠ 0 := mul_ne_zero hv.order.1 hw.order.1
    let u := Units.mk0 (a / (v * w)) (div_ne_zero ha.order.1 h)
    have eq : u.val * (v * w) = a := div_mul_cancel₀ _ h
    refine ⟨u,fun x => ?_⟩
    obtain ⟨p,q,hp,hq,ha',hv',hw'⟩ := H x
    refine ⟨_,_,_,ha',hv',hw',?_⟩
    rw [genBracket_change A hp hb hi hb, genBracket_change A hq hb hj hb,
      genBracket_change A hp hq hi hj, genCoord_self A hb, mul_one,mul_one]
    change u.val * (v * _) * (w * _) = a * _ * _
    rw [← eq]
    ring
  · exact ⟨1,fun x => (ne ⟨x⟩).elim⟩
end Common
section GraphEquations
variable {C : Variety k} {P : Scheme.{u}} (e : C.space ⟶ P) [Mono e]

lemma transposeEqualizer (a : Mor C C) :
    Equalizes (gr a).val (pullback.fst C.p C.p ≫ e)
      (pullback.snd C.p C.p ≫ a.val ≫ e) := by
  intro W m
  constructor
  · intro h
    refine ⟨m ≫ pullback.snd C.p C.p, ?_⟩
    apply pullback.hom_ext
    · apply (cancel_mono e).mp
      simpa only [Category.assoc, gr, graph, pullback.lift_fst_assoc] using h.symm
    · simp [gr,graph]
  · rintro ⟨w,rfl⟩
    simp [gr,graph]

lemma forwardEqualizer (a : Mor C C) :
    Equalizes (fg a).val (pullback.snd C.p C.p ≫ e)
      (pullback.fst C.p C.p ≫ a.val ≫ e) := by
  intro W m
  constructor
  · intro h
    refine ⟨m ≫ pullback.fst C.p C.p, ?_⟩
    apply pullback.hom_ext
    · simp [fg,forward]
    · apply (cancel_mono e).mp
      simpa only [Category.assoc, fg, forward, pullback.lift_snd_assoc] using h.symm
  · rintro ⟨w,rfl⟩
    simp [fg,forward]
end GraphEquations

theorem diagonalEquations : DiagonalEquations.{u} := by
  intro k _ C dim _ c iso _ _
  obtain ⟨E⟩ := iso
  let S := Spec (.of k)
  let P := projectiveSpace S 1
  let e : C.space ⟶ P.left := E.hom.left
  have he : e ≫ P.hom = C.p := Over.w E.hom
  have : IsIso e := by
    change IsIso ((Over.forget S).map E.hom)
    infer_instance
  let a := seq (structureMor C) c
  let f := pullback.fst C.p C.p ≫ e
  let g := pullback.snd C.p C.p ≫ e
  let b := pullback.fst C.p C.p ≫ a.val ≫ e
  have hb : b = pullback.snd C.p C.p ≫ a.val ≫ e := by
    change pullback.fst C.p C.p ≫ (C.p ≫ c.val) ≫ e =
      pullback.snd C.p C.p ≫ (C.p ≫ c.val) ≫ e
    rw [Category.assoc, pullback.condition_assoc]
  obtain ⟨A⟩ := standardCharts S 1
  obtain ⟨t,ht⟩ := chartAt A ((c.val ≫ e) (Classical.arbitrary S))
  have ht' : ⊤ ≤ b ⁻¹ᵁ A.opens t := by
    intro x _
    change (c.val ≫ e) (C.p (pullback.fst C.p C.p x)) ∈ A.opens t
    rwa [Subsingleton.elim (C.p (pullback.fst C.p C.p x)) (Classical.arbitrary S)]
  refine commonRatio A f g b (gr (ident C)).val (gr a).val (fg a).val
    dim ?_ ?_ ?_ ?_ (forwardEqualizer e a) ht'
  · unfold f g
    rw [Category.assoc, Category.assoc, he, pullback.condition]
  · unfold f b
    rw [Category.assoc, Category.assoc, Category.assoc, he, a.property]
  · intro W m
    simpa only [ident,Category.id_comp,f,g] using transposeEqualizer e (ident C) m
  · rw [hb]
    exact transposeEqualizer e a

theorem correspondences : Specs.GeoVolumeTwo.MOT01.statement.{u} :=
  ofDiagonalEquations diagonalEquations

end GeoVolumeTwo.MOT01
