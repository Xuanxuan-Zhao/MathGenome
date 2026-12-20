import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.ExteriorCalculus
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.LieBracket
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import Mathlib.Topology.Algebra.Group.Basic

/-! Principal right bundles and their connections in the intrinsic smooth atlases. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace Specs.Geo0702.Core.Principal

open Set
open _root_.SmoothManifolds (ModelKind exists_product_smoothManifold
  exists_openSubset_smoothManifold differential differential_pair manifoldContDiff_comp manifoldContDiff_id)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.LieBracketData
open _root_.SmoothManifolds.LieBrackets (constant_smooth left_translation_smooth)
open scoped BigOperators

universe u
variable {M N P Q G F : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace G] [Group G]

/-- The action is written on the right, in the displayed order of multiplication. -/
structure RightAction (G P : Type u) [Group G] where
  act : P → G → P
  act_one : ∀ p, act p 1 = p
  act_mul : ∀ p g h, act (act p g) h = act p (g * h)

/-- A local equivariant homeomorphism over the entire open set in the base. -/
structure PrincipalChart (π : P → M) (A : RightAction G P) where
  baseSet : Set M
  isOpen_baseSet : IsOpen baseSet
  trivialization : (π ⁻¹' baseSet) ≃ₜ (baseSet × G)
  over_base : ∀ p : π ⁻¹' baseSet, (trivialization p).1.val = π p.val
  equivariant : ∀ (p : π ⁻¹' baseSet) (g : G) (h : π (A.act p.val g) ∈ baseSet),
    (trivialization ⟨A.act p.val g, h⟩).2 = (trivialization p).2 * g

structure PrincipalBundle (G M P : Type u) [Group G] [TopologicalSpace G]
    [TopologicalSpace M] [TopologicalSpace P] where
  group_topology : IsTopologicalGroup G
  proj : P → M
  continuous_proj : Continuous proj
  action : RightAction G P
  continuous_action : Continuous (fun z : P × G => action.act z.1 z.2)
  proj_act : ∀ p g, proj (action.act p g) = proj p
  charts : Set (PrincipalChart proj action)
  covers : ∀ x : M, ∃ c ∈ charts, x ∈ c.baseSet

variable (B : PrincipalBundle G M P)

/-- The chart section is the inverse chart at the identity of the group. -/
def PrincipalChart.section {π : P → M} {A : RightAction G P}
    (c : PrincipalChart π A) (x : c.baseSet) : P :=
  (c.trivialization.symm (x, 1)).val

theorem PrincipalChart.section_proj {π : P → M} {A : RightAction G P}
    (c : PrincipalChart π A) (x : c.baseSet) : π (c.section x) = x.val := by
  simpa [PrincipalChart.section] using
    (c.over_base (c.trivialization.symm (x, 1))).symm

/-- With s_j = s_i g_ij, g_ij is the i-coordinate of s_j. -/
def PrincipalChart.transition {π : P → M} {A : RightAction G P}
    (i j : PrincipalChart π A) (x : ↥(i.baseSet ∩ j.baseSet)) : G :=
  (i.trivialization ⟨j.section ⟨x.val, x.property.2⟩, by
    change π (j.section _) ∈ i.baseSet
    rw [j.section_proj]
    exact x.property.1⟩).2

def sectionTransitionType : Prop :=
  ∀ {M P G : Type u} [TopologicalSpace M] [TopologicalSpace P]
    [TopologicalSpace G] [Group G] (B : PrincipalBundle G M P) (i j : PrincipalChart B.proj B.action) (x : ↥(i.baseSet ∩ j.baseSet)),
    j.section ⟨x.val, x.property.2⟩ =
      B.action.act (i.section ⟨x.val, x.property.1⟩) (i.transition j x)

def transitionCocycleType : Prop :=
  ∀ {M P G : Type u} [TopologicalSpace M] [TopologicalSpace P]
    [TopologicalSpace G] [Group G] (B : PrincipalBundle G M P) (i j k : PrincipalChart B.proj B.action) (x : M)
    (hi : x ∈ i.baseSet) (hj : x ∈ j.baseSet) (hk : x ∈ k.baseSet),
    i.transition j ⟨x, hi, hj⟩ * j.transition k ⟨x, hj, hk⟩ =
      i.transition k ⟨x, hi, hk⟩

structure PrincipalSection where
  toFun : M → P
  right_inv : ∀ x, B.proj (toFun x) = x
  continuous_toFun : Continuous toFun

/-- Equivariant isomorphisms over the identity on the base. -/
structure PrincipalIso (C : PrincipalBundle G M Q) where
  toHomeomorph : P ≃ₜ Q
  over_base : ∀ p, C.proj (toHomeomorph p) = B.proj p
  equivariant : ∀ p g, toHomeomorph (B.action.act p g) = C.action.act (toHomeomorph p) g

/-- Actual fibre product, with its subspace topology from N × P. -/
abbrev PullbackTotal (f : N → M) := {z : N × P // f z.1 = B.proj z.2}

def pullbackAction (f : N → M) : RightAction G (PullbackTotal B f) where
  act z g := ⟨(z.val.1, B.action.act z.val.2 g), z.property.trans (B.proj_act _ _).symm⟩
  act_one _z := Subtype.ext (Prod.ext rfl (B.action.act_one _))
  act_mul _z _g _h := Subtype.ext (Prod.ext rfl (B.action.act_mul _ _ _))

def pullbackChart (f : N → M) (hf : Continuous f)
    (c : PrincipalChart B.proj B.action) :
    PrincipalChart (P := PullbackTotal B f) (fun z => z.val.1)
      (pullbackAction B f) where
  baseSet := f ⁻¹' c.baseSet
  isOpen_baseSet := c.isOpen_baseSet.preimage hf
  trivialization := by
    let oldPoint : {z : PullbackTotal B f // z.val.1 ∈ f ⁻¹' c.baseSet} →
        B.proj ⁻¹' c.baseSet :=
      fun z => ⟨z.val.val.2, by
        change B.proj z.val.val.2 ∈ c.baseSet
        rw [← z.val.property]
        exact z.property⟩
    let invPoint : (f ⁻¹' c.baseSet) × G → B.proj ⁻¹' c.baseSet :=
      fun z => c.trivialization.symm (⟨f z.1.val, z.1.property⟩, z.2)
    have hInv (z : (f ⁻¹' c.baseSet) × G) : f z.1.val = B.proj (invPoint z).val := by
      simpa [invPoint] using c.over_base (invPoint z)
    refine
      { toFun := fun z => (⟨z.val.val.1, z.property⟩, (c.trivialization (oldPoint z)).2)
        invFun := fun z => ⟨⟨(z.1.val, (invPoint z).val), hInv z⟩, z.1.property⟩
        left_inv := ?_
        right_inv := ?_
        continuous_toFun := ?_
        continuous_invFun := ?_ }
    · intro z
      have hx := c.over_base (oldPoint z)
      have he : (⟨f z.val.val.1, z.property⟩ : c.baseSet) =
          (c.trivialization (oldPoint z)).1 :=
        Subtype.ext (z.val.property.trans hx.symm)
      apply Subtype.ext
      apply Subtype.ext
      change (z.val.val.1, (c.trivialization.symm
        (⟨f z.val.val.1, z.property⟩, (c.trivialization (oldPoint z)).2)).val) = z.val.val
      rw [he, Prod.eta, c.trivialization.symm_apply_apply]
    · intro z
      change (z.1, (c.trivialization (invPoint z)).2) = z
      simp [invPoint]
    · have ho : Continuous oldPoint :=
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      exact ((continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
        (continuous_snd.comp (c.trivialization.continuous.comp ho))
    · have hi : Continuous invPoint := c.trivialization.symm.continuous.comp
        (((hf.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
          continuous_snd)
      exact (((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp hi)).subtype_mk _).subtype_mk _
  over_base := by intros; rfl
  equivariant := by
    intro p g h
    exact c.equivariant ⟨p.val.val.2, by
      change B.proj p.val.val.2 ∈ c.baseSet
      rw [← p.val.property]
      exact p.property⟩ g
      (by rw [B.proj_act, ← p.val.property]; exact h)

def pullback (f : N → M) (hf : Continuous f) :
    PrincipalBundle G N (PullbackTotal B f) where
  group_topology := B.group_topology
  proj z := z.val.1
  continuous_proj := continuous_fst.comp continuous_subtype_val
  action := pullbackAction B f
  continuous_action := by
    let π₁ : PullbackTotal B f × G → N × P := fun z => z.1.val
    have hπ₁ : Continuous π₁ := continuous_subtype_val.comp continuous_fst
    exact ((continuous_fst.comp hπ₁).prodMk
      (B.continuous_action.comp ((continuous_snd.comp hπ₁).prodMk continuous_snd))).subtype_mk _
  proj_act := by intros; rfl
  charts := pullbackChart B f hf '' B.charts
  covers := by
    intro x
    obtain ⟨c, hc, hx⟩ := B.covers (f x)
    exact ⟨pullbackChart B f hf c, ⟨c, hc, rfl⟩, hx⟩

/-- The orbit relation for (p,v)·g = (pg, ρ(g⁻¹)v). -/
def associatedSetoid (ρ : G →* Equiv.Perm F) : Setoid (P × F) where
  r x y := ∃ g : G, y.1 = B.action.act x.1 g ∧ y.2 = ρ g⁻¹ x.2
  iseqv := by
    refine ⟨fun x => ⟨1, (B.action.act_one x.1).symm, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨g, hg, hv⟩
      refine ⟨g⁻¹, ?_, ?_⟩
      · rw [hg, B.action.act_mul, mul_inv_cancel, B.action.act_one]
      · rw [hv, ← Equiv.Perm.mul_apply, ← map_mul, inv_inv, mul_inv_cancel, map_one]
        rfl
    · rintro x y z ⟨g, hg, hv⟩ ⟨h, hh, hw⟩
      refine ⟨g * h, ?_, ?_⟩
      · rw [hh, hg, B.action.act_mul]
      · rw [hw, hv, mul_inv_rev, map_mul, Equiv.Perm.mul_apply]

abbrev AssociatedTotal (ρ : G →* Equiv.Perm F) := Quotient (associatedSetoid B ρ)

def associatedMk (ρ : G →* Equiv.Perm F) (p : P) (v : F) : AssociatedTotal B ρ :=
  Quotient.mk _ (p, v)

def associatedProj (ρ : G →* Equiv.Perm F) : AssociatedTotal B ρ → M :=
  Quotient.lift (fun z : P × F => B.proj z.1) (by
    rintro x y ⟨g, hg, _⟩
    rw [hg, B.proj_act])

def associatedRelationType : Prop :=
  ∀ {M P G F : Type u} [TopologicalSpace M] [TopologicalSpace P]
    [TopologicalSpace G] [Group G] (B : PrincipalBundle G M P) (ρ : G →* Equiv.Perm F) (p : P) (g : G) (v : F),
    associatedMk B ρ (B.action.act p g) v = associatedMk B ρ p (ρ g v)

/-- Continuous left actions, with the representation laws supplied by the homomorphism. -/
structure ContinuousRepresentation (G F : Type u) [Group G]
    [TopologicalSpace G] [TopologicalSpace F] where
  rep : G →* Equiv.Perm F
  continuous_apply : Continuous (fun z : G × F => rep z.1 z.2)

theorem continuous_associatedProj [TopologicalSpace F] (ρ : G →* Equiv.Perm F) :
    Continuous (associatedProj B ρ) :=
  (B.continuous_proj.comp continuous_fst).quotient_lift _

/-- In the chart c, the associated-bundle coordinate of [p,v] is ρ(g_c(p))v. -/
def associatedChart [TopologicalSpace F] (R : ContinuousRepresentation G F)
    (c : PrincipalChart B.proj B.action) :
    (associatedProj B R.rep ⁻¹' c.baseSet) ≃ₜ (c.baseSet × F) := by
  let α := associatedSetoid B R.rep
  let U := associatedProj B R.rep ⁻¹' c.baseSet
  let q : P × F → AssociatedTotal B R.rep := Quotient.mk α
  let e := U.restrictPreimage q
  let φ : q ⁻¹' U → c.baseSet × F := fun z =>
    let t := c.trivialization ⟨z.val.1, z.property⟩
    (t.1, R.rep t.2 z.val.2)
  let ψ : c.baseSet × F → U := fun z =>
    ⟨q (c.section z.1, z.2), by
      change B.proj (c.section z.1) ∈ c.baseSet
      rw [c.section_proj]
      exact z.1.property⟩
  have hq : Topology.IsQuotientMap e :=
    (isQuotientMap_quotient_mk' (s := α)).restrictPreimage_isOpen
      (c.isOpen_baseSet.preimage (continuous_associatedProj B R.rep))
  have hφ : Continuous φ := by
    let t : q ⁻¹' U → c.baseSet × G := fun z => c.trivialization ⟨z.val.1, z.property⟩
    have ht : Continuous t := c.trivialization.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    exact (continuous_fst.comp ht).prodMk (R.continuous_apply.comp
      ((continuous_snd.comp ht).prodMk (continuous_snd.comp continuous_subtype_val)))
  have hinv {x y : q ⁻¹' U} (h : e x = e y) : φ x = φ y := by
    obtain ⟨g, hp, hv⟩ := Quotient.exact (congrArg Subtype.val h)
    apply Prod.ext
    · exact Subtype.ext ((c.over_base ⟨x.val.1, x.property⟩).trans
        ((show B.proj x.val.1 = B.proj y.val.1 by rw [hp, B.proj_act]).trans
          (c.over_base ⟨y.val.1, y.property⟩).symm))
    · let px : B.proj ⁻¹' c.baseSet := ⟨x.val.1, x.property⟩
      have hm : B.proj (B.action.act px.val g) ∈ c.baseSet := by
        rw [B.proj_act]
        exact px.property
      have he : (⟨y.val.1, y.property⟩ : B.proj ⁻¹' c.baseSet) =
          ⟨B.action.act px.val g, hm⟩ := Subtype.ext hp
      have hc : (c.trivialization ⟨y.val.1, y.property⟩).2 =
          (c.trivialization px).2 * g :=
        (congrArg (fun z => (c.trivialization z).2) he).trans (c.equivariant px g hm)
      change R.rep (c.trivialization px).2 x.val.2 =
        R.rep (c.trivialization ⟨y.val.1, y.property⟩).2 y.val.2
      rw [hc, hv, ← Equiv.Perm.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
  let χ : U → c.baseSet × F := fun z => φ (Classical.choose (hq.surjective z))
  have hχ (z : q ⁻¹' U) : χ (e z) = φ z :=
    hinv (Classical.choose_spec (hq.surjective (e z)))
  refine { toFun := χ, invFun := ψ, left_inv := ?_, right_inv := ?_,
           continuous_toFun := ?_, continuous_invFun := ?_ }
  · intro z
    obtain ⟨x, rfl⟩ := hq.surjective z
    rw [hχ]
    let p : B.proj ⁻¹' c.baseSet := ⟨x.val.1, x.property⟩
    let g := (c.trivialization p).2
    let s : B.proj ⁻¹' c.baseSet := c.trivialization.symm ((c.trivialization p).1, 1)
    have hm : B.proj (B.action.act s.val g) ∈ c.baseSet := by
      rw [B.proj_act]; exact s.property
    have hsp : B.action.act s.val g = p.val := by
      have hs : c.trivialization s = ((c.trivialization p).1, 1) :=
        c.trivialization.apply_symm_apply _
      apply congrArg Subtype.val
        (c.trivialization.injective (a₁ := ⟨B.action.act s.val g, hm⟩) (a₂ := p) ?_)
      apply Prod.ext
      · apply Subtype.ext
        rw [c.over_base, B.proj_act, ← c.over_base s, hs]
      · rw [c.equivariant s g hm, hs, one_mul]
    apply Subtype.ext
    apply Quotient.sound
    refine ⟨g, hsp.symm, ?_⟩
    change x.val.2 = R.rep g⁻¹ (R.rep g x.val.2)
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  · intro z
    let x : q ⁻¹' U := ⟨(c.section z.1, z.2), (ψ z).property⟩
    change χ (e x) = z
    rw [hχ]
    change ((c.trivialization (c.trivialization.symm (z.1, 1))).1,
      R.rep (c.trivialization (c.trivialization.symm (z.1, 1))).2 z.2) = z
    simp
  · exact hq.continuous_iff.mpr (by convert hφ using 1; exact funext hχ)
  · have hs : Continuous (fun z : c.baseSet × F => c.section z.1) :=
      continuous_subtype_val.comp (c.trivialization.symm.continuous.comp
        (continuous_fst.prodMk continuous_const))
    exact (continuous_quotient_mk'.comp (hs.prodMk continuous_snd)).subtype_mk _

/-- The product atlas is the maximal extension of the products of the given charts. -/
structure PrincipalProduct {n m : ℕ} {a b c : ModelKind}
    (S : SmoothManifold n a M) (T : SmoothManifold m b N) where
  coordinates : ProductCoordinates n a m b c
  manifold : SmoothManifold (n + m) c (M × N)
  atlas_eq : manifold.smoothStructure.val =
    maximalExtension (⊤ : ℕ∞) (productAtlas coordinates S.smoothStructure.val T.smoothStructure.val)

def principalProduct {n m : ℕ} {a b c : ModelKind} (S : SmoothManifold n a M)
    (T : SmoothManifold m b N) (C : ProductCoordinates n a m b c) :
    PrincipalProduct (c := c) S T :=
  let H := exists_product_smoothManifold S T C
  ⟨C, H.choose, H.choose_spec.2⟩

def openManifold {n : ℕ} {a : ModelKind} (S : SmoothManifold n a M)
    (U : Set M) (hU : IsOpen U) : SmoothManifold n a U :=
  (exists_openSubset_smoothManifold S U hU).choose

variable {n d : ℕ} {a : ModelKind} {S : SmoothManifold n a M}
  {L : SmoothManifold d .euclidean G}

/-- Smooth principal bundles use the specified maximal atlases on base and total space. -/
structure SmoothPrincipalBundle (S : SmoothManifold n a M)
    (L : SmoothManifold d .euclidean G) (H : LieGroupStructure L) (P : Type u)
    [TopologicalSpace P] extends PrincipalBundle G M P where
  totalManifold : SmoothManifold (n + d) (productKind n a d .euclidean) P
  smooth_proj : IsSmoothMap totalManifold S proj
  actionProduct : PrincipalProduct
    (c := productKind (n + d) (productKind n a d .euclidean) d .euclidean) totalManifold L
  smooth_action : IsSmoothMap actionProduct.manifold totalManifold
    (fun z => action.act z.1 z.2)
  smooth_charts : ∀ c ∈ charts,
    let base := openManifold S c.baseSet c.isOpen_baseSet
    let total := openManifold totalManifold (proj ⁻¹' c.baseSet)
      (c.isOpen_baseSet.preimage continuous_proj)
    ∃ prod : PrincipalProduct (c := productKind n a d .euclidean) base L,
      IsSmoothMap total prod.manifold c.trivialization ∧
        IsSmoothMap prod.manifold total c.trivialization.symm

variable {H : LieGroupStructure L} (D : SmoothPrincipalBundle S L H P)

structure SmoothPrincipalSection extends PrincipalSection D.toPrincipalBundle where
  smooth_toFun : IsSmoothMap S D.totalManifold toFun

structure SmoothPrincipalIso (E : SmoothPrincipalBundle S L H Q)
    extends PrincipalIso D.toPrincipalBundle E.toPrincipalBundle where
  smooth_toFun : IsSmoothMap D.totalManifold E.totalManifold toHomeomorph
  smooth_invFun : IsSmoothMap E.totalManifold D.totalManifold toHomeomorph.symm

structure SmoothRepresentation [TopologicalSpace F] {r : ℕ} {b : ModelKind}
    (L : SmoothManifold d .euclidean G) (T : SmoothManifold r b F)
    extends ContinuousRepresentation G F where
  product : PrincipalProduct (c := productKind d .euclidean r b) L T
  smooth_apply : IsSmoothMap product.manifold T (fun z => rep z.1 z.2)

/-- Restriction of scalars to the underlying action of a linear representation. -/
def linearRepresentationAction {𝕜 : Type u} [Semiring 𝕜] [AddCommMonoid F] [Module 𝕜 F]
    (ρ : G →* (F ≃ₗ[𝕜] F)) : G →* Equiv.Perm F where
  toFun g := (ρ g).toEquiv
  map_one' := by ext x; change ρ 1 x = x; rw [map_one]; rfl
  map_mul' g h := by
    ext x
    change ρ (g * h) x = ρ g (ρ h x)
    rw [map_mul, LinearEquiv.mul_apply]

/-- The smooth pullback carries the particular charts obtained from the
topological fibre product by pulling the original charts back. -/
structure SmoothPrincipalPullback {m : ℕ} {b : ModelKind}
    (T : SmoothManifold m b N) (f : N → M) (hf : Continuous f) where
  smooth_baseMap : IsSmoothMap T S f
  bundle : SmoothPrincipalBundle T L H (PullbackTotal D.toPrincipalBundle f)
  underlying : bundle.toPrincipalBundle = pullback D.toPrincipalBundle f hf
  smooth_totalMap : IsSmoothMap bundle.totalManifold D.totalManifold (fun z => z.val.2)

/-- Smooth structure on the associated quotient in the induced fibre charts. -/
structure SmoothAssociatedBundle {r : ℕ} [TopologicalSpace F]
    {T : SmoothManifold r .euclidean F} (R : SmoothRepresentation L T) where
  totalManifold : SmoothManifold (n + r) (productKind n a r .euclidean)
    (AssociatedTotal D.toPrincipalBundle R.rep)
  smooth_proj : IsSmoothMap totalManifold S (associatedProj D.toPrincipalBundle R.rep)
  smooth_charts : ∀ c ∈ D.charts,
    let base := openManifold S c.baseSet c.isOpen_baseSet
    let total := openManifold totalManifold (associatedProj D.toPrincipalBundle R.rep ⁻¹' c.baseSet)
      (c.isOpen_baseSet.preimage (continuous_associatedProj D.toPrincipalBundle R.rep))
    let e := associatedChart D.toPrincipalBundle R.toContinuousRepresentation c
    ∃ prod : PrincipalProduct (c := productKind n a r .euclidean) base T,
      IsSmoothMap total prod.manifold e ∧ IsSmoothMap prod.manifold total e.symm

/-- The identity tangent space, with the bracket of left-invariant extensions. -/
abbrev PrincipalLieAlgebra (L : SmoothManifold d .euclidean G) := TangentSpace L (1 : G)

def principalLieBracket (H : LieGroupStructure L) :
    PrincipalLieAlgebra L → PrincipalLieAlgebra L → PrincipalLieAlgebra L :=
  let T := (Specs.Geo0702.Euler.ExteriorCalculus.cotangentValue L).tangent
  let e := (SmoothManifolds.LieBrackets.leftInvariant_correspondence L T H).choose
  let b := (SmoothManifolds.LieBrackets.bracket_exists L T).exists.choose
  fun v w => (b (e v).val (e w).val).val 1

def principalLieCoordinates (L : SmoothManifold d .euclidean G) :
    PrincipalLieAlgebra L ≃ₗ[ℝ] Euclidean d := by
  let h := L.smoothStructure.property.1.1 (1 : G)
  exact (Specs.Geo0702.Euler.ExteriorCalculus.cotangentValue L).tangent.fiberCoordinates.equiv
    h.choose h.choose_spec.1 1 h.choose_spec.2

private theorem smooth_pair {l m k : ℕ} {b c e f : ModelKind}
    {R : SmoothManifold l b Q} {S₀ : SmoothManifold m c M} {T₀ : SmoothManifold k e N}
    (Z : PrincipalProduct (c := f) S₀ T₀)
    (g : Q → M) (h : Q → N) (hg : IsSmoothMap R S₀ g) (hh : IsSmoothMap R T₀ h) :
    IsSmoothMap R Z.manifold (fun q => (g q, h q)) :=
  (differential_pair S₀ T₀ R Z.coordinates Z.manifold Z.atlas_eq g h hg hh).1

private theorem smooth_rightTranslation (H : LieGroupStructure L) (g : G) :
    IsSmoothMap L L (fun x => x * g) :=
  let Z : PrincipalProduct (c := .euclidean) L L :=
    ⟨H.productCoordinates, H.productManifold, H.productAtlas⟩
  manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ Z.manifold.smoothStructure.property.1.1
    (fun x => (x, g)) (fun z => z.1 * z.2)
    (smooth_pair Z id (fun _ => g)
      (manifoldContDiff_id (⊤ : ℕ∞) _ L.smoothStructure.property.1)
      (constant_smooth L g)) H.multiplication_smooth

private theorem smooth_conjugation (H : LieGroupStructure L) (g : G) :
    IsSmoothMap L L (fun x => g * x * g⁻¹) :=
  manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ L.smoothStructure.property.1.1
    (fun x => g * x) (fun x => x * g⁻¹) (left_translation_smooth H g)
    (smooth_rightTranslation H g⁻¹)

private def castTangent {m : ℕ} {b : ModelKind} {T : SmoothManifold m b Q}
    {x y : Q} (h : x = y) : TangentSpace T x →ₗ[ℝ] TangentSpace T y := h ▸ LinearMap.id

/-- The differential of inner conjugation at the identity. -/
def principalAdjoint (H : LieGroupStructure L) (g : G) :
    PrincipalLieAlgebra L →ₗ[ℝ] PrincipalLieAlgebra L :=
  (castTangent (T := L) (by simp : g * (1 : G) * g⁻¹ = 1)).comp
    (differential L L (fun x => g * x * g⁻¹) (smooth_conjugation H g) 1)

private theorem smooth_orbit (p : P) :
    IsSmoothMap L D.totalManifold (fun g => D.action.act p g) :=
  manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ D.actionProduct.manifold.smoothStructure.property.1.1
    (fun g => (p, g)) (fun z => D.action.act z.1 z.2)
    (smooth_pair D.actionProduct (fun _ => p) id (constant_smooth L p)
      (manifoldContDiff_id (⊤ : ℕ∞) _ L.smoothStructure.property.1)) D.smooth_action

private theorem smooth_rightAction (g : G) :
    IsSmoothMap D.totalManifold D.totalManifold (fun p => D.action.act p g) :=
  manifoldContDiff_comp (⊤ : ℕ∞) _ _ _ D.actionProduct.manifold.smoothStructure.property.1.1
    (fun p => (p, g)) (fun z => D.action.act z.1 z.2)
    (smooth_pair D.actionProduct id (fun _ => g)
      (manifoldContDiff_id (⊤ : ℕ∞) _ D.totalManifold.smoothStructure.property.1)
      (constant_smooth D.totalManifold g)) D.smooth_action

/-- Fundamental vector at p, obtained by differentiating g ↦ pg at 1. -/
def principalFundamental (p : P) :
    PrincipalLieAlgebra L →ₗ[ℝ] TangentSpace D.totalManifold p :=
  (castTangent (T := D.totalManifold) (D.action.act_one p)).comp
    (differential L D.totalManifold (fun g => D.action.act p g) (smooth_orbit D p) 1)

def principalRightDifferential (g : G) (p : P) :
    TangentSpace D.totalManifold p →ₗ[ℝ] TangentSpace D.totalManifold (D.action.act p g) :=
  differential D.totalManifold D.totalManifold (fun q => D.action.act q g)
    (smooth_rightAction D g) p

open _root_.Specs.Geo0702.Euler.ExteriorCalculus (smoothFormValue exteriorDerivativeValue wedgeValue)

/-- A smooth T₁G-valued form expressed in a fixed linear coordinate system on T₁G. -/
abbrev PrincipalForm (k : ℕ) := Fin d → smoothFormValue D.totalManifold k

def principalFormEval {k : ℕ} (ω : PrincipalForm D k) (p : P)
    (v : Fin k → TangentSpace D.totalManifold p) : PrincipalLieAlgebra L :=
  (principalLieCoordinates L).symm
    (fun i => _root_.SmoothManifolds.ExteriorData.evaluate (TangentSpace D.totalManifold p) k
      ((ω i).val p) v)

structure PrincipalConnection where
  form : PrincipalForm D 1
  reproduces : ∀ p ξ, principalFormEval D form p (fun _ => principalFundamental D p ξ) = ξ
  equivariant : ∀ p g v,
    principalFormEval D form (D.action.act p g) (fun _ => principalRightDifferential D g p v) =
      principalAdjoint H g⁻¹ (principalFormEval D form p (fun _ => v))

/-- A degree-one form viewed as a linear map on each tangent space. -/
def principalOneForm (ω : PrincipalForm D 1) (p : P) :
    TangentSpace D.totalManifold p →ₗ[ℝ] PrincipalLieAlgebra L :=
  (principalLieCoordinates L).symm.toLinearMap.comp
    (LinearMap.pi fun i =>
      (AlternatingMap.ofSubsingleton ℝ (TangentSpace D.totalManifold p) ℝ (0 : Fin 1)).symm
        (SmoothManifolds.ExteriorData.evaluate (TangentSpace D.totalManifold p) 1 ((ω i).val p)))

def horizontalSpace (ω : PrincipalConnection D) (p : P) :
    Submodule ℝ (TangentSpace D.totalManifold p) :=
  LinearMap.ker (principalOneForm D ω.form p)

/-- The full graded bracket [ω,ω], using the determinant-normalized wedge. -/
def connectionFormBracket (ω : PrincipalConnection D) : PrincipalForm D 2 :=
  fun k => ∑ i : Fin d, ∑ j : Fin d,
    (principalLieCoordinates L (principalLieBracket H
      ((principalLieCoordinates L).symm (Pi.single i 1))
      ((principalLieCoordinates L).symm (Pi.single j 1))) k) •
        wedgeValue (ω.form i) (ω.form j)

/-- dω + ½[ω,ω] on the total space. -/
def principalCurvature (ω : PrincipalConnection D) : PrincipalForm D 2 :=
  fun i => exteriorDerivativeValue D.totalManifold 1 (ω.form i) +
    (1 / 2 : ℝ) • connectionFormBracket D ω i

/-! Binding types. -/
abbrev RightActionType := type_of% @RightAction
abbrev RightActionValue : RightActionType := @RightAction
abbrev PrincipalChartType := type_of% @PrincipalChart
abbrev PrincipalChartValue : PrincipalChartType := @PrincipalChart
abbrev PrincipalBundleType := type_of% @PrincipalBundle
abbrev PrincipalBundleValue : PrincipalBundleType := @PrincipalBundle
abbrev PrincipalChart_sectionType := type_of% @PrincipalChart.section
abbrev PrincipalChart_transitionType := type_of% @PrincipalChart.transition
abbrev PrincipalSectionType := type_of% @PrincipalSection
abbrev PrincipalSectionValue : PrincipalSectionType := @PrincipalSection
abbrev PrincipalIsoType := type_of% @PrincipalIso
abbrev PrincipalIsoValue : PrincipalIsoType := @PrincipalIso
abbrev PullbackTotalType := type_of% @PullbackTotal
abbrev pullbackActionType := type_of% @pullbackAction
abbrev pullbackChartType := type_of% @pullbackChart
abbrev pullbackType := type_of% @pullback
abbrev associatedSetoidType := type_of% @associatedSetoid
abbrev AssociatedTotalType := type_of% @AssociatedTotal
abbrev associatedMkType := type_of% @associatedMk
abbrev associatedProjType := type_of% @associatedProj
abbrev ContinuousRepresentationType := type_of% @ContinuousRepresentation
abbrev ContinuousRepresentationValue : ContinuousRepresentationType := @ContinuousRepresentation
abbrev associatedChartType := type_of% @associatedChart
abbrev PrincipalProductType := type_of% @PrincipalProduct
abbrev PrincipalProductValue : PrincipalProductType := @PrincipalProduct
abbrev principalProductType := type_of% @principalProduct
abbrev openManifoldType := type_of% @openManifold
abbrev SmoothPrincipalBundleType := type_of% @SmoothPrincipalBundle
abbrev SmoothPrincipalBundleValue : SmoothPrincipalBundleType := @SmoothPrincipalBundle
abbrev SmoothPrincipalSectionType := type_of% @SmoothPrincipalSection
abbrev SmoothPrincipalSectionValue : SmoothPrincipalSectionType := @SmoothPrincipalSection
abbrev SmoothPrincipalIsoType := type_of% @SmoothPrincipalIso
abbrev SmoothPrincipalIsoValue : SmoothPrincipalIsoType := @SmoothPrincipalIso
abbrev SmoothRepresentationType := type_of% @SmoothRepresentation
abbrev SmoothRepresentationValue : SmoothRepresentationType := @SmoothRepresentation
abbrev linearRepresentationActionType := type_of% @linearRepresentationAction
abbrev SmoothPrincipalPullbackType := type_of% @SmoothPrincipalPullback
abbrev SmoothPrincipalPullbackValue : SmoothPrincipalPullbackType := @SmoothPrincipalPullback
abbrev SmoothAssociatedBundleType := type_of% @SmoothAssociatedBundle
abbrev SmoothAssociatedBundleValue : SmoothAssociatedBundleType := @SmoothAssociatedBundle
abbrev PrincipalLieAlgebraType := type_of% @PrincipalLieAlgebra
abbrev principalLieBracketType := type_of% @principalLieBracket
abbrev principalLieCoordinatesType := type_of% @principalLieCoordinates
abbrev principalAdjointType := type_of% @principalAdjoint
abbrev principalFundamentalType := type_of% @principalFundamental
abbrev principalRightDifferentialType := type_of% @principalRightDifferential
abbrev PrincipalFormType := type_of% @PrincipalForm
abbrev principalFormEvalType := type_of% @principalFormEval
abbrev PrincipalConnectionType := type_of% @PrincipalConnection
abbrev PrincipalConnectionValue : PrincipalConnectionType := @PrincipalConnection
abbrev principalOneFormType := type_of% @principalOneForm
abbrev horizontalSpaceType := type_of% @horizontalSpace
abbrev connectionFormBracketType := type_of% @connectionFormBracket
abbrev principalCurvatureType := type_of% @principalCurvature

end Specs.Geo0702.Core.Principal
