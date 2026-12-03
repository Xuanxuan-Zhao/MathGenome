import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.EquivariantPrismChains
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.ChainLongExactSequence
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.EilenbergZilber
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.SMul

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory HomologicalComplex Set
open P202.Cellular P202Specs.Topology
open P202Specs.CellularChains P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.RelativeFundamentalClass
open P202.Topology.CellularApproximation.Cylinder
open scoped unitInterval MonoidAlgebra

universe u v w

namespace KTheoryFoundations.EquivariantPrismChains

open EquivariantPrismChainsSpec CoverHomologySpec

private def cylinderPullbackHomeomorph {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E, Y)) :
    Cylinder E ≃ₜ CoverSpec.CoverPullback (ContinuousMap.snd (α := I) (β := Y)) p where
  toFun z := ⟨((z.1, p z.2), z.2), rfl⟩
  invFun z := (z.val.1.1, z.val.2)
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext (Prod.ext rfl z.property) rfl)
  continuous_toFun :=
    ((continuous_fst.prodMk (p.continuous.comp continuous_snd)).prodMk
      continuous_snd).subtype_mk _
  continuous_invFun := (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)

/-- The pullback along the second projection has the same freely transitive
action on each fiber, with no change to the group labels. -/
theorem cylinderRegular : CylinderRegular.{u,v,w} := by
  intro Y E p G _ a ha
  constructor
  · change Covering (cylinderCover p)
    let f : C(Cylinder Y, Y) := ContinuousMap.snd
    have h := Topology.coverPullback f p ha.1
    apply (P202.Topology.coveringBridge (Cylinder E) (Cylinder Y) (cylinderCover p)).mpr
    refine ⟨(P202.Topology.covering_to_library h).comp_homeomorph
      (cylinderPullbackHomeomorph p), ?_⟩
    intro z
    obtain ⟨e, he⟩ := ha.1.1 z.2
    exact ⟨(z.1,e), Prod.ext rfl he⟩
  · intro z x y
    let x' : Fiber p z.2 := ⟨x.val.2, congrArg Prod.snd x.property⟩
    let y' : Fiber p z.2 := ⟨y.val.2, congrArg Prod.snd y.property⟩
    obtain ⟨q, hq, hu⟩ := ha.2 z.2 x' y'
    refine ⟨q, ?_, ?_⟩
    · exact Subtype.ext (Prod.ext
        ((congrArg Prod.fst x.property).trans (congrArg Prod.fst y.property).symm)
        (congrArg Subtype.val hq))
    · intro r hr
      exact hu r (Subtype.ext (congrArg (fun z => z.val.2) hr))

open private cell_selected from MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology

private lemma openCell_nonempty {X : Type u} [TopologicalSpace X] [CellStructure X]
    (n : ℕ) (c : Cell X n) : (openCell X n c).Nonempty :=
  ⟨_, ⟨⟨0, by simp [Metric.mem_ball]⟩, rfl⟩⟩

private lemma openCell_subset_iff {X : Type u} [TopologicalSpace X] [CWStructure X]
    (A : Subcomplex X) (n : ℕ) (c : Cell X n) :
    openCell X n c ⊆ A.carrier ↔ c ∈ A.cells n := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := openCell_nonempty n c
    exact cell_selected (h hx) hx
  · intro h x hx
    exact mem_iUnion₂.mpr ⟨n, ⟨c,h⟩, hx⟩

private lemma cylinderHorizontal_subset {Y : TopCat.{u}} [CWStructure Y]
    (A : Subcomplex Y) (n : ℕ) (b : Bool) (c : Cell Y n) :
    openCell (Cylinder Y) n (CylinderCell.horizontal n b c) ⊆ {z | z.2 ∈ A.carrier} ↔
      c ∈ A.cells n := by
  rw [openCell_horizontal, ← openCell_subset_iff]
  constructor
  · exact fun h x hx => h (show (endpoint b, x) ∈ {endpoint b} ×ˢ openCell Y n c from ⟨rfl,hx⟩)
  · exact fun h _ hz => h hz.2

private abbrev mid : I := ⟨1/2, by constructor <;> norm_num⟩

private lemma mid_pos : (0 : ℝ) < (mid : ℝ) := by norm_num [mid]
private lemma mid_lt_one : (mid : ℝ) < 1 := by norm_num [mid]

private lemma cylinderPrism_subset {Y : TopCat.{u}} [CWStructure Y]
    (A : Subcomplex Y) (n : ℕ) (c : Cell Y n) :
    openCell (Cylinder Y) (n+1) (CylinderCell.prism n c) ⊆ {z | z.2 ∈ A.carrier} ↔
      c ∈ A.cells n := by
  rw [openCell_prism, ← openCell_subset_iff]
  constructor
  · exact fun h x hx => h (show (mid,x) ∈ _ ×ˢ openCell Y n c from ⟨⟨mid_pos,mid_lt_one⟩,hx⟩)
  · exact fun h _ hz => h hz.2

private lemma cylinderPrism_end_subset {Y : TopCat.{u}} [CWStructure Y]
    (A : Subcomplex Y) (n : ℕ) (c : Cell Y n) :
    openCell (Cylinder Y) (n+1) (CylinderCell.prism n c) ⊆ cylinderRelativeSet A ↔
      c ∈ A.cells n := by
  rw [openCell_prism, ← openCell_subset_iff]
  constructor
  · intro h x hx
    have hz := h (show (mid,x) ∈ _ ×ˢ openCell Y n c from ⟨⟨mid_pos,mid_lt_one⟩,hx⟩)
    rcases hz with h0 | h1 | hA
    · exact (ne_of_gt mid_pos (congrArg Subtype.val h0)).elim
    · exact (ne_of_lt mid_lt_one (congrArg Subtype.val h1)).elim
    · exact hA
  · exact fun h _ hz => Or.inr (Or.inr (h hz.2))

theorem cylinderSubcomplexes : CylinderSubcomplexes.{u} := by
  intro Y _ A
  constructor
  · let R : Set (Cylinder Y) := {z | z.2 ∈ A.carrier}
    obtain ⟨B, hB⟩ := exists_subcomplex_of_closed_cellUnion R
      ((P202.Topology.subcomplexClosed A).preimage continuous_snd) (by
        intro z hz
        change z.2 ∈ A.carrier at hz
        obtain ⟨n,c,hc⟩ := mem_iUnion₂.mp hz
        rcases interval_cases z.1 with h0 | h1 | ht
        · refine ⟨n, CylinderCell.horizontal n false c.val, ?_,
            (cylinderHorizontal_subset A n false c.val).mpr c.property⟩
          rw [openCell_horizontal]
          exact ⟨h0,hc⟩
        · refine ⟨n, CylinderCell.horizontal n true c.val, ?_,
            (cylinderHorizontal_subset A n true c.val).mpr c.property⟩
          rw [openCell_horizontal]
          exact ⟨h1,hc⟩
        · refine ⟨n+1, CylinderCell.prism n c.val, ?_,
            (cylinderPrism_subset A n c.val).mpr c.property⟩
          rw [openCell_prism]
          exact ⟨⟨ht.1,ht.2⟩,hc⟩)
    refine ⟨B,hB,?_,?_⟩
    · intro n b c
      rw [← openCell_subset_iff B, hB]
      exact cylinderHorizontal_subset A n b c
    · intro n c
      rw [← openCell_subset_iff B, hB]
      exact cylinderPrism_subset A n c
  · obtain ⟨B,hB⟩ := cylinderCW_relativeSubcomplex Y A
    refine ⟨B,hB,?_,?_⟩
    · intro n b c
      rw [← openCell_subset_iff B, hB, openCell_horizontal]
      intro z hz
      cases b
      · exact Or.inl hz.1
      · exact Or.inr (Or.inl hz.1)
    · intro n c
      rw [← openCell_subset_iff B, hB]
      exact cylinderPrism_end_subset A n c

private def referencePrismHomeomorph (n : ℕ) :
    (referenceDiskPair.{v} (n+1)).space ≃ₜ (referencePrismPair.{v} n).space :=
  Homeomorph.ulift.trans
    ((prismHomeomorph n).trans ((Homeomorph.refl I).prodCongr Homeomorph.ulift.symm))

private lemma referencePrism_inv_boundary (n : ℕ)
    (z : (referencePrismPair.{v} n).space)
    (hz : z ∈ (referencePrismPair.{v} n).subspace) :
    (referencePrismHomeomorph n).symm z ∈ (referenceDiskPair.{v} (n+1)).subspace := by
  let x := (prismHomeomorph n).symm (z.1, z.2.down)
  have hx : prismHomeomorph n x = (z.1, z.2.down) :=
    (prismHomeomorph n).apply_symm_apply _
  change ‖x.val‖ = 1
  have hle := x.property
  change dist x.val 0 ≤ 1 at hle
  rw [dist_zero_right] at hle
  apply le_antisymm hle
  by_contra! hlt
  have hi := (prismHomeomorph_interior n x).mp hlt
  rw [hx] at hi
  rcases hz with h0 | h1 | hs
  · exact (ne_of_gt hi.1 (congrArg Subtype.val h0))
  · exact (ne_of_lt hi.2.1 (congrArg Subtype.val h1))
  · exact (ne_of_lt hi.2.2 hs)

private def referencePrismIso (n : ℕ) :
    referenceDiskPair.{v} (n+1) ≅ referencePrismPair.{v} n where
  hom := referencePrismMap n
  inv := ⟨TopCat.ofHom ⟨(referencePrismHomeomorph n).symm, (referencePrismHomeomorph n).symm.continuous⟩,
    referencePrism_inv_boundary n⟩
  hom_inv_id := by
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    exact (referencePrismHomeomorph n).symm_apply_apply
  inv_hom_id := by
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    exact (referencePrismHomeomorph n).apply_symm_apply

/-- The prism orientation is the positive time-first product, transferred to
the characteristic disk by the P202 prism chart. -/
theorem prismOrientation : PrismOrientation.{v} := by
  intro n g
  let D := referenceDiskPair.{v} n
  obtain ⟨c, hc, hclass⟩ :=
    P202.RelativeFundamentalClass.PrismLift.exists_chain_representative D n (g 1)
  have hgen := (P202.LocalOrientation.generator_map_iff ℤ g 1).mpr
    (P202.LocalOrientation.generator_one ℤ)
  obtain ⟨hp, hpgen⟩ := P202.RelativeFundamentalClass.PrismLiftGeneric.prismChain_isGenerator
    D.subspace n c hc (hclass.symm ▸ hgen)
  let W : ModuleCat.{v} ℤ := relativeHomology ℤ ℤ (referencePrismPair.{v} n) ((n+1 : ℕ) : ℤ)
  let x : W :=
    P202Specs.ChainLES.cycleClass (ordinary ℤ ℤ (referencePrismPair.{v} n))
    (n : ℤ) (by simp)
    (PrismLift.quotientChain ℤ (referencePrismPair.{v} n) (n+1)
      (PrismLiftGeneric.prismChain ℤ n c)) hp
  let T := (relativeHomologyFunctor ℤ ℤ ((n+1 : ℕ) : ℤ)).mapIso (referencePrismIso.{v} n)
  let h := (P202.LocalOrientation.generatorEquiv ℤ (V := W) x hpgen).trans T.symm.toLinearEquiv
  refine ⟨h, c, hc, hclass, hp, ?_⟩
  change x = T.hom (h 1)
  have hx : h 1 = T.inv x := by
    rw [LinearEquiv.trans_apply, P202.LocalOrientation.generatorEquiv_apply, one_smul]
    rfl
  rw [hx, Iso.inv_hom_id_apply]

section Bases

variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E,Y)) {G : Type w} [Group G]
  (a : G →* deck p) [CWStructure Y] (A : Subcomplex Y)

open CoverHomology (characteristicClass liftedDiskToLayer characteristicClass_spec)

/-- The characteristic-class predicate determines the class uniquely. -/
theorem characteristicClass_eq_of_spec (n : ℕ) (c : Cell Y n) (L : C(Disk n,E))
    (hL : p.comp L = characteristic Y n c) (ω : relativeHomology ℤ ℤ (referenceDiskPair.{v} n) (n : ℤ))
    (x : ChainsAt p a A n) (hx : IsCharacteristicClass p a A n c L hL ω x) :
    characteristicClass p a A n c L hL ω = x := by
  let D := referenceDiskPair.{v} n
  let K := ordinary ℤ ℤ D
  obtain ⟨F,hF,hx⟩ := hx
  obtain ⟨f,hf,hx'⟩ := characteristicClass_spec p a A n c L hL ω
  let π := projection (ordinaryFunctor ℤ ℤ) D
  have hff : π ≫ F = π ≫ f := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (hF i z).trans (hf i z).symm
  have hff' : F = f := (cancel_epi π).mp hff
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ (n : ℤ))).mp inferInstance ω
  obtain ⟨ys,hys,hys'⟩ := hx z hz
  obtain ⟨yt,hyt,hyt'⟩ := hx' z hz
  have hy : ys = yt :=
    (ModuleCat.mono_iff_injective ((layer p a A n).iCycles (n : ℤ))).mp inferInstance
      (hys.trans ((congrArg (fun F => F.f (n : ℤ) (K.iCycles (n : ℤ) z)) hff').trans hyt.symm))
  rw [hy] at hys'
  exact hyt'.symm.trans hys'

open private diskOrientation_nonempty from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.IntegralSkeletalLayers

private lemma diskOrientation_unit (n : ℕ) (g h : DiskOrientation.{v} n) :
    ∃ r : ℤˣ, h 1 = (r : ℤ) • g 1 := by
  let f := h.trans g.symm
  let a := f 1
  let b := f.symm 1
  have hb : b * a = 1 := by
    have he : f (b • (1 : ℤ)) = 1 := by simp [b]
    rw [f.map_smul, smul_eq_mul] at he
    exact he
  let r : ℤˣ := ⟨a, b, (mul_comm _ _).trans hb, hb⟩
  refine ⟨r, ?_⟩
  change h 1 = a • g 1
  calc
    h 1 = g a := (g.apply_symm_apply (h 1)).symm
    _ = g (a • (1 : ℤ)) := by rw [smul_eq_mul, mul_one]
    _ = a • g 1 := g.toLinearMap.toAddMonoidHom.map_zsmul a (1 : ℤ)

/-- Each characteristic disk may be oriented independently in the lifted
cellular basis. Changing its orientation rescales its basis vector by a unit. -/
theorem orientedCellularBasis (h : IsRegular p a) (n : ℕ)
    (L : RelativeCell A n → C(Disk n,E))
    (hL : ∀ c, p.comp (L c) = characteristic Y n c.val)
    (g : RelativeCell A n → DiskOrientation.{v} n) :
    ∃ b : Module.Basis (RelativeCell A n) ℤ[G] (ChainsAt p a A n),
      ∀ c, IsCharacteristicClass p a A n c.val (L c) (hL c) (g c 1) (b c) := by
  classical
  obtain ⟨g₀⟩ := diskOrientation_nonempty.{v} n
  obtain ⟨b,hb⟩ := (CoverHomology.cellularLayers p a h A n).1 g₀ L hL
  have hunit := fun c => diskOrientation_unit n g₀ (g c)
  let r := fun c => Units.map (Int.castRingHom ℤ[G]).toMonoidHom (hunit c).choose
  refine ⟨b.unitsSMul r, ?_⟩
  intro c
  have hb' := characteristicClass_eq_of_spec p a A n c.val (L c) (hL c) (g₀ 1) (b c) (hb c)
  rw [Module.Basis.unitsSMul_apply, ← hb']
  have he := (hunit c).choose_spec
  rw [he]
  convert characteristicClass_spec p a A n c.val (L c) (hL c) _ using 1
  change (r c : ℤ[G]) • characteristicClass p a A n c.val (L c) (hL c) (g₀ 1) = _
  rw [show (r c : ℤ[G]) = (((hunit c).choose : ℤ) : ℤ[G]) from rfl, Int.cast_smul_eq_zsmul]
  unfold characteristicClass
  simp only [map_zsmul]

end Bases

section Indexing

variable {Y : TopCat.{u}} [CWStructure Y] (A : Subcomplex Y)
  (B : Subcomplex (Cylinder Y))

/-- The two endpoint labels in each degree, and the prism labels one degree up. -/
def CylinderIndex : ℕ → Type u
  | 0 => RelativeCell A 0 ⊕ RelativeCell A 0
  | n+1 => RelativeCell A (n+1) ⊕ (RelativeCell A (n+1) ⊕ RelativeCell A n)

/-- Reindex the actual cells by the endpoint and prism labels. -/
def cylinderIndexEquiv (h : IsProductSubcomplex A B) :
    ∀ n, CylinderIndex A n ≃ RelativeCell B n
  | 0 => {
    toFun := fun
      | .inl c => ⟨CylinderCell.horizontal 0 false c.val, fun hm => c.property ((h.2.1 0 false c.val).mp hm)⟩
      | .inr c => ⟨CylinderCell.horizontal 0 true c.val, fun hm => c.property ((h.2.1 0 true c.val).mp hm)⟩
    invFun := fun ⟨c,hc⟩ => match c with
      | .horizontal 0 false d => .inl ⟨d, fun hd => hc ((h.2.1 0 false d).mpr hd)⟩
      | .horizontal 0 true d => .inr ⟨d, fun hd => hc ((h.2.1 0 true d).mpr hd)⟩
    left_inv := by
      intro c
      cases c <;> rfl
    right_inv := by
      rintro ⟨c,hc⟩
      cases c with
      | horizontal n b d => cases b <;> rfl }
  | n+1 => {
    toFun := fun
      | .inl c => ⟨CylinderCell.horizontal (n+1) false c.val,
          fun hm => c.property ((h.2.1 (n+1) false c.val).mp hm)⟩
      | .inr (.inl c) => ⟨CylinderCell.horizontal (n+1) true c.val,
          fun hm => c.property ((h.2.1 (n+1) true c.val).mp hm)⟩
      | .inr (.inr c) => ⟨CylinderCell.prism n c.val,
          fun hm => c.property ((h.2.2 n c.val).mp hm)⟩
    invFun := fun ⟨c,hc⟩ => match c with
      | .horizontal _ false d => .inl ⟨d, fun hd => hc ((h.2.1 (n+1) false d).mpr hd)⟩
      | .horizontal _ true d => .inr (.inl ⟨d, fun hd => hc ((h.2.1 (n+1) true d).mpr hd)⟩)
      | .prism _ d => .inr (.inr ⟨d, fun hd => hc ((h.2.2 n d).mpr hd)⟩)
    left_inv := by
      intro c
      rcases c with c | c | c <;> rfl
    right_inv := by
      rintro ⟨c,hc⟩
      cases c with
      | horizontal m b d => cases b <;> rfl
      | prism m d => rfl }

theorem endCellsZero (h : IsEndSubcomplex A B) : IsEmpty (RelativeCell B 0) :=
  ⟨fun ⟨c,hc⟩ => match c with
    | .horizontal 0 b d => hc (h.2.1 0 b d)⟩

/-- The end-relative labels are precisely the original cells in the shifted degree. -/
def relativePrismIndexEquiv (h : IsEndSubcomplex A B) (n : ℕ) :
    RelativeCell A n ≃ RelativeCell B (n+1) where
  toFun c := ⟨CylinderCell.prism n c.val, fun hd => c.property ((h.2.2 n c.val).mp hd)⟩
  invFun := fun ⟨c,hc⟩ => match c with
    | .horizontal _ b d => (hc (h.2.1 (n+1) b d)).elim
    | .prism _ d => ⟨d, fun hd => hc ((h.2.2 n d).mpr hd)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨c,hc⟩
    cases c with
    | horizontal m b d => exact (hc (h.2.1 (n+1) b d)).elim
    | prism m d => rfl

end Indexing

section Coordinates

variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E,Y)) {G : Type w} [Group G]
  (a : G →* deck p) [CWStructure Y] (A : Subcomplex Y)
  (B : Subcomplex (Cylinder Y)) (K : ChartBases p a A)
  (g : ∀ n, DiskOrientation.{v} (n+1))

private structure CylinderChart (n : ℕ) (c : Cell (Cylinder Y) n) where
  lift : C(Disk n, Cylinder E)
  projects : (cylinderCover p).comp lift = characteristic (Cylinder Y) n c
  orientation : DiskOrientation.{v} n

private def endChart {n : ℕ} (b : Bool) (c : RelativeCell A n) :
    CylinderChart p n (CylinderCell.horizontal n b c.val) :=
  ⟨endpointLift b (K.lift n c), endpointLift_projects p b c.val _ (K.projects n c), K.orientation n⟩

private def interiorChart {n : ℕ} (c : RelativeCell A n) :
    CylinderChart p (n+1) (CylinderCell.prism n c.val) :=
  ⟨prismLift (K.lift n c), prismLift_projects p c.val _ (K.projects n c), g n⟩

private def productChart (hB : IsProductSubcomplex A B) :
    ∀ n (c : CylinderIndex A n), CylinderChart p n (cylinderIndexEquiv A B hB n c).val
  | 0, .inl c => endChart p a A K false c
  | 0, .inr c => endChart p a A K true c
  | _+1, .inl c => endChart p a A K false c
  | _+1, .inr (.inl c) => endChart p a A K true c
  | _+1, .inr (.inr c) => interiorChart p a A K g c

open private characteristicClass_congr from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology

private theorem chartCoordinateEquiv (hp : IsRegular p a) {n : ℕ}
    {J : Type*} {M : Type*} [AddCommGroup M] [Module ℤ[G] M]
    (b : Module.Basis J ℤ[G] M) (ix : J ≃ RelativeCell B n)
    (C : ∀ i, CylinderChart p n (ix i).val) :
    ∃ e : M ≃ₗ[ℤ[G]] CylinderChainsAt p a B n, ∀ i,
      IsCharacteristicClass (cylinderCover p) (cylinderAction p a) B n (ix i).val
        (C i).lift (C i).projects ((C i).orientation 1) (e (b i)) := by
  let L (d : RelativeCell B n) : C(Disk n, Cylinder E) := (C (ix.symm d)).lift
  have hL (d : RelativeCell B n) :
      (cylinderCover p).comp (L d) = characteristic (Cylinder Y) n d.val :=
    (C (ix.symm d)).projects.trans
      (congrArg (fun d : RelativeCell B n => characteristic (Cylinder Y) n d.val)
        (ix.apply_symm_apply d))
  obtain ⟨b',hb'⟩ := orientedCellularBasis (cylinderCover p) (cylinderAction p a) B
    (cylinderRegular p a hp) n L hL (fun d => (C (ix.symm d)).orientation)
  refine ⟨b.equiv b' ix, fun i => ?_⟩
  rw [Module.Basis.equiv_apply]
  have hLift : L (ix i) = (C i).lift :=
    congrArg (fun j => (C j).lift) (ix.symm_apply_apply i)
  have hOrientation : (C (ix.symm (ix i))).orientation = (C i).orientation :=
    congrArg (fun j => (C j).orientation) (ix.symm_apply_apply i)
  have he := characteristicClass_eq_of_spec (cylinderCover p) (cylinderAction p a) B n
    (ix i).val (L (ix i)) (hL (ix i)) _ (b' (ix i)) (hb' (ix i))
  rw [hOrientation] at he
  rw [← he, characteristicClass_congr (cylinderCover p) (cylinderAction p a) B n rfl
    hLift (hL (ix i)) (C i).projects]
  exact CoverHomology.characteristicClass_spec (cylinderCover p) (cylinderAction p a) B n
    (ix i).val (C i).lift (C i).projects _

/-- The two endpoint copies with their lifted endpoint charts in degree zero. -/
theorem equivariantEndpointCoordinates (hp : IsRegular p a)
    (hB : IsProductSubcomplex A B) :
    ∃ e : (ChainsAt p a A 0 × ChainsAt p a A 0) ≃ₗ[ℤ[G]] CylinderChainsAt p a B 0,
      ∀ c,
        IsCharacteristicClass (cylinderCover p) (cylinderAction p a) B 0
          (CylinderCell.horizontal 0 false c.val) (endpointLift false (K.lift 0 c))
          (endpointLift_projects p false c.val _ (K.projects 0 c)) (K.orientation 0 1)
          (e (K.basis 0 c, 0)) ∧
        IsCharacteristicClass (cylinderCover p) (cylinderAction p a) B 0
          (CylinderCell.horizontal 0 true c.val) (endpointLift true (K.lift 0 c))
          (endpointLift_projects p true c.val _ (K.projects 0 c)) (K.orientation 0 1)
          (e (0, K.basis 0 c)) := by
  let b := (K.basis 0).prod (K.basis 0)
  obtain ⟨e, he⟩ := chartCoordinateEquiv p a B hp b
    (cylinderIndexEquiv A B hB 0) (productChart p a A B K (fun n => K.orientation (n+1)) hB 0)
  refine ⟨e, fun c => ⟨?_,?_⟩⟩
  · simpa only [b, productChart, cylinderIndexEquiv, endChart, interiorChart, Equiv.coe_fn_mk, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
      using he (Sum.inl c)
  · simpa only [b, productChart, cylinderIndexEquiv, endChart, interiorChart, Equiv.coe_fn_mk, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
      using he (Sum.inr c)

/-- Compare the positive-degree groups on the actual lifted disk charts. -/
theorem equivariantPrismCoordinates (hp : IsRegular p a) (hB : IsProductSubcomplex A B)
    (n : ℕ) :
    ∃ e : (ChainsAt p a A (n+1) × ChainsAt p a A (n+1) × ChainsAt p a A n)
                  ≃ₗ[ℤ[G]] CylinderChainsAt p a B (n+1),
      (∀ c, IsCharacteristicClass (cylinderCover p) (cylinderAction p a) B (n+1)
        (CylinderCell.horizontal (n+1) false c.val) (endpointLift false (K.lift (n+1) c))
        (endpointLift_projects p false c.val _ (K.projects (n+1) c)) (K.orientation (n+1) 1)
        (e (K.basis (n+1) c, 0, 0))) ∧
      (∀ c, IsCharacteristicClass (cylinderCover p) (cylinderAction p a) B (n+1)
        (CylinderCell.horizontal (n+1) true c.val) (endpointLift true (K.lift (n+1) c))
        (endpointLift_projects p true c.val _ (K.projects (n+1) c)) (K.orientation (n+1) 1)
        (e (0, K.basis (n+1) c, 0))) ∧
      (∀ c, IsCharacteristicClass (cylinderCover p) (cylinderAction p a) B (n+1)
        (CylinderCell.prism n c.val) (prismLift (K.lift n c))
        (prismLift_projects p c.val _ (K.projects n c)) (g n 1)
        (e (0, 0, K.basis n c))) := by
  let b := (K.basis (n+1)).prod ((K.basis (n+1)).prod (K.basis n))
  obtain ⟨e, he⟩ := chartCoordinateEquiv p a B hp b
    (cylinderIndexEquiv A B hB (n+1)) (productChart p a A B K g hB (n+1))
  refine ⟨e, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · simpa only [b, productChart, cylinderIndexEquiv, endChart, interiorChart, Equiv.coe_fn_mk, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
      LinearMap.inl_apply, Prod.mk_zero_zero] using he (Sum.inl c)
  · simpa only [b, productChart, cylinderIndexEquiv, endChart, interiorChart, Equiv.coe_fn_mk, Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply] using he (Sum.inr (Sum.inl c))
  · simpa only [b, productChart, cylinderIndexEquiv, endChart, interiorChart, Equiv.coe_fn_mk, Module.Basis.prod_apply, Sum.elim_inr,
      Function.comp_apply, LinearMap.inr_apply] using he (Sum.inr (Sum.inr c))

/-- Compare the end-relative groups with the shifted original groups. -/
theorem equivariantRelativePrismCoordinates (hp : IsRegular p a) (hB : IsEndSubcomplex A B) :
    Subsingleton (CylinderChainsAt p a B 0) ∧
      ∀ n, ∃ e : ChainsAt p a A n ≃ₗ[ℤ[G]] CylinderChainsAt p a B (n+1),
        ∀ c, IsCharacteristicClass (cylinderCover p) (cylinderAction p a) B (n+1)
          (CylinderCell.prism n c.val) (prismLift (K.lift n c))
          (prismLift_projects p c.val _ (K.projects n c)) (g n 1) (e (K.basis n c)) := by
  constructor
  · letI := endCellsZero A B hB
    obtain ⟨b, _⟩ := orientedCellularBasis (cylinderCover p) (cylinderAction p a) B
      (cylinderRegular p a hp) 0 (fun c => isEmptyElim c) (fun c => isEmptyElim c)
      (fun c => isEmptyElim c)
    exact b.repr.injective.subsingleton
  · intro n
    exact chartCoordinateEquiv p a B hp (K.basis n)
      (relativePrismIndexEquiv A B hB n) (interiorChart p a A K g)

end Coordinates

section Endpoints

open CategoryTheory.Limits P202Specs.ChainLES

variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E,Y)) {G : Type w} [Group G]
  (a : G →* deck p) [CWStructure Y] (A : Subcomplex Y)
  (B : Subcomplex (Cylinder Y))

private lemma endpoint_skeletal (b : Bool) (n : ℕ) {y : Y} (hy : y ∈ skeletonLT Y n) :
    (endpoint b, y) ∈ skeletonLT (Cylinder Y) n := by
  obtain ⟨m,hm,hm'⟩ := mem_iUnion₂.mp hy
  obtain ⟨c,hc⟩ := mem_iUnion.mp hm'
  refine mem_iUnion₂.mpr ⟨m, hm, mem_iUnion.mpr ⟨CylinderCell.horizontal m b c, ?_⟩⟩
  rw [openCell_horizontal]
  exact ⟨rfl,hc⟩

private def endpointPairMap (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (b : Bool) (n : ℕ) :
    stagePair p (skeletonLT Y n) A.carrier ⟶
      stagePair (cylinderCover p) (skeletonLT (Cylinder Y) n) B.carrier :=
  ⟨TopCat.ofHom ⟨fun x => ⟨(endpoint b, x.val), endpoint_skeletal b n x.property⟩,
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩,
    fun x hx => hB (endpoint b) (p x.val) hx⟩

private def endpointStageMap (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (b : Bool) (n : ℕ) :
    filtration p a A n ⟶ filtration (cylinderCover p) (cylinderAction p a) B n :=
  representedChainMap (integralRelativeFunctor.map (endpointPairMap p A B hB b n))
    (fun q => by
      let m := endpointPairMap p A B hB b n
      change integralRelativeFunctor.map
        ((stageAction p a (skeletonLT Y n) A.carrier q).asHom) ≫ integralRelativeFunctor.map m =
          integralRelativeFunctor.map m ≫ integralRelativeFunctor.map
            ((stageAction (cylinderCover p) (cylinderAction p a)
              (skeletonLT (Cylinder Y) n) B.carrier q).asHom)
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl)

private lemma endpointStageMap_natural (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (b : Bool) (n : ℕ) :
    (cellularSequence p a A n).f ≫ endpointStageMap p a A B hB b (n+1) =
      endpointStageMap p a A B hB b n ≫ (cellularSequence (cylinderCover p)
        (cylinderAction p a) B n).f := by
  have h : stageInclusion p
      (skeletonLT_subset Y (Nat.le_succ n)) A.carrier ≫ endpointPairMap p A B hB b (n+1) =
    endpointPairMap p A B hB b n ≫ stageInclusion (cylinderCover p)
      (skeletonLT_subset (Cylinder Y) (Nat.le_succ n)) B.carrier := rfl
  have hf := congrArg (fun f => integralRelativeFunctor.map f) h
  simp only [Functor.map_comp] at hf
  ext i : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact congrArg (fun f => f.f i x) hf

private def endpointLayerMap (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (b : Bool) (n : ℕ) :
    layer p a A n ⟶ layer (cylinderCover p) (cylinderAction p a) B n :=
  cokernel.map _ _ (endpointStageMap p a A B hB b n)
    (endpointStageMap p a A B hB b (n+1)) (endpointStageMap_natural p a A B hB b n)

private lemma endpointLayerMap_projection (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (b : Bool) (n : ℕ) :
    (cellularSequence p a A n).g ≫ endpointLayerMap p a A B hB b n =
      endpointStageMap p a A B hB b (n+1) ≫
        (cellularSequence (cylinderCover p) (cylinderAction p a) B n).g :=
  cokernel.π_desc _ _ _

/-- The cellular endpoint map induced by inclusion of stages. -/
def endpointCellularMap (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (b : Bool) (n : ℕ) :
    ChainsAt p a A n ⟶ CylinderChainsAt p a B n :=
  homologyMap (endpointLayerMap p a A B hB b n) (n : ℤ)

set_option maxHeartbeats 700000 in
theorem endpointCellularMap_boundary (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (b : Bool) (n : ℕ) :
    endpointCellularMap p a A B hB b (n+1) ≫
        boundaryAt (cylinderCover p) (cylinderAction p a) B n =
      boundaryAt p a A n ≫ endpointCellularMap p a A B hB b n := by
  let P := cellularSequence p a A (n+1)
  let Q := cellularSequence (cylinderCover p) (cylinderAction p a) B (n+1)
  let φ : P ⟶ Q := {
    τ₁ := endpointStageMap p a A B hB b (n+1)
    τ₂ := endpointStageMap p a A B hB b (n+2)
    τ₃ := endpointLayerMap p a A B hB b (n+1)
    comm₁₂ := (endpointStageMap_natural p a A B hB b (n+1)).symm
    comm₂₃ := (endpointLayerMap_projection p a A B hB b (n+1)).symm }
  have hP : DegreewiseShortExact P := CoverHomology.cellularExact p a A (n+1)
  have hQ : DegreewiseShortExact Q :=
    CoverHomology.cellularExact (cylinderCover p) (cylinderAction p a) B (n+1)
  have hδ := (P202.ChainLES.naturality φ hP hQ).2.2
    ((n+1 : ℕ) : ℤ) (n : ℤ) (by simp)
  change connecting hP ((n+1 : ℕ) : ℤ) (n : ℤ) _ ≫
      homologyMap (endpointStageMap p a A B hB b (n+1)) (n : ℤ) =
    endpointCellularMap p a A B hB b (n+1) ≫ connecting hQ ((n+1 : ℕ) : ℤ) (n : ℤ) _ at hδ
  change endpointCellularMap p a A B hB b (n+1) ≫ cellularBoundary _ _ _ n =
    cellularBoundary _ _ _ n ≫ endpointCellularMap p a A B hB b n
  unfold cellularBoundary cellularConnecting
  rw [dite_eq_left hP, dite_eq_left hQ, ← Category.assoc, ← hδ, Category.assoc, Category.assoc]
  congr 1
  unfold endpointCellularMap
  rw [← homologyMap_comp, ← homologyMap_comp, endpointLayerMap_projection]

set_option maxHeartbeats 700000 in
/-- The endpoint stage map carries a characteristic class to the actual lift
obtained by inserting the specified endpoint. -/
theorem endpointCellularMap_characteristic (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier)
    (b : Bool) (n : ℕ) (c : Cell Y n) (L : C(Disk n, E))
    (hL : p.comp L = characteristic Y n c)
    (ω : relativeHomology ℤ ℤ (referenceDiskPair.{v} n) (n : ℤ))
    (x : ChainsAt p a A n) (hx : IsCharacteristicClass p a A n c L hL ω x) :
    IsCharacteristicClass (cylinderCover p) (cylinderAction p a) B n
      (CylinderCell.horizontal n b c) (endpointLift b L) (endpointLift_projects p b c L hL) ω
      (endpointCellularMap p a A B hB b n x) := by
  let U := (ModuleCat.restrictScalars (Int.castRingHom ℤ[G])).mapHomologicalComplex (ComplexShape.down ℤ)
  let e := endpointLayerMap p a A B hB b n
  obtain ⟨F, hF, hx⟩ := hx
  refine ⟨F ≫ U.map e, ?_, ?_⟩
  · intro i z
    let D := referenceDiskPair.{v} n
    let P := stagePair p (skeletonLT Y (n+1)) A.carrier
    let Q := stagePair (cylinderCover p) (skeletonLT (Cylinder Y) (n+1)) B.carrier
    let f := characteristicToStage p A n c L hL
    let m := endpointPairMap p A B hB b (n+1)
    let k := characteristicToStage (cylinderCover p) B n
      (CylinderCell.horizontal n b c) (endpointLift b L) (endpointLift_projects p b c L hL)
    let g := (cellularSequence p a A n).g
    let g' := (cellularSequence (cylinderCover p) (cylinderAction p a) B n).g
    let z' := ((ordinaryFunctor ℤ ℤ).map f).f i z
    change e.f i (F.f i ((projection (ordinaryFunctor ℤ ℤ) D).f i z)) =
      g'.f i ((projection (ordinaryFunctor ℤ ℤ) Q).f i (((ordinaryFunctor ℤ ℤ).map k).f i z))
    rw [hF i z]
    have h₁ := congrArg (fun l => l.f i ((projection (ordinaryFunctor ℤ ℤ) P).f i z'))
      (endpointLayerMap_projection p a A B hB b n)
    have h₂ := congrArg (fun l => l.f i z') (projection_map (ordinaryFunctor ℤ ℤ) m)
    have hk : f ≫ m.map = k := rfl
    have h₃ := congrArg (fun l => l.f i z) ((ordinaryFunctor ℤ ℤ).map_comp f m.map)
    change e.f i (g.f i ((projection (ordinaryFunctor ℤ ℤ) P).f i z')) =
      g'.f i ((integralRelativeFunctor.map m).f i ((projection (ordinaryFunctor ℤ ℤ) P).f i z')) at h₁
    change (integralRelativeFunctor.map m).f i ((projection (ordinaryFunctor ℤ ℤ) P).f i z') =
      (projection (ordinaryFunctor ℤ ℤ) Q).f i (((ordinaryFunctor ℤ ℤ).map m.map).f i z') at h₂
    rw [hk] at h₃
    change (((ordinaryFunctor ℤ ℤ).map k).f i z) =
      (((ordinaryFunctor ℤ ℤ).map m.map).f i z') at h₃
    rw [h₁, h₂, ← h₃]
  · intro z hz
    obtain ⟨y,hy,hx⟩ := hx z hz
    let i : ℤ := n
    refine ⟨cyclesMap e i y, ?_, ?_⟩
    · have hn := congrArg (fun f => f y) (cyclesMap_i e i)
      change _ = e.f i _ at hn
      change _ = e.f i (F.f i _)
      exact hn.trans (congrArg (fun z => e.f i z) hy)
    · have hn := congrArg (fun f => f y) (homologyπ_naturality e i)
      change homologyMap e i _ = _ at hn
      exact hn.symm.trans (congrArg (fun z => homologyMap e i z) hx)

end Endpoints

section SingularPrism

open P202Specs.AlexanderWhitney P202Specs.ShuffleModel PrismLiftGeneric
open scoped TensorProduct

private def insertEndpoint (D : TopCat.{v}) (b : Bool) : D ⟶ Cylinder D :=
  TopCat.ofHom ⟨fun z => (endpoint b, z), continuous_const.prodMk continuous_id⟩

private abbrev endpointSingularChain (D : TopCat.{v}) (b : Bool) (n : ℕ)
    (c : Chains ℤ D n) : Chains ℤ (Cylinder D) n :=
  (chainMap ℤ ℤ (insertEndpoint D b)).f n c

private lemma shufflePrismEndpoint (D : TopCat.{v}) (b : Bool) (n : ℕ)
    (c : Chains ℤ D n) :
    (chainMap ℤ ℤ (downProduct (D := D))).f n
      (castChains ℤ (Nat.zero_add n)
        (shuffleComponent ℤ (TopCat.of LiftedInterval.{v}) D 0 n
          (Finsupp.single (face (if b then 0 else 1) positiveInterval) 1 ⊗ₜ[ℤ] c))) =
      (chainMap ℤ ℤ (insertEndpoint D b)).f n c := by
  have h := LinearMap.congr_fun
    (P202.ShuffleBoundary.component_zero_left_map ℤ
      (X := TopCat.of LiftedInterval.{v}) (Y := D)
      (face (if b then 0 else 1) positiveInterval) n) c
  change castChains ℤ (Nat.zero_add n)
      (shuffleComponent ℤ (TopCat.of LiftedInterval.{v}) D 0 n
        (Finsupp.single (face (if b then 0 else 1) positiveInterval) 1 ⊗ₜ[ℤ] c)) =
    (chainMap ℤ ℤ (P202.ShuffleBoundary.insertLeft (face (if b then 0 else 1) positiveInterval))).f n c at h
  rw [h]
  have hm : P202.ShuffleBoundary.insertLeft (face (if b then 0 else 1) positiveInterval) ≫
      downProduct (D := D) = insertEndpoint D b := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Prod.ext
    · change (simplexEquiv (TopCat.of LiftedInterval.{v}) 0
        (face (if b then 0 else 1) positiveInterval) (Convexity.StdSimplex.single 0)).down = endpoint b
      cases b
      · exact congrArg ULift.down (P202.RelativeFundamentalClass.PrismLiftGeneric.positiveInterval_lower _)
      · exact congrArg ULift.down (P202.RelativeFundamentalClass.PrismLiftGeneric.positiveInterval_upper _)
    · rfl
  let k : D ⟶ productSpace (TopCat.of LiftedInterval.{v}) D :=
    P202.ShuffleBoundary.insertLeft (face (if b then 0 else 1) positiveInterval)
  have hk := congrArg (fun f => f.f n c) ((chainFunctor ℤ ℤ).map_comp k (downProduct (D := D)))
  exact hk.symm.trans (congrArg (fun f => (chainMap ℤ ℤ f).f n c) hm)

private lemma rawPrismChain_component (D : TopCat.{v}) (n : ℕ) (c : Chains ℤ D n) :
    rawPrismChain ℤ n c = castChains ℤ (by omega : 1+n=n+1)
      (shuffleComponent ℤ (TopCat.of LiftedInterval.{v}) D 1 n
        (Finsupp.single positiveInterval 1 ⊗ₜ[ℤ] c)) := by
  exact P202.ShuffleBoundary.shuffle_single ℤ _ _ _ _ _

private lemma positiveInterval_boundary :
    boundary ℤ ℤ (TopCat.of LiftedInterval.{v}) 0 (Finsupp.single positiveInterval 1) =
      Finsupp.single (face 0 positiveInterval) 1 - Finsupp.single (face 1 positiveInterval) 1 := by
  rw [P202.SingularChains.boundary_single, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

set_option maxHeartbeats 900000 in
/-- The signed singular boundary of the time-first shuffle prism. -/
theorem singularPrism_boundary (D : TopCat.{v}) (n : ℕ) (c : Chains ℤ D (n+1)) :
    boundary ℤ ℤ (Cylinder D) (n+1) (prismChain ℤ (n+1) c) =
      endpointSingularChain D true (n+1) c - endpointSingularChain D false (n+1) c -
      prismChain ℤ n (boundary ℤ ℤ D n c) := by
  let T := TopCat.of LiftedInterval.{v}
  have hb := P202.EilenbergZilber.boundary_shuffle_positive ℤ T D 0 n
    (Finsupp.single positiveInterval 1) c
  rw [positiveInterval_boundary, TensorProduct.sub_tmul,
    map_sub, map_sub] at hb
  let Formula (k : ℕ) (h : k = n+1) : Prop :=
    boundary ℤ ℤ (productSpace T D) k
      (castChains ℤ (by omega : 1+(n+1)=k+1)
        (shuffleComponent ℤ T D 1 (n+1) (Finsupp.single positiveInterval 1 ⊗ₜ[ℤ] c))) =
      castChains ℤ (by omega : 0+(n+1)=k)
        (shuffleComponent ℤ T D 0 (n+1) (Finsupp.single (face 0 positiveInterval) 1 ⊗ₜ[ℤ] c)) -
      castChains ℤ (by omega : 0+(n+1)=k)
        (shuffleComponent ℤ T D 0 (n+1) (Finsupp.single (face 1 positiveInterval) 1 ⊗ₜ[ℤ] c)) +
      (-1 : ℤ)^(0+1) • (castChains ℤ (by omega : 1+n=k)
        (shuffleComponent ℤ T D 1 n
          (Finsupp.single positiveInterval 1 ⊗ₜ[ℤ] boundary ℤ ℤ D n c)))
  have transfer (k : ℕ) (hk : k = n+1) (h : Formula k hk) : Formula (n+1) rfl := by
    subst k
    exact h
  have hb' := transfer (0+n+1) (by omega) hb
  dsimp only [Formula] at hb'
  have hone : (-1 : ℤ)^(0+1) = -1 := by norm_num
  rw [hone, neg_smul, one_smul] at hb'
  have hd := congrArg (fun f => f (rawPrismChain ℤ (n+1) c))
    ((chainMap ℤ ℤ (downProduct (D := D))).comm (n+2) (n+1))
  change boundary ℤ ℤ (Cylinder D) (n+1) (prismChain ℤ (n+1) c) =
    (chainMap ℤ ℤ (downProduct (D := D))).f (n+1)
      (boundary ℤ ℤ (productSpace T D) (n+1) (rawPrismChain ℤ (n+1) c)) at hd
  rw [hd, rawPrismChain_component D, hb', map_add, map_sub, map_neg]
  have hTop := shufflePrismEndpoint D true (n+1) c
  have hBot := shufflePrismEndpoint D false (n+1) c
  have hSide := congrArg (fun z => (chainMap ℤ ℤ (downProduct (D := D))).f (n+1) z)
    (rawPrismChain_component D n (boundary ℤ ℤ D n c))
  exact (congrArg₂ (fun x y : Chains ℤ (Cylinder D) (n+1) => x + -y)
    (congrArg₂ Sub.sub hTop hBot) hSide.symm).trans (sub_eq_add_neg _ _).symm

theorem singularPrism_boundary_zero (D : TopCat.{v}) (c : Chains ℤ D 0) :
    boundary ℤ ℤ (Cylinder D) 0 (prismChain ℤ 0 c) =
      endpointSingularChain D true 0 c - endpointSingularChain D false 0 c := by
  let T := TopCat.of LiftedInterval.{v}
  have hb := P202.EilenbergZilber.boundary_shuffle_zero_right ℤ T D 0
    (Finsupp.single positiveInterval 1) c
  rw [positiveInterval_boundary, TensorProduct.sub_tmul, map_sub] at hb
  have hd := congrArg (fun f => f (rawPrismChain ℤ 0 c))
    ((chainMap ℤ ℤ (downProduct (D := D))).comm 1 0)
  change boundary ℤ ℤ (Cylinder D) 0 (prismChain ℤ 0 c) =
    (chainMap ℤ ℤ (downProduct (D := D))).f 0
      (boundary ℤ ℤ (productSpace T D) 0 (rawPrismChain ℤ 0 c)) at hd
  rw [hd, rawPrismChain_component D]
  change (chainMap ℤ ℤ (downProduct (D := D))).f 0
      (boundary ℤ ℤ (productSpace T D) 0 (shuffleComponent ℤ T D 1 0
        (Finsupp.single positiveInterval 1 ⊗ₜ[ℤ] c))) = _
  rw [hb, map_sub]
  exact congrArg₂ Sub.sub (shufflePrismEndpoint D true 0 c) (shufflePrismEndpoint D false 0 c)

private def cylinderTopMap {D F : TopCat.{v}} (f : D ⟶ F) : Cylinder D ⟶ Cylinder F :=
  TopCat.ofHom ⟨fun z => (z.1, f z.2), continuous_fst.prodMk (f.hom.continuous.comp continuous_snd)⟩

set_option maxHeartbeats 900000 in
/-- The chosen time-first chain operation is natural in the space it crosses. -/
theorem singularPrism_natural {D F : TopCat.{v}} (f : D ⟶ F) (n : ℕ)
    (c : Chains ℤ D n) :
    (chainMap ℤ ℤ (cylinderTopMap f)).f (n+1) (prismChain ℤ n c) =
      prismChain ℤ n ((chainMap ℤ ℤ f).f n c) := by
  let T := TopCat.of LiftedInterval.{v}
  let f' := productMap (𝟙 T) f
  have hm : downProduct (D := D) ≫ cylinderTopMap f =
    f' ≫ downProduct (D := F) := rfl
  have hcomp := congrArg (fun m => m.f (n+1) (rawPrismChain ℤ n c))
    (((chainFunctor ℤ ℤ).map_comp _ _).symm.trans
      (congrArg (chainFunctor ℤ ℤ).map hm) |>.trans ((chainFunctor ℤ ℤ).map_comp _ _))
  change (chainMap ℤ ℤ (cylinderTopMap f)).f (n+1) (prismChain ℤ n c) =
    (chainMap ℤ ℤ (downProduct (D := F))).f (n+1)
      ((chainMap ℤ ℤ f').f (n+1) (rawPrismChain ℤ n c)) at hcomp
  have hr : (chainMap ℤ ℤ f').f (n+1) (rawPrismChain ℤ n c) =
      rawPrismChain ℤ n ((chainMap ℤ ℤ f).f n c) := by
    rw [rawPrismChain_component D, rawPrismChain_component F,
      P202.ShuffleModel.castChains_natural]
    congr 1
    have h := LinearMap.congr_fun
      (P202.ShuffleModel.component_natural ℤ (𝟙 T) f 1 n)
      (Finsupp.single positiveInterval (1 : ℤ) ⊗ₜ[ℤ] c)
    change ((chainMap ℤ ℤ f').f (1+n)).hom
      (shuffleComponent ℤ T D 1 n (Finsupp.single positiveInterval 1 ⊗ₜ[ℤ] c)) =
      shuffleComponent ℤ T F 1 n
        (TensorProduct.map ((chainMap ℤ ℤ (𝟙 T)).f 1).hom ((chainMap ℤ ℤ f).f n).hom
          (Finsupp.single positiveInterval 1 ⊗ₜ[ℤ] c)) at h
    rw [TensorProduct.map_tmul] at h
    have hid : ((chainMap ℤ ℤ (𝟙 T)).f 1).hom (Finsupp.single positiveInterval 1) =
        Finsupp.single positiveInterval 1 := by
      exact congrArg (fun k => (k.f 1).hom (Finsupp.single positiveInterval 1))
        ((chainFunctor ℤ ℤ).map_id T)
    rw [hid] at h
    exact h
  rw [hcomp, hr]
  rfl

open CategoryTheory.Limits

private def singularPrismLinear (D : TopCat.{v}) (n : ℕ) :
    Chains ℤ D n →ₗ[ℤ] Chains ℤ (Cylinder D) (n+1) :=
  ((chainMap ℤ ℤ (downProduct (D := D))).f (n+1)).hom.comp
    ((castChains ℤ (by omega : 1+n=n+1)).comp
      ((shuffleComponent ℤ (TopCat.of LiftedInterval.{v}) D 1 n).comp
        (TensorProduct.mk ℤ _ _ (Finsupp.single positiveInterval 1))))

private theorem singularPrismLinear_apply (D : TopCat.{v}) (n : ℕ) (c : Chains ℤ D n) :
    singularPrismLinear D n c = prismChain ℤ n c := by
  unfold prismChain
  rw [rawPrismChain_component D]
  rfl

/-- A prism of a singular chain in a subspace remains in the swept subspace.
This condition descends the oriented shuffle to actual relative chain groups. -/
def relativeSingularPrism {P Q : Pair.{v}} (f : Cylinder P.space ⟶ Q.space)
    (hf : ∀ t (x : P.sub), f (t, x.val) ∈ Q.subspace) (n : ℕ) :
    (relativeComplex (chainFunctor ℤ ℤ) P).X n ⟶
      (relativeComplex (chainFunctor ℤ ℤ) Q).X (n+1) := by
  let K := chainFunctor.{0,0,v} ℤ ℤ
  let f' : Cylinder P.sub ⟶ Q.sub :=
    TopCat.ofHom ⟨fun z => ⟨f (z.1,z.2.val), hf z.1 z.2⟩,
      (f.hom.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let F : (K.obj P.space).X n ⟶ (K.obj Q.space).X (n+1) :=
    ModuleCat.ofHom (singularPrismLinear P.space n) ≫ (K.map f).f (n+1)
  refine (degreeQuotientIso K P n).hom ≫
    cokernel.desc ((inclusion K P).f n) (F ≫ (projection K Q).f (n+1)) ?_
  have h : cylinderTopMap P.inclusion ≫ f = f' ≫ Q.inclusion := rfl
  have h' : (K.map (cylinderTopMap P.inclusion)).f (n+1) ≫
        (K.map f).f (n+1) = (K.map f').f (n+1) ≫ (inclusion K Q).f (n+1) := by
    exact (congrArg (fun k => k.f (n+1))
      (((K.map_comp _ _).symm.trans (congrArg K.map h)).trans (K.map_comp _ _)))
  have hzero : (inclusion K Q).f (n+1) ≫ (projection K Q).f (n+1) = 0 :=
    congrArg (fun k => k.f (n+1)) (cokernel.condition (inclusion K Q))
  have hn : (inclusion K P).f n ≫ ModuleCat.ofHom (singularPrismLinear P.space n) =
      ModuleCat.ofHom (singularPrismLinear P.sub n) ≫
        (K.map (cylinderTopMap P.inclusion)).f (n+1) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change singularPrismLinear P.space n ((chainMap ℤ ℤ P.inclusion).f n c) =
      (chainMap ℤ ℤ (cylinderTopMap P.inclusion)).f (n+1)
        (singularPrismLinear P.sub n c)
    rw [singularPrismLinear_apply, singularPrismLinear_apply]
    exact (singularPrism_natural P.inclusion n c).symm
  unfold F
  rw [← Category.assoc, ← Category.assoc, hn, Category.assoc]
  simp only [Category.assoc, reassoc_of% h', hzero, comp_zero]

theorem relativeSingularPrism_projection {P Q : Pair.{v}} (f : Cylinder P.space ⟶ Q.space)
    (hf : ∀ t (x : P.sub), f (t, x.val) ∈ Q.subspace) (n : ℕ) :
    (projection (chainFunctor ℤ ℤ) P).f n ≫ relativeSingularPrism f hf n =
      ModuleCat.ofHom (singularPrismLinear P.space n) ≫
        (chainMap ℤ ℤ f).f (n+1) ≫ (projection (chainFunctor ℤ ℤ) Q).f (n+1) := by
  unfold relativeSingularPrism
  rw [← Category.assoc]
  let K := chainFunctor.{0,0,v} ℤ ℤ
  let F := HomologicalComplex.eval (ModuleCat.{v} ℤ) (ComplexShape.down ℕ) n
  have h := PreservesCokernel.π_iso_hom F (inclusion K P)
  change ((projection K P).f n ≫ (degreeQuotientIso K P n).hom) = _ at h
  have hh : (projection K P).f n ≫ (degreeQuotientIso K P n).hom =
      cokernel.π ((inclusion K P).f n) := h
  rw [hh, cokernel.π_desc, Category.assoc]

private abbrev ordinaryPrismComponent {P Q : Pair.{v}} (f : Cylinder P.space ⟶ Q.space)
    (hf : ∀ t (x : P.sub), f (t, x.val) ∈ Q.subspace) (n : ℕ) :
    (ordinary ℤ ℤ P).X (n : ℤ) ⟶ (ordinary ℤ ℤ Q).X ((n+1 : ℕ) : ℤ) :=
  (ordinaryDegreeIso ℤ ℤ P n).hom ≫ relativeSingularPrism f hf n ≫
    (ordinaryDegreeIso ℤ ℤ Q (n+1)).inv

private theorem ordinaryPrismComponent_apply {P Q : Pair.{v}} (f : Cylinder P.space ⟶ Q.space)
    (hf : ∀ t (x : P.sub), f (t, x.val) ∈ Q.subspace)
    (n : ℕ) (c : Chains ℤ P.space n) :
    ordinaryPrismComponent f hf n (PrismLift.quotientChain ℤ P n c) =
      PrismLift.quotientChain ℤ Q (n+1) ((chainMap ℤ ℤ f).f (n+1) (prismChain ℤ n c)) := by
  have h := congrArg (fun m => m c) (relativeSingularPrism_projection f hf n)
  change relativeSingularPrism f hf n ((projection (chainFunctor ℤ ℤ) P).f n c) =
    (projection (chainFunctor ℤ ℤ) Q).f (n+1)
      ((chainMap ℤ ℤ f).f (n+1) (singularPrismLinear P.space n c)) at h
  rw [singularPrismLinear_apply] at h
  change (ordinaryDegreeIso ℤ ℤ Q (n+1)).inv
    (relativeSingularPrism f hf n ((ordinaryDegreeIso ℤ ℤ P n).hom
      ((ordinaryDegreeIso ℤ ℤ P n).inv ((projection (chainFunctor ℤ ℤ) P).f n c)))) = _
  rw [Iso.inv_hom_id_apply, h]
  rfl

private theorem quotientChain_surjective (P : Pair.{v}) (n : ℕ) :
    Function.Surjective (PrismLift.quotientChain ℤ P n) :=
  ((ordinaryDegreeIso ℤ ℤ P n).symm.toLinearEquiv.surjective).comp
    ((ModuleCat.epi_iff_surjective ((projection (chainFunctor ℤ ℤ) P).f n)).mp inferInstance)

private theorem ordinaryPrismComponent_natural {P Q P' Q' : Pair.{v}}
    (f : Cylinder P.space ⟶ Q.space) (f' : Cylinder P'.space ⟶ Q'.space)
    (hf : ∀ t (x : P.sub), f (t, x.val) ∈ Q.subspace)
    (hf' : ∀ t (x : P'.sub), f' (t, x.val) ∈ Q'.subspace)
    (m : P ⟶ P') (k : Q ⟶ Q')
    (hsq : cylinderTopMap m.map ≫ f' = f ≫ k.map) (n : ℕ) :
    (integralRelativeFunctor.map m).f (n : ℤ) ≫ ordinaryPrismComponent f' hf' n =
      ordinaryPrismComponent f hf n ≫ (integralRelativeFunctor.map k).f ((n+1 : ℕ) : ℤ) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨c, rfl⟩ := quotientChain_surjective P n x
  change ordinaryPrismComponent f' hf' n
      ((relativeMap (ordinaryFunctor ℤ ℤ) m).f (n : ℤ) (PrismLift.quotientChain ℤ P n c)) =
    (relativeMap (ordinaryFunctor ℤ ℤ) k).f ((n+1 : ℕ) : ℤ)
        (ordinaryPrismComponent f hf n (PrismLift.quotientChain ℤ P n c))
  rw [P202.RelativeFundamentalClass.PrismLift.quotientChain_naturality, ordinaryPrismComponent_apply,
    ordinaryPrismComponent_apply, P202.RelativeFundamentalClass.PrismLift.quotientChain_naturality]
  apply congrArg (PrismLift.quotientChain ℤ Q' (n+1))
  rw [← singularPrism_natural]
  have h := ((chainFunctor ℤ ℤ).map_comp _ _).symm.trans
    ((congrArg (chainFunctor ℤ ℤ).map hsq).trans ((chainFunctor ℤ ℤ).map_comp _ _))
  exact congrArg (fun l => l.f (n+1) (prismChain ℤ n c)) h

private theorem ordinaryPrismComponent_boundary {P Q : Pair.{v}}
    (f : Cylinder P.space ⟶ Q.space)
    (hf : ∀ t (x : P.sub), f (t, x.val) ∈ Q.subspace)
    (e : Bool → (P ⟶ Q))
    (he : ∀ b, insertEndpoint P.space b ≫ f = (e b).map) (n : ℕ)
    (x : (ordinary ℤ ℤ P).X ((n+1 : ℕ) : ℤ)) :
    (ordinary ℤ ℤ Q).d ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ)
      (ordinaryPrismComponent f hf (n+1) x) =
    (relativeMap (ordinaryFunctor ℤ ℤ) (e true)).f ((n+1 : ℕ) : ℤ) x -
    (relativeMap (ordinaryFunctor ℤ ℤ) (e false)).f ((n+1 : ℕ) : ℤ) x -
    ordinaryPrismComponent f hf n ((ordinary ℤ ℤ P).d ((n+1 : ℕ) : ℤ) (n : ℤ) x) := by
  obtain ⟨c, rfl⟩ := quotientChain_surjective P (n+1) x
  change _ = (relativeMap (ordinaryFunctor ℤ ℤ) (e true)).f ((n+1 : ℕ) : ℤ) _ -
    (relativeMap (ordinaryFunctor ℤ ℤ) (e false)).f ((n+1 : ℕ) : ℤ) _ - _
  rw [ordinaryPrismComponent_apply, P202.RelativeFundamentalClass.PrismLift.quotientChain_boundary,
    P202.RelativeFundamentalClass.PrismLift.quotientChain_boundary, ordinaryPrismComponent_apply,
    P202.RelativeFundamentalClass.PrismLift.quotientChain_naturality,
    P202.RelativeFundamentalClass.PrismLift.quotientChain_naturality]
  have hd := congrArg (fun m => m (prismChain ℤ (n+1) c))
    ((chainMap ℤ ℤ f).comm (n+2) (n+1))
  change boundary ℤ ℤ Q.space (n+1) ((chainMap ℤ ℤ f).f (n+2) (prismChain ℤ (n+1) c)) =
    (chainMap ℤ ℤ f).f (n+1) (boundary ℤ ℤ (Cylinder P.space) (n+1) (prismChain ℤ (n+1) c)) at hd
  have he' (b : Bool) : (chainMap ℤ ℤ f).f (n+1) (endpointSingularChain P.space b (n+1) c) =
      (chainMap ℤ ℤ (e b).map).f (n+1) c :=
    congrArg (fun g => g.f (n+1) c) (((chainFunctor ℤ ℤ).map_comp _ _).symm.trans
      (congrArg (chainFunctor ℤ ℤ).map (he b)))
  rw [hd, singularPrism_boundary, map_sub, map_sub, he', he']
  change _ = _
  unfold PrismLift.quotientChain
  simp only [map_sub]

private theorem ordinaryPrismComponent_boundary_zero {P Q : Pair.{v}}
    (f : Cylinder P.space ⟶ Q.space)
    (hf : ∀ t (x : P.sub), f (t, x.val) ∈ Q.subspace)
    (e : Bool → (P ⟶ Q))
    (he : ∀ b, insertEndpoint P.space b ≫ f = (e b).map)
    (x : (ordinary ℤ ℤ P).X (0 : ℤ)) :
    (ordinary ℤ ℤ Q).d (1 : ℤ) (0 : ℤ) (ordinaryPrismComponent f hf 0 x) =
      (relativeMap (ordinaryFunctor ℤ ℤ) (e true)).f ((0 : ℕ) : ℤ) x -
      (relativeMap (ordinaryFunctor ℤ ℤ) (e false)).f ((0 : ℕ) : ℤ) x := by
  obtain ⟨c, rfl⟩ := quotientChain_surjective P 0 x
  change _ = (relativeMap (ordinaryFunctor ℤ ℤ) (e true)).f ((0 : ℕ) : ℤ) _ -
    (relativeMap (ordinaryFunctor ℤ ℤ) (e false)).f ((0 : ℕ) : ℤ) _
  rw [ordinaryPrismComponent_apply]
  change (ordinary ℤ ℤ Q).d ((0+1 : ℕ) : ℤ) ((0 : ℕ) : ℤ) _ = _
  rw [P202.RelativeFundamentalClass.PrismLift.quotientChain_boundary Q 0 _,
    P202.RelativeFundamentalClass.PrismLift.quotientChain_naturality (e true) 0 c,
    P202.RelativeFundamentalClass.PrismLift.quotientChain_naturality (e false) 0 c]
  have hd := congrArg (fun m => m (prismChain ℤ 0 c))
    ((chainMap ℤ ℤ f).comm 1 0)
  change boundary ℤ ℤ Q.space 0 ((chainMap ℤ ℤ f).f 1 (prismChain ℤ 0 c)) =
    (chainMap ℤ ℤ f).f 0 (boundary ℤ ℤ (Cylinder P.space) 0 (prismChain ℤ 0 c)) at hd
  have he' (b : Bool) : (chainMap ℤ ℤ f).f 0 (endpointSingularChain P.space b 0 c) =
      (chainMap ℤ ℤ (e b).map).f 0 c :=
    congrArg (fun g => g.f 0 c) (((chainFunctor ℤ ℤ).map_comp _ _).symm.trans
      (congrArg (chainFunctor ℤ ℤ).map (he b)))
  rw [hd, singularPrism_boundary_zero, map_sub, he', he']
  unfold PrismLift.quotientChain
  simp only [map_sub]

end SingularPrism

section SkeletalBoundary

open P202Specs.ChainLES

variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E,Y)) {G : Type w} [Group G]
  (a : G →* deck p) [CWStructure Y] (A : Subcomplex Y)

/-- Evaluate the actual cellular differential by lifting a cycle to its
skeleton, taking its boundary, and projecting from the preceding stage. -/
theorem cellularBoundary_on_representative (n : ℕ)
    (z : (layer p a A (n+1)).X ((n+1 : ℕ) : ℤ))
    (hz : (layer p a A (n+1)).d ((n+1 : ℕ) : ℤ) (n : ℤ) z = 0)
    (c : (filtration p a A (n+2)).X ((n+1 : ℕ) : ℤ))
    (hc : (cellularSequence p a A (n+1)).g.f ((n+1 : ℕ) : ℤ) c = z)
    (x : (filtration p a A (n+1)).X (n : ℤ))
    (hx : (cellularSequence p a A (n+1)).f.f (n : ℤ) x =
      (filtration p a A (n+2)).d ((n+1 : ℕ) : ℤ) (n : ℤ) c)
    (hxcycle : (filtration p a A (n+1)).d (n : ℤ) ((ComplexShape.down ℤ).next (n : ℤ)) x = 0) :
    boundaryAt p a A n (cycleClass (layer p a A (n+1)) (n : ℤ) (by simp) z hz) =
      homologyMap (cellularSequence p a A n).g (n : ℤ)
        (cycleClass (filtration p a A (n+1)) ((ComplexShape.down ℤ).next (n : ℤ)) rfl x hxcycle) := by
  have h := CoverHomology.cellularExact p a A (n+1)
  change (cellularConnecting p a A n ≫ homologyMap (cellularSequence p a A n).g (n : ℤ)) _ = _
  rw [cellularConnecting, dite_eq_left h]
  exact congrArg (fun y => homologyMap (cellularSequence p a A n).g (n : ℤ) y)
    ((P202.ChainLES.module_lift _ h).2.1 _ _ (by simp) z hz c hc x hx hxcycle)

private lemma prism_skeletal (t : I) (n : ℕ) {y : Y} (hy : y ∈ skeletonLT Y n) :
    (t,y) ∈ skeletonLT (Cylinder Y) (n+1) := by
  rcases interval_cases t with h0 | h1 | ht
  · subst t
    exact endpoint_skeletal false (n+1) ((skeletonLT_subset Y (Nat.le_succ n)) hy)
  · subst t
    exact endpoint_skeletal true (n+1) ((skeletonLT_subset Y (Nat.le_succ n)) hy)
  · obtain ⟨m,hm,hm'⟩ := mem_iUnion₂.mp hy
    obtain ⟨c,hc⟩ := mem_iUnion.mp hm'
    refine mem_iUnion₂.mpr ⟨m+1, Nat.succ_lt_succ hm,
      mem_iUnion.mpr ⟨CylinderCell.prism m c, ?_⟩⟩
    rw [openCell_prism]
    exact ⟨⟨ht.1,ht.2⟩,hc⟩


variable (B : Subcomplex (Cylinder Y))

private def sweepToStage (n : ℕ) :
    Cylinder (stagePair p (skeletonLT Y n) A.carrier).space ⟶
      (stagePair (cylinderCover p) (skeletonLT (Cylinder Y) (n+1)) B.carrier).space :=
  TopCat.ofHom ⟨fun z => ⟨(z.1, z.2.val), prism_skeletal z.1 n z.2.property⟩,
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

private lemma sweepToStage_subspace (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier)
    (n : ℕ) (t : I) (x : (stagePair p (skeletonLT Y n) A.carrier).sub) :
    sweepToStage p A B n (t,x.val) ∈
      (stagePair (cylinderCover p) (skeletonLT (Cylinder Y) (n+1)) B.carrier).subspace :=
  hB t (p x.val.val) x.property

private def stagePrismIntegral (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier)
    (k n : ℕ) :
    (ordinary ℤ ℤ (stagePair p (skeletonLT Y k) A.carrier)).X (n : ℤ) ⟶
      (ordinary ℤ ℤ (stagePair (cylinderCover p) (skeletonLT (Cylinder Y) (k+1)) B.carrier)).X
        ((n+1 : ℕ) : ℤ) :=
  ordinaryPrismComponent (sweepToStage p A B k) (sweepToStage_subspace p A B hB k) n


private def stagePrism (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier)
    (k n : ℕ) :
    (filtration p a A k).X (n : ℤ) ⟶
      (filtration (cylinderCover p) (cylinderAction p a) B (k+1)).X ((n+1 : ℕ) : ℤ) :=
  representedMap (stagePrismIntegral p A B hB k n) (fun q => by
    let S := skeletonLT Y k
    let S' := skeletonLT (Cylinder Y) (k+1)
    let d := (stageAction p a S A.carrier q).asHom
    let d' := (stageAction (cylinderCover p) (cylinderAction p a) S' B.carrier q).asHom
    exact ordinaryPrismComponent_natural (sweepToStage p A B k) (sweepToStage p A B k)
      (sweepToStage_subspace p A B hB k) (sweepToStage_subspace p A B hB k) d d' rfl n)

private theorem stagePrism_natural
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (k n : ℕ) :
    (cellularSequence p a A k).f.f (n : ℤ) ≫ stagePrism p a A B hB (k+1) n =
      stagePrism p a A B hB k n ≫
        (cellularSequence (cylinderCover p) (cylinderAction p a) B (k+1)).f.f ((n+1 : ℕ) : ℤ) := by
  let m := stageInclusion p (skeletonLT_subset Y (Nat.le_succ k)) A.carrier
  let k' := stageInclusion (cylinderCover p) (skeletonLT_subset (Cylinder Y) (Nat.le_succ (k+1))) B.carrier
  have h := ordinaryPrismComponent_natural (sweepToStage p A B k) (sweepToStage p A B (k+1))
    (sweepToStage_subspace p A B hB k) (sweepToStage_subspace p A B hB (k+1)) m k' rfl n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact congrArg (fun m => m x) h

open CategoryTheory.Limits

private def layerPrism (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier)
    (k n : ℕ) :
    (layer p a A k).X (n : ℤ) ⟶
      (layer (cylinderCover p) (cylinderAction p a) B (k+1)).X ((n+1 : ℕ) : ℤ) := by
  let F := HomologicalComplex.eval (ModuleCat.{v} ℤ[G]) (ComplexShape.down ℤ) (n : ℤ)
  let S := cellularSequence p a A k
  let T := cellularSequence (cylinderCover p) (cylinderAction p a) B (k+1)
  refine (PreservesCokernel.iso F S.f).hom ≫
    cokernel.desc (S.f.f (n : ℤ)) (stagePrism p a A B hB (k+1) n ≫ T.g.f ((n+1 : ℕ) : ℤ)) ?_
  rw [← Category.assoc, stagePrism_natural p a A B hB k n, Category.assoc]
  have h := congrArg (fun f => f.f ((n+1 : ℕ) : ℤ)) T.zero
  change T.f.f ((n+1 : ℕ) : ℤ) ≫ T.g.f ((n+1 : ℕ) : ℤ) = 0 at h
  rw [h, comp_zero]

private theorem layerPrism_projection
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (k n : ℕ) :
    (cellularSequence p a A k).g.f (n : ℤ) ≫ layerPrism p a A B hB k n =
      stagePrism p a A B hB (k+1) n ≫
        (cellularSequence (cylinderCover p) (cylinderAction p a) B (k+1)).g.f ((n+1 : ℕ) : ℤ) := by
  let F := HomologicalComplex.eval (ModuleCat.{v} ℤ[G]) (ComplexShape.down ℤ) (n : ℤ)
  let S := cellularSequence p a A k
  unfold layerPrism
  rw [← Category.assoc]
  have h := PreservesCokernel.π_iso_hom F S.f
  change S.g.f (n : ℤ) ≫ (PreservesCokernel.iso F S.f).hom = _ at h
  have hh : S.g.f (n : ℤ) ≫ (PreservesCokernel.iso F S.f).hom = cokernel.π (S.f.f (n : ℤ)) := h
  rw [hh, cokernel.π_desc]


private abbrev cylinderStageStep (k : ℕ) :
    filtration (cylinderCover p) (cylinderAction p a) B k ⟶
      filtration (cylinderCover p) (cylinderAction p a) B (k+1) :=
  (cellularSequence (cylinderCover p) (cylinderAction p a) B k).f

private theorem stagePrism_boundary
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (k n : ℕ)
    (x : (filtration p a A k).X ((n+1 : ℕ) : ℤ)) :
    (filtration (cylinderCover p) (cylinderAction p a) B (k+1)).d
      ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) (stagePrism p a A B hB k (n+1) x) =
    (cylinderStageStep p a B k).f ((n+1 : ℕ) : ℤ)
      (endpointStageMap p a A B hB true k |>.f ((n+1 : ℕ) : ℤ) <| x) -
    (cylinderStageStep p a B k).f ((n+1 : ℕ) : ℤ)
      (endpointStageMap p a A B hB false k |>.f ((n+1 : ℕ) : ℤ) <| x) -
    stagePrism p a A B hB k n ((filtration p a A k).d ((n+1 : ℕ) : ℤ) (n : ℤ) x) := by
  let m := stageInclusion (cylinderCover p)
    (skeletonLT_subset (Cylinder Y) (Nat.le_succ k)) B.carrier
  let e := fun b => endpointPairMap p A B hB b k ≫ m
  have h := ordinaryPrismComponent_boundary (sweepToStage p A B k)
    (sweepToStage_subspace p A B hB k) e (fun _ => rfl) n x
  have he (b : Bool) := congrArg (fun f => f.f ((n+1 : ℕ) : ℤ) x)
    (integralRelativeFunctor.map_comp (endpointPairMap p A B hB b k) m)
  exact h.trans (congrArg (fun z => z -
      stagePrism p a A B hB k n ((filtration p a A k).d ((n+1 : ℕ) : ℤ) (n : ℤ) x))
    (congrArg₂ Sub.sub (he true) (he false)))

private theorem stagePrism_boundary_zero
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (k : ℕ)
    (x : (filtration p a A k).X (0 : ℤ)) :
    (filtration (cylinderCover p) (cylinderAction p a) B (k+1)).d
      (1 : ℤ) (0 : ℤ) (stagePrism p a A B hB k 0 x) =
    (cylinderStageStep p a B k).f (0 : ℤ)
      (endpointStageMap p a A B hB true k |>.f (0 : ℤ) <| x) -
    (cylinderStageStep p a B k).f (0 : ℤ)
      (endpointStageMap p a A B hB false k |>.f (0 : ℤ) <| x) := by
  let m := stageInclusion (cylinderCover p)
    (skeletonLT_subset (Cylinder Y) (Nat.le_succ k)) B.carrier
  let e := fun b => endpointPairMap p A B hB b k ≫ m
  have h := ordinaryPrismComponent_boundary_zero (sweepToStage p A B k)
    (sweepToStage_subspace p A B hB k) e (fun _ => rfl) x
  have he (b : Bool) := congrArg (fun f => f.f (0 : ℤ) x)
    (integralRelativeFunctor.map_comp (endpointPairMap p A B hB b k) m)
  exact h.trans (congrArg₂ Sub.sub (he true) (he false))

private theorem layerPrism_boundary
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (k n : ℕ)
    (x : (layer p a A k).X ((n+1 : ℕ) : ℤ)) :
    (layer (cylinderCover p) (cylinderAction p a) B (k+1)).d
      ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) (layerPrism p a A B hB k (n+1) x) =
      -layerPrism p a A B hB k n ((layer p a A k).d ((n+1 : ℕ) : ℤ) (n : ℤ) x) := by
  let S := cellularSequence p a A k
  let T := cellularSequence (cylinderCover p) (cylinderAction p a) B (k+1)
  obtain ⟨y,rfl⟩ := (CoverHomology.cellularExact p a A k ((n+1 : ℕ) : ℤ)).moduleCat_surjective_g x
  have hL (m : ℕ) (z : S.X₂.X (m : ℤ)) :=
    congrArg (fun f => f z) (layerPrism_projection p a A B hB k m)
  have hT := congrArg (fun f => f.f ((n+1 : ℕ) : ℤ)) T.zero
  have hT' (z : T.X₁.X ((n+1 : ℕ) : ℤ)) : T.g.f ((n+1 : ℕ) : ℤ) (T.f.f ((n+1 : ℕ) : ℤ) z) = 0 :=
    congrArg (fun f => f z) hT
  have hgS := congrArg (fun f => f y) (S.g.comm ((n+1 : ℕ) : ℤ) (n : ℤ))
  have hgT := congrArg (fun f => f (stagePrism p a A B hB (k+1) (n+1) y))
    (T.g.comm ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ))
  have hL' (m : ℕ) (z : S.X₂.X (m : ℤ)) :
      layerPrism p a A B hB k m (S.g.f (m : ℤ) z) =
        T.g.f ((m+1 : ℕ) : ℤ) (stagePrism p a A B hB (k+1) m z) := hL m z
  have hS' : S.X₃.d ((n+1 : ℕ) : ℤ) (n : ℤ) (S.g.f ((n+1 : ℕ) : ℤ) y) =
      S.g.f (n : ℤ) (S.X₂.d ((n+1 : ℕ) : ℤ) (n : ℤ) y) := hgS
  have hTd (u : T.X₂.X ((n+2 : ℕ) : ℤ)) :
      T.X₃.d ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) (T.g.f ((n+2 : ℕ) : ℤ) u) =
        T.g.f ((n+1 : ℕ) : ℤ) (T.X₂.d ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) u) :=
    congrArg (fun f => f u) (T.g.comm ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ))
  change T.X₃.d ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ)
      (layerPrism p a A B hB k (n+1) (S.g.f ((n+1 : ℕ) : ℤ) y)) =
    -layerPrism p a A B hB k n (S.X₃.d ((n+1 : ℕ) : ℤ) (n : ℤ) (S.g.f ((n+1 : ℕ) : ℤ) y))
  have hb : T.X₂.d ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) (stagePrism p a A B hB (k+1) (n+1) y) =
      T.f.f ((n+1 : ℕ) : ℤ) ((endpointStageMap p a A B hB true (k+1)).f ((n+1 : ℕ) : ℤ) y) -
      T.f.f ((n+1 : ℕ) : ℤ) ((endpointStageMap p a A B hB false (k+1)).f ((n+1 : ℕ) : ℤ) y) -
      (show T.X₂.X ((n+1 : ℕ) : ℤ) from
        stagePrism p a A B hB (k+1) n (S.X₂.d ((n+1 : ℕ) : ℤ) (n : ℤ) y)) :=
    stagePrism_boundary p a A B hB (k+1) n y
  rw [hL' (n+1), hTd, hb, map_sub, map_sub, hT', hT', sub_self, zero_sub, hS', hL' n]

private theorem layerPrism_boundary_zero
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (k : ℕ)
    (x : (layer p a A k).X (0 : ℤ)) :
    (layer (cylinderCover p) (cylinderAction p a) B (k+1)).d
      (1 : ℤ) (0 : ℤ) (layerPrism p a A B hB k 0 x) = 0 := by
  let S := cellularSequence p a A k
  let T := cellularSequence (cylinderCover p) (cylinderAction p a) B (k+1)
  obtain ⟨y,rfl⟩ := (CoverHomology.cellularExact p a A k 0).moduleCat_surjective_g x
  have hL := congrArg (fun f => f y) (layerPrism_projection p a A B hB k 0)
  have hT := congrArg (fun f => f.f (0 : ℤ)) T.zero
  have hT' (z : T.X₁.X (0 : ℤ)) : T.g.f 0 (T.f.f 0 z) = 0 := congrArg (fun f => f z) hT
  have hgT := congrArg (fun f => f (stagePrism p a A B hB (k+1) 0 y)) (T.g.comm 1 0)
  change layerPrism p a A B hB k 0 (S.g.f 0 y) =
    T.g.f 1 (stagePrism p a A B hB (k+1) 0 y) at hL
  have hgT' : T.X₃.d 1 0 (T.g.f 1 (stagePrism p a A B hB (k+1) 0 y)) =
      T.g.f 0 (T.X₂.d 1 0 (stagePrism p a A B hB (k+1) 0 y)) := hgT
  change T.X₃.d 1 0 (layerPrism p a A B hB k 0 (S.g.f 0 y)) = 0
  have hb : T.X₂.d 1 0 (stagePrism p a A B hB (k+1) 0 y) =
      T.f.f 0 ((endpointStageMap p a A B hB true (k+1)).f 0 y) -
      T.f.f 0 ((endpointStageMap p a A B hB false (k+1)).f 0 y) :=
    stagePrism_boundary_zero p a A B hB (k+1) y
  rw [hL, hgT', hb, map_sub, hT', hT', sub_self]


private abbrev prismLayer (k : ℕ) :=
  layer (cylinderCover p) (cylinderAction p a) B (k+1)

private lemma nextNatCast (n : ℕ) : (ComplexShape.down ℤ).next (n : ℤ) = (n : ℤ)-1 :=
  ComplexShape.next_eq' _ (by simp)

private lemma prevNatCast (n : ℕ) : (ComplexShape.down ℤ).prev (n : ℤ) = ((n+1 : ℕ) : ℤ) :=
  ComplexShape.prev_eq' _ (by simp)

private def layerPrismScAtSucc
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (k n : ℕ) :
    (layer p a A k).sc' ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) (n : ℤ) ⟶
      (prismLayer p a B k).sc' ((n+3 : ℕ) : ℤ) ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) := by
  refine ShortComplex.homMk (-layerPrism p a A B hB k (n+2)) (layerPrism p a A B hB k (n+1))
    (-layerPrism p a A B hB k n) ?_ ?_
  · rw [Preadditive.neg_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := layerPrism_boundary p a A B hB k (n+1) x
    change -(prismLayer p a B k).d ((n+3 : ℕ) : ℤ) ((n+2 : ℕ) : ℤ)
        (layerPrism p a A B hB k (n+2) x) =
      layerPrism p a A B hB k (n+1) ((layer p a A k).d ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) x)
    exact (congrArg Neg.neg h).trans (neg_neg _)
  · rw [Preadditive.comp_neg]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact layerPrism_boundary p a A B hB k n

private def layerPrismScAtZero
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (k : ℕ) :
    (layer p a A k).sc' (1 : ℤ) 0 (-1) ⟶ (prismLayer p a B k).sc' (2 : ℤ) 1 0 := by
  refine ShortComplex.homMk (-layerPrism p a A B hB k 1) (layerPrism p a A B hB k 0) 0 ?_ ?_
  · rw [Preadditive.neg_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := layerPrism_boundary p a A B hB k 0 x
    change -(prismLayer p a B k).d (2 : ℤ) 1 (layerPrism p a A B hB k 1 x) =
      layerPrism p a A B hB k 0 ((layer p a A k).d (1 : ℤ) 0 x)
    exact (congrArg Neg.neg h).trans (neg_neg _)
  · rw [comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact layerPrism_boundary_zero p a A B hB k

private def layerPrismSc
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (k : ℕ) :
    ∀ n : ℕ, (layer p a A k).sc (n : ℤ) ⟶ (prismLayer p a B k).sc ((n+1 : ℕ) : ℤ)
  | 0 =>
    ((layer p a A k).isoSc' (1 : ℤ) 0 (-1) (prevNatCast 0) ((nextNatCast 0).trans (by norm_num))).hom ≫
      layerPrismScAtZero p a A B hB k ≫
      ((prismLayer p a B k).isoSc' (2 : ℤ) 1 0 (prevNatCast 1) ((nextNatCast 1).trans (by norm_num))).inv
  | n+1 =>
    ((layer p a A k).isoSc' ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) (n : ℤ)
      (prevNatCast (n+1)) ((nextNatCast (n+1)).trans (by simp))).hom ≫
      layerPrismScAtSucc p a A B hB k n ≫
      ((prismLayer p a B k).isoSc' ((n+3 : ℕ) : ℤ) ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ)
        (prevNatCast (n+2)) ((nextNatCast (n+2)).trans (by omega))).inv

private lemma layerPrismSc_middle
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (k n : ℕ) :
    (layerPrismSc p a A B hB k n).τ₂ = layerPrism p a A B hB k n := by
  cases n <;> simp [layerPrismSc, layerPrismScAtZero, layerPrismScAtSucc] <;> exact Category.id_comp _

/-- The time-first prism induces a group-ring-linear map between the
homology of the specified skeletal quotients, raising degree by one. -/
def prismCellularMap
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (n : ℕ) :
    ChainsAt p a A n ⟶ CylinderChainsAt p a B (n+1) :=
  ShortComplex.homologyMap (layerPrismSc p a A B hB n n)

private lemma prismCellularMap_cycle
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier) (n : ℕ)
    (z : (layer p a A n).cycles (n : ℤ)) :
    ∃ z' : (prismLayer p a B n).cycles ((n+1 : ℕ) : ℤ),
      (prismLayer p a B n).iCycles ((n+1 : ℕ) : ℤ) z' =
        layerPrism p a A B hB n n ((layer p a A n).iCycles (n : ℤ) z) ∧
      (prismLayer p a B n).homologyπ ((n+1 : ℕ) : ℤ) z' =
        prismCellularMap p a A B hB n ((layer p a A n).homologyπ (n : ℤ) z) := by
  let f := layerPrismSc p a A B hB n n
  refine ⟨ShortComplex.cyclesMap f z, ?_, ?_⟩
  · have h := congrArg (fun g => g z) (ShortComplex.cyclesMap_i f)
    change _ = f.τ₂ ((layer p a A n).iCycles (n : ℤ) z) at h
    have hτ₂ : f.τ₂ = _ := layerPrismSc_middle p a A B hB n n
    exact h.trans (congrArg (fun g => g ((layer p a A n).iCycles (n : ℤ) z)) hτ₂)
  · exact (congrArg (fun g => g z) (ShortComplex.homologyπ_naturality f)).symm


private lemma cyclesMap_inclusion {R : Type w} [Ring R]
    {K L : ChainComplex (ModuleCat.{v} R) ℤ} (f : K ⟶ L) (i : ℤ) (z : K.cycles i) :
    L.iCycles i (cyclesMap f i z) = f.f i (K.iCycles i z) :=
  congrArg (fun m => m z) (cyclesMap_i f i)

private lemma cyclesMap_class {R : Type w} [Ring R]
    {K L : ChainComplex (ModuleCat.{v} R) ℤ} (f : K ⟶ L) (i : ℤ) (z : K.cycles i) :
    L.homologyπ i (cyclesMap f i z) = homologyMap f i (K.homologyπ i z) :=
  (congrArg (fun m => m z) (homologyπ_naturality f i)).symm

private lemma cycleClass_of_cycle {R : Type w} [Ring R] (K : ChainComplex (ModuleCat.{v} R) ℤ)
    (i j : ℤ) (h : (ComplexShape.down ℤ).next i = j) (z : K.cycles i)
    (hz : K.d i j (K.iCycles i z) = 0) :
    cycleClass K j h (K.iCycles i z) hz = K.homologyπ i z := by
  apply congrArg (fun t => K.homologyπ i t)
  apply (ModuleCat.mono_iff_injective (K.iCycles i)).mp inferInstance
  exact i_cyclesMk K _ j h hz

private lemma cellularBoundary_of_cycles (n : ℕ)
    (z : (layer p a A (n+1)).cycles ((n+1 : ℕ) : ℤ))
    (w : (filtration p a A (n+2)).X ((n+1 : ℕ) : ℤ))
    (u : (filtration p a A (n+1)).X (n : ℤ))
    (hu : (cellularSequence p a A (n+1)).f.f (n : ℤ) u =
      (filtration p a A (n+2)).d ((n+1 : ℕ) : ℤ) (n : ℤ) w)
    (hw : (cellularSequence p a A (n+1)).g.f ((n+1 : ℕ) : ℤ) w =
      (layer p a A (n+1)).iCycles ((n+1 : ℕ) : ℤ) z) :
    ∃ j : (layer p a A n).cycles (n : ℤ),
      (layer p a A n).iCycles (n : ℤ) j = (cellularSequence p a A n).g.f (n : ℤ) u ∧
      (layer p a A n).homologyπ (n : ℤ) j =
        boundaryAt p a A n ((layer p a A (n+1)).homologyπ ((n+1 : ℕ) : ℤ) z) := by
  let S := cellularSequence p a A (n+1)
  let L := layer p a A (n+1)
  let i : ℤ := (n+1 : ℕ)
  let j : ℤ := n
  let k := (ComplexShape.down ℤ).next j
  have hSE := shortExact_of_degreewise_shortExact S (CoverHomology.cellularExact p a A (n+1))
  have hu' : S.X₁.d j k u = 0 := hSE.d_eq_zero_of_f_eq_d_apply i j w u hu k
  have hz : L.d i j (L.iCycles i z) = 0 := congrArg (fun f => f z) (L.iCycles_d i j)
  let y := S.X₁.cyclesMk u k rfl hu'
  let g := (cellularSequence p a A n).g
  refine ⟨cyclesMap g j y, ?_, ?_⟩
  · exact (cyclesMap_inclusion g j y).trans
      (congrArg (fun t => g.f j t) (i_cyclesMk S.X₁ u k rfl hu'))
  · have h := cellularBoundary_on_representative p a A n (L.iCycles i z) hz w hw u hu hu'
    have he := cycleClass_of_cycle L i j (ComplexShape.next_eq' _ (by simp [i,j])) z hz
    rw [he] at h
    exact (cyclesMap_class g j y).trans h.symm

private lemma cellularBoundary_lift (n : ℕ)
    (z : (layer p a A (n+1)).cycles ((n+1 : ℕ) : ℤ)) :
    ∃ (w : (filtration p a A (n+2)).X ((n+1 : ℕ) : ℤ))
      (u : (filtration p a A (n+1)).X (n : ℤ)),
      (cellularSequence p a A (n+1)).g.f ((n+1 : ℕ) : ℤ) w =
        (layer p a A (n+1)).iCycles ((n+1 : ℕ) : ℤ) z ∧
      (cellularSequence p a A (n+1)).f.f (n : ℤ) u =
        (filtration p a A (n+2)).d ((n+1 : ℕ) : ℤ) (n : ℤ) w := by
  let L := layer p a A (n+1)
  let i : ℤ := (n+1 : ℕ)
  let j : ℤ := n
  have hz : L.d i j (L.iCycles i z) = 0 := congrArg (fun f => f z) (L.iCycles_d i j)
  obtain ⟨w,hw,u,hu,_⟩ := P202.ChainLES.lifts_exist _
    (CoverHomology.cellularExact p a A (n+1)) i j (by simp [i,j]) (L.iCycles i z) hz
  exact ⟨w,u,hw,hu.1⟩


set_option maxHeartbeats 1500000 in
/-- The actual skeletal connecting map on a positive-time prism. -/
theorem prismCellularMap_boundary
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier)
    (n : ℕ) (x : ChainsAt p a A (n+1)) :
    boundaryAt (cylinderCover p) (cylinderAction p a) B (n+1)
      (prismCellularMap p a A B hB (n+1) x) =
      endpointCellularMap p a A B hB true (n+1) x -
      endpointCellularMap p a A B hB false (n+1) x -
      prismCellularMap p a A B hB n (boundaryAt p a A n x) := by
  let p' := cylinderCover p
  let a' := cylinderAction p a
  let i : ℤ := (n+1 : ℕ)
  let j : ℤ := n
  let L := layer p a A (n+1)
  let T := layer p' a' B (n+1)
  let pr := (cellularSequence p' a' B (n+1)).g
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ i)).mp inferInstance x
  obtain ⟨w,u,hw,hu⟩ := cellularBoundary_lift p a A n z
  obtain ⟨y,hy,hy'⟩ := cellularBoundary_of_cycles p a A n z w u hu hw
  obtain ⟨z',hz',hz''⟩ := prismCellularMap_cycle p a A B hB (n+1) z
  obtain ⟨y',hy₁,hy₂⟩ := prismCellularMap_cycle p a A B hB n y
  let w' := stagePrism p a A B hB (n+2) (n+1) w
  let e (b : Bool) : (filtration p' a' B (n+2)).X i :=
    (endpointStageMap p a A B hB b (n+2)).f i w
  let u' : (filtration p' a' B (n+2)).X i := e true - e false - stagePrism p a A B hB (n+1) n u
  have hw' : (cellularSequence p' a' B (n+2)).g.f ((n+2 : ℕ) : ℤ) w' =
      (layer p' a' B (n+2)).iCycles ((n+2 : ℕ) : ℤ) z' :=
    (congrArg (fun f => f w) (layerPrism_projection p a A B hB (n+1) (n+1))).symm.trans
      ((congrArg (fun t => layerPrism p a A B hB (n+1) (n+1) t) hw).trans hz'.symm)
  have hside :
      (cylinderStageStep p a B (n+2)).f i (stagePrism p a A B hB (n+1) n u) =
        stagePrism p a A B hB (n+2) n ((filtration p a A (n+2)).d i j w) :=
    (congrArg (fun f => f u) (stagePrism_natural p a A B hB (n+1) n)).symm.trans
      (congrArg (fun t => stagePrism p a A B hB (n+2) n t) hu)
  have hu' : (cylinderStageStep p a B (n+2)).f i u' =
      (filtration p' a' B (n+3)).d ((n+2 : ℕ) : ℤ) i w' := by
    dsimp only [u']
    rw [map_sub, map_sub, hside]
    exact (stagePrism_boundary p a A B hB (n+2) n w).symm
  obtain ⟨v,hv,hv'⟩ := cellularBoundary_of_cycles p' a' B (n+1) z' w' u' hu' hw'
  let Z (b : Bool) : T.cycles i := cyclesMap (endpointLayerMap p a A B hB b (n+1)) i z
  have hend (b : Bool) : pr.f i (e b) = T.iCycles i (Z b) := by
    have h := congrArg (fun f => f.f i w) (endpointLayerMap_projection p a A B hB b (n+1))
    change (endpointLayerMap p a A B hB b (n+1)).f i
        ((cellularSequence p a A (n+1)).g.f i w) = pr.f i (e b) at h
    rw [hw] at h
    exact h.symm.trans (cyclesMap_inclusion (endpointLayerMap p a A B hB b (n+1)) i z).symm
  have hside' : pr.f i (stagePrism p a A B hB (n+1) n u) = T.iCycles i y' :=
    (congrArg (fun f => f u) (layerPrism_projection p a A B hB n n)).symm.trans
      ((congrArg (fun t => layerPrism p a A B hB n n t) hy.symm).trans hy₁.symm)
  have hv'' : v = Z true - Z false - y' := by
    apply (ModuleCat.mono_iff_injective (T.iCycles i)).mp inferInstance
    change T.iCycles i v = T.iCycles i (Z true - Z false - y')
    change T.iCycles i v = pr.f i u' at hv
    rw [hv, map_sub, map_sub]
    dsimp only [u']
    rw [map_sub, map_sub, hend, hend, hside']
  have h := hv'
  change T.homologyπ i v = boundaryAt p' a' B (n+1)
    ((layer p' a' B (n+2)).homologyπ ((n+2 : ℕ) : ℤ) z') at h
  rw [hv'', map_sub, map_sub] at h
  have hclass (b : Bool) :
      T.homologyπ i (Z b) = endpointCellularMap p a A B hB b (n+1) x :=
    (cyclesMap_class (endpointLayerMap p a A B hB b (n+1)) i z).trans
      (congrArg (fun t => endpointCellularMap p a A B hB b (n+1) t) hz)
  rw [hclass, hclass, hy₂, hy', hz'', hz] at h
  exact h.symm


open PrismLift (quotientChain)
open PrismLiftGeneric (prismChain)

private lemma ordinaryProjection_of_chain (P : Pair.{v}) (n : ℕ) (c : Chains ℤ P.space n) :
    (projection (ordinaryFunctor ℤ ℤ) P).f (n : ℤ)
      ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv c) = quotientChain ℤ P n c := by
  apply (ModuleCat.mono_iff_injective (ordinaryDegreeIso ℤ ℤ P n).hom).mp inferInstance
  rw [P202.RelativeFundamentalClass.PrismLift.quotientChain_coordinates]
  have h := congrArg (fun f => f ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv c))
    (P202.RelativeSingularChains.ordinary_degree ℤ ℤ P n)
  change _ = (projection (chainFunctor ℤ ℤ) P).f n
    ((ordinaryNonnegativeIso ℤ ℤ P.space n).hom ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv c)) at h
  rw [Iso.inv_hom_id_apply] at h
  exact h

private lemma ordinaryMap_of_chain {X Y : TopCat.{v}} (f : X ⟶ Y) (n : ℕ) (c : Chains ℤ X n) :
    ((ordinaryFunctor ℤ ℤ).map f).f (n : ℤ) ((ordinaryNonnegativeIso ℤ ℤ X n).inv c) =
      (ordinaryNonnegativeIso ℤ ℤ Y n).inv ((chainMap ℤ ℤ f).f n c) := by
  have h : ((ordinaryFunctor ℤ ℤ).map f).f (n : ℤ) =
      (ordinaryNonnegativeIso ℤ ℤ X n).hom ≫ (chainMap ℤ ℤ f).f n ≫
        (ordinaryNonnegativeIso ℤ ℤ Y n).inv :=
    extendMap_f (chainMap ℤ ℤ f) (degreeEmbedding 0) (by change (0 : ℤ) + n = n; simp)
  rw [h]
  have he := (ordinaryNonnegativeIso ℤ ℤ X n).inv_hom_id_apply c
  exact congrArg (fun x => (ordinaryNonnegativeIso ℤ ℤ Y n).inv ((chainMap ℤ ℤ f).f n x)) he

private lemma characteristicCycle (n : ℕ) (c : Cell Y n) (L : C(Disk n,E))
    (hL : p.comp L = characteristic Y n c)
    (ω : relativeHomology ℤ ℤ (referenceDiskPair.{v} n) (n : ℤ))
    (x : ChainsAt p a A n) (hx : IsCharacteristicClass p a A n c L hL ω x)
    (d : Chains ℤ (referenceDiskPair.{v} n).space n)
    (hd : (ordinary ℤ ℤ (referenceDiskPair.{v} n)).d (n : ℤ)
      ((ComplexShape.down ℤ).next (n : ℤ)) (quotientChain ℤ (referenceDiskPair.{v} n) n d) = 0)
    (hω : cycleClass (ordinary ℤ ℤ (referenceDiskPair.{v} n))
      ((ComplexShape.down ℤ).next (n : ℤ)) rfl (quotientChain ℤ (referenceDiskPair.{v} n) n d) hd = ω) :
    ∃ z : (layer p a A n).cycles (n : ℤ),
      (layer p a A n).iCycles (n : ℤ) z =
        (cellularSequence p a A n).g.f (n : ℤ)
          (quotientChain ℤ (stagePair p (skeletonLT Y (n+1)) A.carrier) n
            ((chainMap ℤ ℤ (characteristicToStage p A n c L hL)).f n d)) ∧
      (layer p a A n).homologyπ (n : ℤ) z = x := by
  let D := referenceDiskPair.{v} n
  let f := characteristicToStage p A n c L hL
  obtain ⟨F,hF,hc⟩ := hx
  let t := (ordinary ℤ ℤ D).cyclesMk (quotientChain ℤ D n d)
    ((ComplexShape.down ℤ).next (n : ℤ)) rfl hd
  obtain ⟨z,hz,hz'⟩ := hc t hω
  refine ⟨z, ?_, hz'⟩
  have h := hF (n : ℤ) ((ordinaryNonnegativeIso ℤ ℤ D.space n).inv d)
  change (layer p a A n).iCycles (n : ℤ) z =
    F.f (n : ℤ) ((ordinary ℤ ℤ D).iCycles (n : ℤ) t) at hz
  have ht : (ordinary ℤ ℤ D).iCycles (n : ℤ) t = quotientChain ℤ D n d :=
    i_cyclesMk (ordinary ℤ ℤ D) _ _ rfl hd
  rw [ordinaryMap_of_chain, ordinaryProjection_of_chain, ordinaryProjection_of_chain] at h
  exact hz.trans ((congrArg (fun t => F.f (n : ℤ) t) ht).trans h)


set_option maxHeartbeats 1400000 in
/-- The prism map carries an oriented characteristic class to the actual
prism chart of that same lift, with the positive time-first orientation. -/
theorem prismCellularMap_characteristic
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier)
    (n : ℕ) (c : Cell Y n) (L : C(Disk n,E))
    (hL : p.comp L = characteristic Y n c)
    (g : DiskOrientation.{v} n) (g' : DiskOrientation.{v} (n+1))
    (hg : IsPositivePrismOrientation n g g') (x : ChainsAt p a A n)
    (hx : IsCharacteristicClass p a A n c L hL (g 1) x) :
    IsCharacteristicClass (cylinderCover p) (cylinderAction p a) B (n+1)
      (CylinderCell.prism n c) (prismLift L) (prismLift_projects p c L hL) (g' 1)
      (prismCellularMap p a A B hB n x) := by
  let p' := cylinderCover p
  let a' := cylinderAction p a
  let c' := CylinderCell.prism n c
  let L' := prismLift L
  let hL' := prismLift_projects p c L hL
  let i : ℤ := n
  let j : ℤ := (n+1 : ℕ)
  let U := referenceDiskPair.{v} (n+1)
  let P := referencePrismPair.{v} n
  let V := stagePair p' (skeletonLT (Cylinder Y) (n+2)) B.carrier
  let S := stagePair p (skeletonLT Y (n+1)) A.carrier
  let F := characteristicToStage p A n c L hL
  let F' := characteristicToStage p' B (n+1) c' L' hL'
  let v := referencePrismIso.{v} n
  obtain ⟨d,hd,hg₀,hp,hg₁⟩ := hg
  obtain ⟨z,hz,hz'⟩ := characteristicCycle p a A n c L hL (g 1) x hx d hd hg₀
  obtain ⟨q,hq,hq'⟩ := prismCellularMap_cycle p a A B hB n z
  let d' : Chains ℤ U.space (n+1) := (chainMap ℤ ℤ v.inv.map).f (n+1) (prismChain ℤ n d)
  let D := relativeMap (ordinaryFunctor ℤ ℤ) v.inv
  have hD : D.f j (quotientChain ℤ P (n+1) (prismChain ℤ n d)) = quotientChain ℤ U (n+1) d' :=
    P202.RelativeFundamentalClass.PrismLift.quotientChain_naturality v.inv (n+1) _
  have hj : (ComplexShape.down ℤ).next j = i := ComplexShape.next_eq' _ (by simp [i,j])
  have hpd : (ordinary ℤ ℤ U).d j i (quotientChain ℤ U (n+1) d') = 0 := by
    rw [← hD]
    have h := congrArg (fun f => f (quotientChain ℤ P (n+1) (prismChain ℤ n d))) (D.comm j i)
    change (ordinary ℤ ℤ U).d j i (D.f j _) = D.f i ((ordinary ℤ ℤ P).d j i _) at h
    rw [h, hp, map_zero]
  have hpd' : (ordinary ℤ ℤ U).d j ((ComplexShape.down ℤ).next j)
      (quotientChain ℤ U (n+1) d') = 0 := by
    rw [hj]
    exact hpd
  have hc' : cycleClass (ordinary ℤ ℤ U) ((ComplexShape.down ℤ).next j) rfl
      (quotientChain ℤ U (n+1) d') hpd' = g' 1 := by
    let W := (relativeHomologyFunctor ℤ ℤ j).mapIso v
    have h := P202.RelativeFundamentalClass.PrismLift.cycleClass_map D hj
      (quotientChain ℤ P (n+1) (prismChain ℤ n d)) hp
    have hpD : (ordinary ℤ ℤ U).d j i (D.f j (quotientChain ℤ P (n+1) (prismChain ℤ n d))) = 0 := by
      rw [hD]
      exact hpd
    have h' := P202.RelativeFundamentalClass.PrismLift.cycleClass_congr (ordinary ℤ ℤ U) hj
      _ _ hpD hpd hD
    have hJ (k : ℤ) (hki : (ComplexShape.down ℤ).next j = k)
        (hh : (ordinary ℤ ℤ U).d j k (quotientChain ℤ U (n+1) d') = 0) :
        cycleClass (ordinary ℤ ℤ U) k hki (quotientChain ℤ U (n+1) d') hh =
          cycleClass (ordinary ℤ ℤ U) ((ComplexShape.down ℤ).next j) rfl
            (quotientChain ℤ U (n+1) d') hpd' := by
      subst k
      rfl
    have h'' := (h.trans h').trans (hJ i hj hpd)
    change W.inv (cycleClass (ordinary ℤ ℤ P) i hj _ hp) = _ at h''
    rw [hg₁] at h''
    change W.inv (W.hom (g' 1)) = _ at h''
    rw [Iso.hom_inv_id_apply] at h''
    exact h''.symm
  let x' := CoverHomology.characteristicClass p' a' B (n+1) c' L' hL' (g' 1)
  have hx' := CoverHomology.characteristicClass_spec p' a' B (n+1) c' L' hL' (g' 1)
  obtain ⟨q',hq₁,hq₂⟩ := characteristicCycle p' a' B (n+1) c' L' hL' (g' 1) x' hx' d'
    hpd' hc'
  have hGeom : cylinderTopMap F ≫ sweepToStage p A B (n+1) = v.inv.map ≫ F' := by
    have h₁ : v.hom.map ≫ (cylinderTopMap F ≫ sweepToStage p A B (n+1)) = F' := rfl
    have h₂ : v.inv.map ≫ v.hom.map = 𝟙 P.space :=
      congrArg (fun f : P ⟶ P => f.map) v.inv_hom_id
    rw [← h₁, ← Category.assoc, h₂, Category.id_comp]
  have hGeomChain :
      (chainMap ℤ ℤ (sweepToStage p A B (n+1))).f (n+1)
        (prismChain ℤ n ((chainMap ℤ ℤ F).f n d)) = (chainMap ℤ ℤ F').f (n+1) d' := by
    rw [← singularPrism_natural]
    have h := ((chainFunctor ℤ ℤ).map_comp _ _).symm.trans
      ((congrArg (chainFunctor ℤ ℤ).map hGeom).trans ((chainFunctor ℤ ℤ).map_comp _ _))
    exact congrArg (fun f => f.f (n+1) (prismChain ℤ n d)) h
  let s : (filtration p a A (n+1)).X i := quotientChain ℤ S n ((chainMap ℤ ℤ F).f n d)
  have hstage : stagePrism p a A B hB (n+1) n s =
      quotientChain ℤ V (n+1) ((chainMap ℤ ℤ F').f (n+1) d') :=
    (ordinaryPrismComponent_apply (sweepToStage p A B (n+1))
      (sweepToStage_subspace p A B hB (n+1)) n ((chainMap ℤ ℤ F).f n d)).trans
        (congrArg (quotientChain ℤ V (n+1)) hGeomChain)
  have he : q = q' := by
    apply (ModuleCat.mono_iff_injective ((layer p' a' B (n+1)).iCycles j)).mp inferInstance
    change _ = (cellularSequence p' a' B (n+1)).g.f j
      (quotientChain ℤ V (n+1) ((chainMap ℤ ℤ F').f (n+1) d')) at hq₁
    have ht := congrArg (fun f => f s) (layerPrism_projection p a A B hB n n)
    change layerPrism p a A B hB n n ((cellularSequence p a A n).g.f i s) =
      (cellularSequence p' a' B (n+1)).g.f j (stagePrism p a A B hB (n+1) n s) at ht
    exact hq.trans ((congrArg (fun x => layerPrism p a A B hB n n x) hz).trans
      (ht.trans ((congrArg (fun e => (cellularSequence p' a' B (n+1)).g.f j e) hstage).trans hq₁.symm)))
  have hfinal : prismCellularMap p a A B hB n x = x' :=
    (congrArg (fun z => prismCellularMap p a A B hB n z) hz'.symm).trans
      (hq'.symm.trans ((congrArg (fun z => (layer p' a' B (n+1)).homologyπ j z) he).trans hq₂))
  exact hfinal.symm ▸ hx'


set_option maxHeartbeats 1200000 in
/-- The one-dimensional prism has the terminal endpoint minus the initial endpoint. -/
theorem prismCellularMap_boundary_zero
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier)
    (x : ChainsAt p a A 0) :
    boundaryAt (cylinderCover p) (cylinderAction p a) B 0
      (prismCellularMap p a A B hB 0 x) =
      endpointCellularMap p a A B hB true 0 x - endpointCellularMap p a A B hB false 0 x := by
  let p' := cylinderCover p
  let a' := cylinderAction p a
  let S := cellularSequence p a A 0
  let T := layer p' a' B 0
  let pr := (cellularSequence p' a' B 0).g
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (S.X₃.homologyπ (0 : ℤ))).mp inferInstance x
  obtain ⟨w,hw⟩ := (CoverHomology.cellularExact p a A 0 (0 : ℤ)).moduleCat_surjective_g
    (S.X₃.iCycles (0 : ℤ) z)
  obtain ⟨z',hz',hz''⟩ := prismCellularMap_cycle p a A B hB 0 z
  let w' := stagePrism p a A B hB 1 0 w
  let e (b : Bool) : (filtration p' a' B 1).X (0 : ℤ) := (endpointStageMap p a A B hB b 1).f 0 w
  let u' := e true - e false
  have hw' : (cellularSequence p' a' B 1).g.f (1 : ℤ) w' = (layer p' a' B 1).iCycles (1 : ℤ) z' :=
    (congrArg (fun f => f w) (layerPrism_projection p a A B hB 0 0)).symm.trans
      ((congrArg (fun t => layerPrism p a A B hB 0 0 t) hw).trans hz'.symm)
  have hu' : (cylinderStageStep p a B 1).f (0 : ℤ) u' =
      (filtration p' a' B 2).d (1 : ℤ) (0 : ℤ) w' := by
    dsimp only [u']
    rw [map_sub]
    exact (stagePrism_boundary_zero p a A B hB 1 w).symm
  obtain ⟨v,hv,hv'⟩ := cellularBoundary_of_cycles p' a' B 0 z' w' u' hu' hw'
  let Z (b : Bool) : T.cycles 0 := cyclesMap (endpointLayerMap p a A B hB b 0) 0 z
  have hend (b : Bool) : pr.f 0 (e b) = T.iCycles 0 (Z b) := by
    have h := congrArg (fun f => f.f (0 : ℤ) w) (endpointLayerMap_projection p a A B hB b 0)
    change (endpointLayerMap p a A B hB b 0).f 0 (S.g.f 0 w) = pr.f 0 (e b) at h
    change S.g.f (0 : ℤ) w = _ at hw
    rw [hw] at h
    exact h.symm.trans (cyclesMap_inclusion (endpointLayerMap p a A B hB b 0) 0 z).symm
  have hv'' : v = Z true - Z false := by
    apply (ModuleCat.mono_iff_injective (T.iCycles 0)).mp inferInstance
    change T.iCycles 0 v = T.iCycles 0 (Z true - Z false)
    change T.iCycles 0 v = pr.f 0 u' at hv
    rw [hv, map_sub]
    dsimp only [u']
    rw [map_sub, hend, hend]
  have h := hv'
  change T.homologyπ 0 v = boundaryAt p' a' B 0 ((layer p' a' B 1).homologyπ 1 z') at h
  change (layer p' a' B 1).homologyπ 1 z' = prismCellularMap p a A B hB 0 (S.X₃.homologyπ 0 z) at hz''
  rw [hv'', map_sub, hz'', hz] at h
  have hclass (b : Bool) : T.homologyπ 0 (Z b) = endpointCellularMap p a A B hB b 0 x :=
    (cyclesMap_class (endpointLayerMap p a A B hB b 0) 0 z).trans
      (congrArg (fun t => endpointCellularMap p a A B hB b 0 t) hz)
  rw [hclass, hclass] at h
  exact h.symm

private theorem endpointStageMap_zero
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier)
    (hE : ∀ (b : Bool) (y : Y), (endpoint b,y) ∈ B.carrier) (b : Bool) (k : ℕ) :
    endpointStageMap p a A B hB b k = 0 := by
  let P := stagePair p (skeletonLT Y k) A.carrier
  let Q := stagePair (cylinderCover p) (skeletonLT (Cylinder Y) k) B.carrier
  let m : P ⟶ Q := endpointPairMap p A B hB b k
  let f : P.space ⟶ Q.sub :=
    TopCat.ofHom ⟨fun z => ⟨m.map z, hE b (p z.val)⟩, m.map.hom.continuous.subtype_mk _⟩
  let K := ordinaryFunctor.{0,0,v} ℤ ℤ
  have h : integralRelativeFunctor.map m = 0 := by
    change relativeMap K m = 0
    apply (cancel_epi (projection K P)).mp
    rw [projection_map, comp_zero]
    have hm : m.map = f ≫ Q.inclusion := rfl
    rw [hm, Functor.map_comp, Category.assoc]
    rw [show K.map Q.inclusion ≫ projection K Q = 0 from cokernel.condition (inclusion K Q), comp_zero]
  ext i : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact congrArg (fun f => f.f i z) h

private theorem endpointCellularMap_zero
    (hB : ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier)
    (hE : ∀ (b : Bool) (y : Y), (endpoint b,y) ∈ B.carrier) (b : Bool) (n : ℕ) :
    endpointCellularMap p a A B hB b n = 0 := by
  have h : endpointLayerMap p a A B hB b n = 0 := by
    let : Epi (cellularSequence p a A n).g :=
      (shortExact_of_degreewise_shortExact _ (CoverHomology.cellularExact p a A n)).epi_g
    apply (cancel_epi (cellularSequence p a A n).g).mp
    rw [endpointLayerMap_projection, endpointStageMap_zero p a A B hB hE, zero_comp, comp_zero]
  unfold endpointCellularMap
  rw [h, homologyMap_zero]

end SkeletalBoundary


section Comparison

variable {Y : TopCat.{u}} {E : TopCat.{v}} (p : C(E,Y)) {G : Type w} [Group G]
  (a : G →* deck p) [CWStructure Y] (A : Subcomplex Y)
  (B : Subcomplex (Cylinder Y))

private abbrev SideContained := ∀ (t : I) (y : Y), y ∈ A.carrier → (t,y) ∈ B.carrier

private abbrev endHom (h : SideContained A B) (b : Bool) (n : ℕ) :
    ChainsAt p a A n →ₗ[ℤ[G]] CylinderChainsAt p a B n :=
  (endpointCellularMap p a A B h b n).hom

private abbrev prismHom (h : SideContained A B) (n : ℕ) :
    ChainsAt p a A n →ₗ[ℤ[G]] CylinderChainsAt p a B (n+1) :=
  (prismCellularMap p a A B h n).hom

private abbrev endpointCoordinates (h : SideContained A B) :
    (ChainsAt p a A 0 × ChainsAt p a A 0) →ₗ[ℤ[G]] CylinderChainsAt p a B 0 :=
  (endHom p a A B h false 0).coprod (endHom p a A B h true 0)

private abbrev prismCoordinates (h : SideContained A B) (n : ℕ) :
    (ChainsAt p a A (n+1) × ChainsAt p a A (n+1) × ChainsAt p a A n) →ₗ[ℤ[G]]
      CylinderChainsAt p a B (n+1) :=
  (endHom p a A B h false (n+1)).coprod
    ((endHom p a A B h true (n+1)).coprod (prismHom p a A B h n))

variable (K : ChartBases p a A)

private abbrev EndpointClass (n : ℕ) (b : Bool) (c : RelativeCell A n)
    (x : CylinderChainsAt p a B n) : Prop :=
  IsCharacteristicClass (cylinderCover p) (cylinderAction p a) B n
    (CylinderCell.horizontal n b c.val) (endpointLift b (K.lift n c))
    (endpointLift_projects p b c.val _ (K.projects n c)) (K.orientation n 1) x

private abbrev PrismClass (g : ∀ n, DiskOrientation.{v} (n+1))
    (n : ℕ) (c : RelativeCell A n) (x : CylinderChainsAt p a B (n+1)) : Prop :=
  IsCharacteristicClass (cylinderCover p) (cylinderAction p a) B (n+1)
    (CylinderCell.prism n c.val) (prismLift (K.lift n c))
    (prismLift_projects p c.val _ (K.projects n c)) (g n 1) x

private lemma endpointClass_eq {n : ℕ} {b : Bool} {c : RelativeCell A n}
    {x y : CylinderChainsAt p a B n} (hx : EndpointClass p a A B K n b c x)
    (hy : EndpointClass p a A B K n b c y) : x = y :=
  (characteristicClass_eq_of_spec (cylinderCover p) (cylinderAction p a) B n _ _ _ _ x hx).symm.trans
    (characteristicClass_eq_of_spec (cylinderCover p) (cylinderAction p a) B n _ _ _ _ y hy)

private lemma prismClass_eq {g : ∀ n, DiskOrientation.{v} (n+1)}
    {n : ℕ} {c : RelativeCell A n} {x y : CylinderChainsAt p a B (n+1)}
    (hx : PrismClass p a A B K g n c x) (hy : PrismClass p a A B K g n c y) : x = y :=
  (characteristicClass_eq_of_spec (cylinderCover p) (cylinderAction p a) B (n+1) _ _ _ _ x hx).symm.trans
    (characteristicClass_eq_of_spec (cylinderCover p) (cylinderAction p a) B (n+1) _ _ _ _ y hy)

private lemma endpoint_basis (h : SideContained A B) (n : ℕ) (b : Bool) (c : RelativeCell A n) :
    EndpointClass p a A B K n b c (endHom p a A B h b n (K.basis n c)) :=
  endpointCellularMap_characteristic p a A B h b n c.val _ (K.projects n c) _ _ (K.represents n c)

private lemma prism_basis (h : SideContained A B) (g : ∀ n, DiskOrientation.{v} (n+1))
    (hg : ∀ n, IsPositivePrismOrientation n (K.orientation n) (g n))
    (n : ℕ) (c : RelativeCell A n) :
    PrismClass p a A B K g n c (prismHom p a A B h n (K.basis n c)) :=
  prismCellularMap_characteristic p a A B h n c.val _ (K.projects n c) _ (g n) (hg n) _
    (K.represents n c)

private lemma endpointCoordinates_eq (h : SideContained A B)
    (e : (ChainsAt p a A 0 × ChainsAt p a A 0) ≃ₗ[ℤ[G]] CylinderChainsAt p a B 0)
    (he : ∀ c, EndpointClass p a A B K 0 false c (e (K.basis 0 c,0)) ∧
      EndpointClass p a A B K 0 true c (e (0,K.basis 0 c))) :
    e.toLinearMap = endpointCoordinates p a A B h := by
  apply ((K.basis 0).prod (K.basis 0)).ext
  rintro (c | c)
  · simp only [Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
      LinearMap.inl_apply, LinearMap.coprod_apply, map_zero, add_zero, LinearEquiv.coe_coe]
    exact endpointClass_eq p a A B K (he c).1 (endpoint_basis p a A B K h 0 false c)
  · simp only [Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
      LinearMap.inr_apply, LinearMap.coprod_apply, map_zero, zero_add, LinearEquiv.coe_coe]
    exact endpointClass_eq p a A B K (he c).2 (endpoint_basis p a A B K h 0 true c)

private lemma prismCoordinates_eq (h : SideContained A B)
    (g : ∀ n, DiskOrientation.{v} (n+1))
    (hg : ∀ n, IsPositivePrismOrientation n (K.orientation n) (g n)) (n : ℕ)
    (e : (ChainsAt p a A (n+1) × ChainsAt p a A (n+1) × ChainsAt p a A n) ≃ₗ[ℤ[G]]
      CylinderChainsAt p a B (n+1))
    (hb : ∀ c, EndpointClass p a A B K (n+1) false c (e (K.basis (n+1) c,0,0)))
    (ht : ∀ c, EndpointClass p a A B K (n+1) true c (e (0,K.basis (n+1) c,0)))
    (hc : ∀ c, PrismClass p a A B K g n c (e (0,0,K.basis n c))) :
    e.toLinearMap = prismCoordinates p a A B h n := by
  apply ((K.basis (n+1)).prod ((K.basis (n+1)).prod (K.basis n))).ext
  rintro (c | c | c)
  · simp only [Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
      LinearMap.coprod_apply, map_zero, add_zero, LinearEquiv.coe_coe]
    exact endpointClass_eq p a A B K (hb c) (endpoint_basis p a A B K h (n+1) false c)
  · simp only [Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.coprod_apply, map_zero, add_zero,
      zero_add, LinearEquiv.coe_coe]
    exact endpointClass_eq p a A B K (ht c) (endpoint_basis p a A B K h (n+1) true c)
  · simp only [Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
      LinearMap.coprod_apply, map_zero, zero_add, LinearEquiv.coe_coe]
    exact prismClass_eq p a A B K (hc c) (prism_basis p a A B K h g hg n c)


private lemma endpointBoundary_apply (h : SideContained A B) (b : Bool) (n : ℕ)
    (x : ChainsAt p a A (n+1)) :
    boundaryAt (cylinderCover p) (cylinderAction p a) B n (endHom p a A B h b (n+1) x) =
      endHom p a A B h b n (boundaryAt p a A n x) :=
  congrArg (fun f => f x) (endpointCellularMap_boundary p a A B h b n)

private lemma prismBoundary_apply (h : SideContained A B) (n : ℕ)
    (x : ChainsAt p a A (n+1)) :
    boundaryAt (cylinderCover p) (cylinderAction p a) B (n+1) (prismHom p a A B h (n+1) x) =
      endHom p a A B h true (n+1) x - endHom p a A B h false (n+1) x -
      prismHom p a A B h n (boundaryAt p a A n x) :=
  prismCellularMap_boundary p a A B h n x

private lemma prismBoundary_apply_zero (h : SideContained A B) (x : ChainsAt p a A 0) :
    boundaryAt (cylinderCover p) (cylinderAction p a) B 0 (prismHom p a A B h 0 x) =
      endHom p a A B h true 0 x - endHom p a A B h false 0 x :=
  prismCellularMap_boundary_zero p a A B h x

end Comparison

set_option maxHeartbeats 1600000 in
/-- The actual equivariant cellular differential of the cylinder, in the
order initial endpoint, terminal endpoint, and time-first prism. -/
theorem equivariantPrismDifferential : EquivariantPrismDifferential.{u,v,w} := by
  classical
  intro Y E p G _ a hp _ A B hB K g hg
  let h : SideContained A B := fun t y hy => hB.1.symm ▸ hy
  obtain ⟨e₀,h₀⟩ := equivariantEndpointCoordinates p a A B K hp hB
  have hh (n : ℕ) := equivariantPrismCoordinates p a A B K g hp hB n
  let e := fun n => (hh n).choose
  have he (n : ℕ) := (hh n).choose_spec
  have hzero := endpointCoordinates_eq p a A B K h e₀ h₀
  have hs (n : ℕ) := prismCoordinates_eq p a A B K h g hg n (e n)
    (he n).1 (he n).2.1 (he n).2.2
  have h₀' (b t : ChainsAt p a A 0) :
      e₀ (b,t) = endHom p a A B h false 0 b + endHom p a A B h true 0 t :=
    congrArg (fun f => f (b,t)) hzero
  have h' (n : ℕ) (b t : ChainsAt p a A (n+1)) (c : ChainsAt p a A n) :
      e n (b,t,c) =
        endHom p a A B h false (n+1) b +
          (endHom p a A B h true (n+1) t + prismHom p a A B h n c) :=
    congrArg (fun f => f (b,t,c)) (hs n)
  refine ⟨e₀, e, h₀, fun n c => ⟨(he n).1 c, (he n).2.1 c⟩,
    fun n c => (he n).2.2 c, ?_, ?_⟩
  · intro b t c
    rw [h', h₀', map_add, map_add, endpointBoundary_apply, endpointBoundary_apply,
      prismBoundary_apply_zero, map_sub, map_add]
    abel
  · intro n b t c
    rw [h', h', map_add, map_add, endpointBoundary_apply, endpointBoundary_apply,
      prismBoundary_apply, map_sub, map_add, map_neg]
    abel

set_option maxHeartbeats 1150000 in
/-- Relative to the two ends, only the shifted prism summands remain. -/
theorem equivariantRelativePrismChains : EquivariantRelativePrismChains.{u,v,w} := by
  classical
  intro Y E p G _ a hp _ A B hB K g hg
  let h : SideContained A B := fun t y hy => hB.1.symm ▸ (Or.inr (Or.inr hy))
  have hE (b : Bool) (y : Y) : (endpoint b,y) ∈ B.carrier := by
    rw [hB.1]
    cases b
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  obtain ⟨hzero, he⟩ := equivariantRelativePrismCoordinates p a A B K g hp hB
  let e := fun n => (he n).choose
  have he' (n : ℕ) := (he n).choose_spec
  have hm (n : ℕ) : (e n).toLinearMap = prismHom p a A B h n :=
    (K.basis n).ext fun c => prismClass_eq p a A B K (he' n c) (prism_basis p a A B K h g hg n c)
  have heq (n : ℕ) (c : ChainsAt p a A n) : e n c = prismHom p a A B h n c :=
    congrArg (fun f => f c) (hm n)
  refine ⟨e, hzero, he', ?_⟩
  intro n c
  rw [heq, heq, prismBoundary_apply, map_neg]
  have h0 := congrArg ModuleCat.Hom.hom (endpointCellularMap_zero p a A B h hE false (n+1))
  have h1 := congrArg ModuleCat.Hom.hom (endpointCellularMap_zero p a A B h hE true (n+1))
  change endHom p a A B h false (n+1) = 0 at h0
  change endHom p a A B h true (n+1) = 0 at h1
  rw [h0, h1]
  simp only [LinearMap.zero_apply, sub_self, zero_sub]

end KTheoryFoundations.EquivariantPrismChains
