import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_WhitneyB
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C04_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C05_05

namespace JointGeometry.GEO13

open Set Filter
open scoped Topology
open Specs.JointGeometry.GEO13_C04_02 (IsDefinableComponent)
open Specs.JointGeometry.GEO13_C05_05

open private dAnd dNot dFiniteAll from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private definable_range from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Injection
open private dRealClosure realCoordinateTopology from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SmoothPieces
open private dLinearMap full_iff_interior_real tangent_inter_open
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FaultCharts
open private definable_manifold_subset_dimension_le from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_WhitneyA
open private dimension_biUnion_lt from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_WhitneyB

noncomputable section

universe v w

local notation "Coords" => fun n : ℕ => Fin n → ℝ

variable {E : Expansion.{0,v,w} ℝ} {n p d : ℕ}

set_option maxHeartbeats 1000000

private theorem definable_difference {S T : Set (Coords n)}
    (hS : Definable E S) (hT : Definable E T) : Definable E (S \ T) :=
  dAnd hS (dNot hT)

private theorem definable_finite_union {ι : Type} (s : Finset ι)
    {B : ι → Set (Coords n)} (hB : ∀ i ∈ s, Definable E (B i)) :
    Definable E (⋃ i ∈ s, B i) := by
  classical
  have h := dNot (dFiniteAll (κ := ↥s) (fun i => dNot (hB i i.property)))
  convert h using 1
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, Subtype.forall, not_forall, not_not]
  rfl

private theorem closure_real_eq (S : Set (Coords n)) :
    closure S = @closure _ (Specs.JointGeometry.GEO13_RCF.coordinateTopology ℝ n) S :=
  congrArg (fun t => @closure _ t S) realCoordinateTopology

private theorem dimension_closure_lt (ho : IsOMinimal E) {S : Set (Coords n)}
    (hS : Definable E S) (h : intrinsicDimension E S < (d : WithBot ℕ)) :
    intrinsicDimension E (closure S) < (d : WithBot ℕ) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa only [closure_empty] using h
  · have hcl := (closure_dimension E ho hS hne).2
    rw [← closure_real_eq S] at hcl
    change Specs.JointGeometry.GEO13_Dimension.intrinsicDimension E (closure S) < _
    rwa [hcl]

private theorem dimension_frontier_lt (ho : IsOMinimal E) {S : Set (Coords n)}
    (hS : Definable E S) (hne : S.Nonempty) :
    intrinsicDimension E (closure S \ S) < intrinsicDimension E S := by
  have h := (closure_dimension E ho hS hne).1
  rwa [← closure_real_eq S] at h

-- The first-coordinate projection of a local graph contains an open neighborhood.
private theorem manifold_dimension (ho : IsOMinimal E) {S : Set (Coords n)}
    (hS : IsDefinableManifold E p d S) (hne : S.Nonempty) :
    intrinsicDimension E S = (d : WithBot ℕ) := by
  apply le_antisymm (definable_manifold_subset_dimension_le ho hS hS.1 Subset.rfl)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨e, U, f, W, hU, hf, hW, hxW, hgraph⟩ := hS.2.2.2 x hx
  let g : Coords d → Coords n := fun a => e.symm (a, f a)
  have hxg := (hgraph x hxW).mp hx
  have hgx : g (e x).1 = x := by
    change e.symm ((e x).1, f (e x).1) = x
    rw [← hxg.2, Prod.mk.eta, e.symm_apply_apply]
  have hgc : ContinuousOn g U :=
    e.symm.continuous.comp_continuousOn (continuousOn_id.prodMk hf.continuousOn)
  have hopen : IsOpen (U ∩ g ⁻¹' W) := hgc.isOpen_inter_preimage hU hW
  have hmem : (e x).1 ∈ U ∩ g ⁻¹' W := ⟨hxg.1, by simpa only [mem_preimage, hgx] using hxW⟩
  let A := (ContinuousLinearMap.fst ℝ (Coords d) (Coords (n - d))).comp e.toContinuousLinearMap
  have hA : DefinableMap E (fun z : S => A z.val) := dLinearMap hS.1 A.toLinearMap
  have hAr : Definable E (range (fun z : S => A z.val)) := definable_range hA
  have hr : U ∩ g ⁻¹' W ⊆ range (fun z : S => A z.val) := by
    intro a ha
    have hs : g a ∈ S := (hgraph _ ha.2).mpr (by simpa [g] using ha.1)
    exact ⟨⟨g a, hs⟩, by simp [A, g]⟩
  have hi : (interior (range (fun z : S => A z.val))).Nonempty :=
    ⟨_, (interior_maximal hr hopen) hmem⟩
  exact ((full_iff_interior_real ho hAr).2 hi).ge.trans
    (intrinsic_dimension_image E ho _ hA)

private theorem manifold_inter_open {S W : Set (Coords n)}
    (hS : IsDefinableManifold E p d S) (hW : IsOpen W)
    (hdef : Definable E (S ∩ W)) : IsDefinableManifold E p d (S ∩ W) := by
  refine ⟨hdef, hS.2.1, hS.2.2.1, ?_⟩
  intro x hx
  obtain ⟨e, U, f, V, hU, hf, hV, hxV, hgraph⟩ := hS.2.2.2 x hx.1
  refine ⟨e, U, f, V ∩ W, hU, hf, hV.inter hW, ⟨hxV, hx.2⟩, ?_⟩
  intro y hy
  exact ⟨fun h => (hgraph y hy.1).mp h.1, fun h => ⟨(hgraph y hy.1).mpr h, hy.2⟩⟩

private theorem good_inter_open {S T W : Set (Coords n)} {y : Coords n}
    (hW : IsOpen W) (hy : y ∈ W)
    (h : ¬ WhitneyAFault S T y ∧ ¬ WhitneyBFault S T y) :
    ¬ WhitneyAFault S (T ∩ W) y ∧ ¬ WhitneyBFault S (T ∩ W) y := by
  constructor
  · rintro ⟨hyT, x, L, hx, hp, hL⟩
    exact h.1 ⟨hyT.1, x, L, hx, hp, by
      change ¬ embeddedTangentSpace T y ≤ L
      change ¬ embeddedTangentSpace (T ∩ W) y ≤ L at hL
      rwa [tangent_inter_open hW hy] at hL⟩
  · rintro ⟨hyT, x, z, L, u, hx, hz, hp, hu⟩
    let z' : ℕ → T := fun k => ⟨(z k).val, (z k).property.1⟩
    exact h.2 ⟨hyT.1, x, z', L, u, hx, hz, hp, hu⟩

private structure Components (S : Set (Coords n)) (P : Finset (Set (Coords n))) : Prop where
  cover : (⋃ C ∈ P, C) = S
  subset : ∀ C ∈ P, C ⊆ S
  definable : ∀ C ∈ P, Definable E C
  connected : ∀ C ∈ P, IsConnected C
  relativelyOpen : ∀ C ∈ P, ∃ W, IsOpen W ∧ C = S ∩ W
  closure_subset : ∀ C ∈ P, S ∩ closure C ⊆ C
  eq_of_mem : ∀ C ∈ P, ∀ D ∈ P, ∀ ⦃y⦄, y ∈ C → y ∈ D → C = D

private theorem components_of_definable (ho : IsOMinimal E) {S : Set (Coords n)}
    (hS : Definable E S) : ∃ P, Components (E := E) S P := by
  classical
  obtain ⟨hfin, hdef, hcover⟩ := definable_components E ho S hS
  let P := hfin.toFinset
  have hP (C : Set (Coords n)) : C ∈ P ↔ IsDefinableComponent E S C :=
    hfin.mem_toFinset
  have hrep (C : Set (Coords n)) (hC : C ∈ P) :
      ∃ x : S, C = Subtype.val '' connectedComponent x :=
    (real_definable_components E ho S hS C).mp ((hP C).mp hC)
  have hsub (C : Set (Coords n)) (hC : C ∈ P) : C ⊆ S := by
    obtain ⟨x, rfl⟩ := hrep C hC
    rintro y ⟨z, _, rfl⟩
    exact z.property
  have hcl (C : Set (Coords n)) (hC : C ∈ P) : S ∩ closure C ⊆ C := by
    obtain ⟨x, rfl⟩ := hrep C hC
    intro y hy
    let z : S := ⟨y, hy.1⟩
    have hz : z ∈ closure (connectedComponent x) := closure_subtype.mpr hy.2
    exact ⟨z, isClosed_connectedComponent.closure_subset hz, rfl⟩
  have hcov : (⋃ C ∈ P, C) = S := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨C, hC, hx⟩ => hsub C hC hx, fun hx => by
      obtain ⟨C, ⟨hC, hxC⟩, _⟩ := hcover x hx
      exact ⟨C, (hP C).mpr hC, hxC⟩⟩
  have heq (C : Set (Coords n)) (hC : C ∈ P) (D : Set (Coords n)) (hD : D ∈ P)
      {y : Coords n} (hyC : y ∈ C) (hyD : y ∈ D) : C = D :=
    (hcover y (hsub C hC hyC)).unique ⟨(hP C).mp hC, hyC⟩ ⟨(hP D).mp hD, hyD⟩
  refine ⟨P, hcov, hsub, fun C hC => (hdef C ((hP C).mp hC)).1, ?_, ?_, hcl, heq⟩
  · intro C hC
    obtain ⟨x, rfl⟩ := hrep C hC
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  · intro C hC
    -- The other finitely many relatively closed components have relatively closed union.
    let Q := ⋃ D ∈ P.erase C, D
    refine ⟨(closure Q)ᶜ, isClosed_closure.isOpen_compl, ?_⟩
    have hother : S ∩ closure Q ⊆ Q := by
      intro y hy
      have hy' := hy.2
      rw [show closure Q = ⋃ D ∈ P.erase C, closure D from (P.erase C).closure_biUnion _] at hy'
      obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.mp hy'
      exact mem_iUnion₂.mpr ⟨D, hD, hcl D (Finset.mem_of_mem_erase hD) ⟨hy.1, hyD⟩⟩
    ext y
    constructor
    · intro hy
      refine ⟨hsub C hC hy, fun h => ?_⟩
      obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.mp (hother ⟨hsub C hC hy, h⟩)
      exact (Finset.ne_of_mem_erase hD) (heq D (Finset.mem_of_mem_erase hD) C hC hyD hy)
    · intro hy
      have hy' : y ∈ ⋃ D ∈ P, D := hcov.symm ▸ hy.1
      obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.mp hy'
      by_cases he : D = C
      · exact he ▸ hyD
      · exact (hy.2 (subset_closure (mem_iUnion₂.mpr ⟨D, Finset.mem_erase.mpr ⟨he, hD⟩, hyD⟩))).elim


private def stratumDim (E : Expansion.{0,v,w} ℝ) (S : Set (Coords n)) : ℕ :=
  (intrinsicDimension E S).unbotD 0

private theorem stratumDim_eq (ho : IsOMinimal E) {S : Set (Coords n)}
    (hS : IsDefinableManifold E p d S) (hne : S.Nonempty) :
    stratumDim E S = d := by
  simp [stratumDim, manifold_dimension ho hS hne]

private def Small (E : Expansion.{0,v,w} ℝ) (j : ℕ) (S : Set (Coords n)) : Prop :=
  Definable E S ∧ intrinsicDimension E S < (j : WithBot ℕ)

private theorem Small.empty (E : Expansion.{0,v,w} ℝ) (j : ℕ) :
    Small E j (∅ : Set (Coords n)) := by
  let := E.interpretation
  exact ⟨Set.definable_empty,
    by rw [intrinsicDimension_empty]; exact WithBot.bot_lt_coe _⟩

private theorem Small.biUnion {ι : Type} {B : ι → Set (Coords n)} {j : ℕ}
    (ho : IsOMinimal E) (s : Finset ι) (hB : ∀ i ∈ s, Small E j (B i)) :
    Small E j (⋃ i ∈ s, B i) :=
  ⟨definable_finite_union s (fun i hi => (hB i hi).1),
    dimension_biUnion_lt ho s B (fun i hi => (hB i hi).1) (fun i hi => (hB i hi).2)⟩

private theorem Small.union {S T : Set (Coords n)} {j : ℕ}
    (ho : IsOMinimal E) (hS : Small E j S) (hT : Small E j T) : Small E j (S ∪ T) := by
  have h := Small.biUnion (B := fun b : Bool => if b then S else T) ho Finset.univ
    (fun b _ => by
      cases b
      · exact hT
      · exact hS)
  have he : (⋃ b ∈ (Finset.univ : Finset Bool), if b then S else T) = S ∪ T := by
    ext x
    simp [Bool.exists_bool, or_comm]
  rwa [he] at h

private theorem compatible_piece {P : Finset (Set (Coords n))} {A S : Set (Coords n)}
    (hP : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → Disjoint S T)
    (hA : StratificationCompatible P A) (hS : S ∈ P) :
    S ⊆ A ∨ Disjoint S A := by
  obtain ⟨Q, hQ, rfl⟩ := hA
  by_cases hs : S ∈ Q
  · exact Or.inl (fun _ hx => mem_iUnion₂.mpr ⟨S, hs, hx⟩)
  · right
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.mp hx'
    exact Set.disjoint_left.mp (hP S hS T (hQ hT) (fun he => hs (he ▸ hT))) hx hxT

/-- The fixed strata are separated from the closure of the remaining set. Their
frontier incidences and Whitney conditions have already been verified. -/
private structure StratificationStage (E : Expansion.{0,v,w} ℝ) (p j : ℕ)
    (A H : Finset (Set (Coords n))) (X : Set (Coords n)) : Prop where
  definable : Definable E X
  dimension : intrinsicDimension E X < (j : WithBot ℕ)
  stratum : ∀ S ∈ H, IsStratum E p (stratumDim E S) S
  dim_ge : ∀ S ∈ H, j ≤ stratumDim E S
  marks : ∀ S ∈ H, ∀ M ∈ A, S ⊆ M ∨ Disjoint S M
  disjoint : ∀ S ∈ H, ∀ T ∈ H, S ≠ T → Disjoint S T
  outside : ∀ S ∈ H, Disjoint S (closure X)
  cover : (⋃ S ∈ H, S) ∪ X = univ
  frontier : ∀ S ∈ H, ∀ T ∈ H, S ≠ T → (T ∩ closure S).Nonempty →
    T ⊆ closure S ∧ stratumDim E T < stratumDim E S ∧
      ∀ y ∈ T, ¬ WhitneyAFault S T y ∧ ¬ WhitneyBFault S T y

private theorem advance_stratification (ho : IsOMinimal E) (hp : 0 < p) {j : ℕ}
    {A H : Finset (Set (Coords n))} {X : Set (Coords n)} (hA : ∀ S ∈ A, Definable E S)
    (h : StratificationStage E p (j + 1) A H X) :
    ∃ H' R, StratificationStage E p j A H' R := by
  classical
  let M := insert X (A ∪ H.image closure)
  have hM : ∀ S ∈ M, Definable E S := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact h.definable
    · rcases Finset.mem_union.mp hS with ha | hh
      · exact hA S ha
      · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hh
        exact dRealClosure (h.stratum T hT).2.1
  obtain ⟨P, hPstr, hPdisj, hPcover, hPcomp⟩ :=
    compatible_smooth_partition E ho hp M hM
  let Q := P.filter (fun S => S ⊆ X)
  have hQsub (S : Set (Coords n)) (hS : S ∈ Q) : S ⊆ X := (Finset.mem_filter.mp hS).2
  have hQstr (S : Set (Coords n)) (hS : S ∈ Q) :
      S.Nonempty ∧ IsDefinableManifold E p (stratumDim E S) S := by
    obtain ⟨hne, d, hd⟩ := hPstr S (Finset.mem_of_mem_filter S hS)
    exact ⟨hne, stratumDim_eq ho hd hne ▸ hd⟩
  have hQdim (S : Set (Coords n)) (hS : S ∈ Q) :
      intrinsicDimension E S = (stratumDim E S : WithBot ℕ) :=
    manifold_dimension ho (hQstr S hS).2 (hQstr S hS).1
  have hQle (S : Set (Coords n)) (hS : S ∈ Q) : stratumDim E S ≤ j := by
    have hs := (intrinsic_dimension_mono E ho (hQsub S hS)).trans_lt h.dimension
    rw [hQdim S hS] at hs
    exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hs)
  have hQcover : (⋃ S ∈ Q, S) = X := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨S, hS, hx⟩
      exact hQsub S hS hx
    · intro hx
      obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.mp (hPcover.symm ▸ mem_univ x)
      rcases compatible_piece hPdisj (hPcomp X (Finset.mem_insert_self ..)) hS with hs | hd
      · exact ⟨S, Finset.mem_filter.mpr ⟨hS, hs⟩, hxS⟩
      · exact (Set.disjoint_left.mp hd hxS hx).elim
  have hQoutside (S : Set (Coords n)) (hS : S ∈ Q) (T : Set (Coords n)) (hT : T ∈ H) :
      Disjoint T S := (h.outside T hT).mono_right ((hQsub S hS).trans subset_closure)
  let fault (S T : Set (Coords n)) :=
    if S ⊆ closure T then {y | WhitneyAFault T S y} ∪ {y | WhitneyBFault T S y} else ∅
  have hfault (S : Set (Coords n)) (hS : S ∈ Q) (T : Set (Coords n)) (hT : T ∈ H) :
      Small E j (fault S T) := by
    by_cases hi : S ⊆ closure T
    · have hm := (hQstr S hS).2
      have ht := (h.stratum T hT).2
      have hdis := hQoutside S hS T hT
      have hdef := whitneyFaults_definable E ht hm hdis hi
      rw [show fault S T = _ from ite_eq_left hi]
      exact Small.union ho
        ⟨hdef.1, (whitneyAFault_dimension E ho ht hm hdis hi (hQstr S hS).1).trans_le
          (WithBot.coe_le_coe.mpr (hQle S hS))⟩
        ⟨hdef.2, (whitneyBFault_dimension E ho ht hm hdis hi (hQstr S hS).1).trans_le
          (WithBot.coe_le_coe.mpr (hQle S hS))⟩
    · simpa [fault, hi] using (Small.empty E j : Small E j (∅ : Set (Coords n)))
  -- All points reserved for smaller dimensions lie in the closure of this union.
  let lower := Q.filter (fun S => stratumDim E S < j)
  let B := ((⋃ S ∈ lower, S) ∪ ⋃ S ∈ Q, closure S \ S) ∪ ⋃ S ∈ Q, ⋃ T ∈ H, fault S T
  have hB : Small E j B := by
    apply Small.union ho
    · apply Small.union ho
      · apply Small.biUnion ho
        intro S hS
        obtain ⟨hSQ, hd⟩ := Finset.mem_filter.mp hS
        exact ⟨(hQstr S hSQ).2.1, (hQdim S hSQ).trans_lt (WithBot.coe_lt_coe.mpr hd)⟩
      · apply Small.biUnion ho
        intro S hS
        have hs := hQstr S hS
        exact ⟨definable_difference (dRealClosure hs.2.1) hs.2.1,
          (dimension_frontier_lt ho hs.2.1 hs.1).trans_le
            ((hQdim S hS).trans_le (WithBot.coe_le_coe.mpr (hQle S hS)))⟩
    · exact Small.biUnion ho Q (fun S hS => Small.biUnion ho H (hfault S hS))
  let R := X ∩ closure B
  let U (S : Set (Coords n)) := S ∩ (closure B)ᶜ
  have hU (S : Set (Coords n)) (hS : S ∈ Q) : Definable E (U S) :=
    definable_difference (hQstr S hS).2.1 (dRealClosure hB.1)
  have hc (S : ↥Q) : ∃ L, Components (E := E) (U S) L :=
    components_of_definable ho (hU S S.property)
  choose L hL using hc
  let F := Q.attach.biUnion L
  have hF (C : Set (Coords n)) :
      C ∈ F ↔ ∃ S : ↥Q, C ∈ L S := by simp [F]
  have hFC {C : Set (Coords n)} (hC : C ∈ F) :
      ∃ S ∈ Q, ∃ W, IsOpen W ∧ C = S ∩ W ∧
        C ⊆ U S ∧ U S ∩ closure C ⊆ C ∧ IsConnected C ∧ Definable E C := by
    obtain ⟨S, hCS⟩ := (hF C).mp hC
    obtain ⟨W, hW, he⟩ := (hL S).relativelyOpen C hCS
    refine ⟨S, S.property, (closure B)ᶜ ∩ W, isClosed_closure.isOpen_compl.inter hW,
      he.trans (inter_assoc ..), (hL S).subset C hCS, (hL S).closure_subset C hCS,
      (hL S).connected C hCS, (hL S).definable C hCS⟩
  have hFstr (C : Set (Coords n)) (hC : C ∈ F) :
      IsStratum E p (stratumDim E C) C ∧ stratumDim E C = j := by
    obtain ⟨S, hS, W, hW, he, hsub, _, hconn, hdef⟩ := hFC hC
    have hman : IsDefinableManifold E p (stratumDim E S) C := by
      rw [he] at hdef ⊢
      exact manifold_inter_open (hQstr S hS).2 hW hdef
    have hd : stratumDim E S = j := by
      apply le_antisymm (hQle S hS)
      by_contra! hl
      obtain ⟨x, hx⟩ := hconn.nonempty
      exact (hsub hx).2 (subset_closure (Or.inl (Or.inl
        (mem_iUnion₂.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, hl⟩, (hsub hx).1⟩))))
    have hc := stratumDim_eq ho hman hconn.nonempty
    exact ⟨⟨hconn, hc.symm ▸ hman⟩, hc.trans hd⟩
  have hFsub (C : Set (Coords n)) (hC : C ∈ F) : C ⊆ X ∩ (closure B)ᶜ := by
    obtain ⟨S, hS, _, _, _, hc, _⟩ := hFC hC
    exact hc.trans (inter_subset_inter_left _ (hQsub S hS))
  have hFcover : (⋃ C ∈ F, C) = X ∩ (closure B)ᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
      exact hFsub C hC hxC
    · intro hx
      obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.mp (hQcover.symm ▸ hx.1)
      let s : ↥Q := ⟨S, hS⟩
      have hxs : x ∈ U S := ⟨hxS, hx.2⟩
      rw [← (hL s).cover] at hxs
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hxs
      exact mem_iUnion₂.mpr ⟨C, (hF C).mpr ⟨s, hC⟩, hxC⟩
  -- Outside the removed frontier, a closure point stays in its original smooth piece.
  have hFclosure (C : Set (Coords n)) (hC : C ∈ F)
      (D : Set (Coords n)) (hD : D ∈ F) (hne : C ≠ D) : Disjoint D (closure C) := by
    obtain ⟨S, hS, _, _, _, hc, hcl, _⟩ := hFC hC
    obtain ⟨T, hT, _, _, _, hd, _, _⟩ := hFC hD
    refine Set.disjoint_left.mpr (fun x hxD hxC => ?_)
    have hxcl : x ∈ closure S := closure_mono (hc.trans inter_subset_left) hxC
    have hxS : x ∈ S := by
      by_contra hn
      exact (hd hxD).2 (subset_closure (Or.inl (Or.inr
        (mem_iUnion₂.mpr ⟨S, hS, hxcl, hn⟩))))
    have hST : S = T := by
      by_contra hne'
      exact Set.disjoint_left.mp (hPdisj S (Finset.mem_of_mem_filter S hS) T
        (Finset.mem_of_mem_filter T hT) hne') hxS (hd hxD).1
    have hxCU : x ∈ U S ∩ closure C := ⟨⟨hxS, (hd hxD).2⟩, hxC⟩
    have hxC' := hcl hxCU
    -- The originating smooth piece is unique, and its components are disjoint.
    obtain ⟨s, hcs⟩ := (hF C).mp hC
    obtain ⟨t, hdt⟩ := (hF D).mp hD
    have hs : s.val = S := by
      by_contra hn
      exact Set.disjoint_left.mp (hPdisj s.val (Finset.mem_of_mem_filter _ s.property) S
        (Finset.mem_of_mem_filter _ hS) hn) (((hL s).subset C hcs hxC').1) hxS
    have ht : t.val = T := by
      by_contra hn
      exact Set.disjoint_left.mp (hPdisj t.val (Finset.mem_of_mem_filter _ t.property) T
        (Finset.mem_of_mem_filter _ hT) hn) (((hL t).subset D hdt hxD).1) (hd hxD).1
    have hst : s = t := Subtype.ext (hs.trans (hST.trans ht.symm))
    subst t
    exact hne ((hL s).eq_of_mem C hcs D hdt hxC' hxD)
  have hFR (C : Set (Coords n)) (hC : C ∈ F) : Disjoint C (closure R) :=
    Set.disjoint_left.mpr fun _ hxC hxR =>
      (hFsub C hC hxC).2 (closure_minimal inter_subset_right isClosed_closure hxR)
  have hHF (S : Set (Coords n)) (hS : S ∈ H) (T : Set (Coords n)) (hT : T ∈ F) :
      Disjoint S (closure T) :=
    (h.outside S hS).mono_right (closure_mono ((hFsub T hT).trans inter_subset_left))
  have hmark (C : Set (Coords n)) (hC : C ∈ F) (V : Set (Coords n)) (hV : V ∈ M) :
      C ⊆ V ∨ Disjoint C V := by
    obtain ⟨S, hs, _, _, _, hcs, _⟩ := hFC hC
    have hsub := hcs.trans inter_subset_left
    exact (compatible_piece hPdisj (hPcomp V hV) (Finset.mem_of_mem_filter _ hs)).imp
      (hsub.trans ·) (fun hdis => hdis.mono_left hsub)
  refine ⟨H ∪ F, R, ⟨dAnd h.definable (dRealClosure hB.1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (intrinsic_dimension_mono E ho inter_subset_right).trans_lt
      (dimension_closure_lt ho hB.1 hB.2)
  · intro S hS
    exact (Finset.mem_union.mp hS).elim (h.stratum S) (fun hS => (hFstr S hS).1)
  · intro S hS
    rcases Finset.mem_union.mp hS with hs | hs
    · exact (Nat.le_succ j).trans (h.dim_ge S hs)
    · exact (hFstr S hs).2.ge
  · intro S hS V hV
    rcases Finset.mem_union.mp hS with hs | hs
    · exact h.marks S hs V hV
    · exact hmark S hs V (Finset.mem_insert_of_mem (Finset.mem_union_left _ hV))
  · intro S hS T hT hne
    rcases Finset.mem_union.mp hS with hs | hs <;> rcases Finset.mem_union.mp hT with ht | ht
    · exact h.disjoint S hs T ht hne
    · exact (hHF S hs T ht).mono_right subset_closure
    · exact ((hHF T ht S hs).mono_right subset_closure).symm
    · exact ((hFclosure S hs T ht hne).mono_right subset_closure).symm
  · intro S hS
    rcases Finset.mem_union.mp hS with hs | hs
    · exact (h.outside S hs).mono_right (closure_mono inter_subset_left)
    · exact hFR S hs
  · ext x
    have hx : x ∈ (⋃ S ∈ H, S) ∪ X := h.cover.symm ▸ mem_univ x
    simp only [mem_univ, iff_true]
    rcases hx with hx | hx
    · left
      obtain ⟨S, hs, hxS⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨S, Finset.mem_union_left _ hs, hxS⟩
    · by_cases hxB : x ∈ closure B
      · exact Or.inr ⟨hx, hxB⟩
      · left
        obtain ⟨S, hs, hxS⟩ := mem_iUnion₂.mp (hFcover.symm ▸ (show
          x ∈ X ∩ (closure B)ᶜ from ⟨hx, hxB⟩))
        exact mem_iUnion₂.mpr ⟨S, Finset.mem_union_right _ hs, hxS⟩
  · intro S hS T hT hne hmeet
    rcases Finset.mem_union.mp hS with hs | hs <;> rcases Finset.mem_union.mp hT with ht | ht
    · exact h.frontier S hs T ht hne hmeet
    · have hmem : closure S ∈ M :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))
      rcases hmark T ht (closure S) hmem with hsub | hdis
      · refine ⟨hsub, ?_, ?_⟩
        · rw [(hFstr T ht).2]
          exact h.dim_ge S hs
        · intro y hy
          obtain ⟨V, hv, W, hw, he, htu, _⟩ := hFC ht
          have hV : V ⊆ closure S := by
            rcases compatible_piece hPdisj (hPcomp _ hmem) (Finset.mem_of_mem_filter _ hv)
                with hvsub | hvdis
            · exact hvsub
            · exact (Set.disjoint_left.mp hvdis (htu hy).1 (hsub hy)).elim
          have hyW : y ∈ W := (show y ∈ V ∩ W from he ▸ hy).2
          have hgood : ¬ WhitneyAFault S V y ∧ ¬ WhitneyBFault S V y := by
            have hout : y ∉ fault V S := fun hyf =>
              (htu hy).2 (subset_closure (Or.inr (mem_iUnion₂.mpr
                ⟨V, hv, mem_iUnion₂.mpr ⟨S, hs, hyf⟩⟩)))
            simpa [fault, hV, Set.mem_union] using hout
          rw [he]
          exact good_inter_open hw hyW hgood
      · exact (hdis.le_bot hmeet.choose_spec).elim
    · obtain ⟨x, hxT, hxS⟩ := hmeet
      exact (Set.disjoint_left.mp (hHF T ht S hs) hxT hxS).elim
    · obtain ⟨x, hxT, hxS⟩ := hmeet
      exact (Set.disjoint_left.mp (hFclosure S hs T ht hne) hxT hxS).elim

private theorem finish_stratification (ho : IsOMinimal E) (hp : 0 < p)
    {A : Finset (Set (Coords n))} (hA : ∀ S ∈ A, Definable E S) (j : ℕ) :
    ∀ {H X}, StratificationStage E p j A H X →
      ∃ H', StratificationStage E p 0 A H' ∅ := by
  induction j with
  | zero =>
    intro H X h
    have hx : X = ∅ := by
      rcases X.eq_empty_or_nonempty with he | hne
      · exact he
      · obtain ⟨k, _, hk⟩ := intrinsic_dimension_attained E ho hne
        have hd := h.dimension
        change Specs.JointGeometry.GEO13_Dimension.intrinsicDimension E X < _ at hd
        rw [hk] at hd
        exact (Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hd)).elim
    exact ⟨H, hx ▸ h⟩
  | succ j ih =>
    intro H X h
    obtain ⟨H', R, hR⟩ := advance_stratification ho hp hA h
    exact ih hR

theorem compatible_whitney_stratification : compatibleWhitneyStratificationStatement.{v,w} := by
  classical
  intro E ho n p hp A hA
  let := E.interpretation
  have hstart : StratificationStage E p (n + 1) A ∅ (univ : Set (Coords n)) := by
    have hdim := (intrinsic_dimension_le_ambient E ho (univ : Set (Coords n))).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
    exact ⟨Set.definable_univ, hdim, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨P, hP⟩ := finish_stratification ho hp hA _ hstart
  have hcov : (⋃ S ∈ P, S) = univ := by simpa using hP.cover
  refine ⟨P, stratumDim E, ⟨⟨hp, hP.stratum, hP.disjoint, hcov, ?_⟩, ?_⟩, ?_⟩
  · intro S hS T hT hne hm
    exact ⟨(hP.frontier S hS T hT hne hm).1, (hP.frontier S hS T hT hne hm).2.1⟩
  · intro S hS T hT hne hsub y hy
    exact (hP.frontier S hS T hT hne ⟨y, hy, hsub hy⟩).2.2 y hy
  · intro V hv
    refine ⟨P.filter (fun S => S ⊆ V), Finset.filter_subset _ _, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨S, hs, hxS⟩ := mem_iUnion₂.mp (hcov.symm ▸ mem_univ x)
      rcases hP.marks S hs V hv with hsub | hd
      · exact mem_iUnion₂.mpr ⟨S, Finset.mem_filter.mpr ⟨hs, hsub⟩, hxS⟩
      · exact (Set.disjoint_left.mp hd hxS hx).elim
    · intro hx
      obtain ⟨S, hs, hxS⟩ := mem_iUnion₂.mp hx
      exact (Finset.mem_filter.mp hs).2 hxS

end

end JointGeometry.GEO13
