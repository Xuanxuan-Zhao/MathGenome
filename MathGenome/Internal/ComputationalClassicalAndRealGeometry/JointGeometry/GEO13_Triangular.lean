import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Triangular
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Characteristic
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Generators
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CompactDuality
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ManifoldBundles
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.Triangular

open JointGeometry.Triangular.Specs
open _root_.Specs.JointGeometry.GEO13_BordismGroup (NValue classOfValue)
open _root_.Specs.JointGeometry.GEO13_Bordism (Representative onePiece)
open scoped BigOperators

set_option linter.style.haveILetI false

theorem existsFamily : existsFamily_type := by
  classical
  have h' (e : ℕ) (he : e ∈ _root_.Specs.JointGeometry.GEO13.bordismParts) :
      ∃ P : ClosedManifold e, P.number (Nat.Partition.indiscrete e) = 1 := by
    obtain ⟨M, t, S, hS, hnum⟩ := Generators.existsGenerator e he
    exact ⟨⟨M, t, S, hS⟩, hnum⟩
  exact ⟨fun e he => (h' e he).choose, fun e he => (h' e he).choose_spec⟩

private theorem linearIndependent_of_pairing
    {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module (ZMod 2) V]
    (length : I → ℕ) (v : I → V) (L : I → V →ₗ[ZMod 2] ZMod 2)
    (hL : ∀ i j, length i ≤ length j → L i (v j) = if i = j then 1 else 0) :
    LinearIndependent (ZMod 2) v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  have hn : ∃ n : ℕ, ∃ j, length j = n ∧ c j ≠ 0 := ⟨length i, i, rfl, hi⟩
  obtain ⟨j, hj, hcj⟩ := Nat.find_spec hn
  have hless (k : I) (hk : length k < length j) : c k = 0 := by
    by_contra hck
    exact (not_lt_of_ge (Nat.find_min' hn ⟨k, rfl, hck⟩)) (hj ▸ hk)
  have hsum := congrArg (L j) hc
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hsum
  rw [Finset.sum_eq_single j] at hsum
  · rw [hL j j le_rfl, ite_eq_left rfl, mul_one] at hsum
    exact hcj hsum
  · intro k _ hkj
    by_cases hk : length k < length j
    · rw [hless k hk, zero_mul]
    · rw [hL j k (Nat.le_of_not_gt hk), ite_eq_right (Ne.symm hkj), mul_zero]
  · simp

private theorem independence_of_numbers (hPair : pairing_type) : independentForCompatibleStructure := by
  classical
  intro P hP d G _ hzero hadd
  have hr (mu : AllowedPartition d) :
      ∃ A : Representative d,
        Nonempty ((onePiece (partitionProduct P mu).atlas).Diffeomorph A.manifold) := by
    obtain ⟨_, A, hA, _⟩ := Bordism.closedHasClass (partitionProduct P mu).atlas
      (partitionProduct P mu).closed
    exact ⟨A, hA⟩
  choose A hA using hr
  have hf (lam : AllowedPartition d) :
      ∃ L : NValue d →ₗ[ZMod 2] ZMod 2,
        ∀ mu, L (classOfValue (A mu)) = (partitionProduct P mu).number lam.val := by
    obtain ⟨L, hL⟩ := Characteristic.bordismFunctional d lam.val G hzero hadd
    exact ⟨L, fun mu => hL (partitionProduct P mu).atlas (partitionProduct P mu).closed _ (hA mu)⟩
  choose L hL using hf
  refine ⟨A, hA, linearIndependent_of_pairing (fun mu => mu.val.parts.card) _ L ?_⟩
  intro i j hij
  rw [hL, hPair P hP j i.val hij]
  simp [Subtype.ext_iff]

private theorem complementary_weight {a b : ℕ} (lam : Nat.Partition (a + b))
    (s : Multiset ℕ) (h : s ≤ lam.parts ∧ s.sum = a) :
    (lam.parts - s).sum = b := by
  have he := congrArg Multiset.sum (Multiset.sub_add_cancel h.1)
  rw [Multiset.sum_add, lam.parts_sum, h.2] at he
  omega

private noncomputable def splitNumber {a b : ℕ} (P : ClosedManifold a) (Q : ClosedManifold b)
    (lam : Nat.Partition (a + b)) (s : Multiset ℕ) : ZMod 2 := by
  classical
  exact if h : s ≤ lam.parts ∧ s.sum = a then
    P.number (Nat.Partition.ofSums a s h.2) *
      Q.number (Nat.Partition.ofSums b (lam.parts - s) (complementary_weight lam s h))
    else 0

private theorem subparts_pos {d : ℕ} {lam : Nat.Partition d} {s : Multiset ℕ}
    (hs : s ≤ lam.parts) : s.filter (· ≠ 0) = s :=
  Multiset.filter_eq_self.mpr (fun _ hx => (lam.parts_pos (Multiset.mem_of_le hs hx)).ne')

private theorem listProduct_number_of_binary
    (point_number : ∀ lam, point.number lam = 1)
    (binary_number : ∀ {a b : ℕ} (P : ClosedManifold a) (Q : ClosedManifold b),
      0 < a → 0 < b → ∀ lam,
        (binaryProduct P Q).number lam =
          ∑ s ∈ lam.parts.powerset.toFinset, splitNumber P Q lam s)
    (P : GeneratorFamily) (hP : HasTopNumbers P) :
    ∀ (l : List ℕ) (hl : ∀ e ∈ l, e ∈ _root_.Specs.JointGeometry.GEO13.bordismParts)
      (lam : Nat.Partition l.sum), lam.parts.card ≤ l.length →
        (listProduct P l hl).number lam = if lam.parts = (l : Multiset ℕ) then 1 else 0 := by
  classical
  intro l
  induction l with
  | nil =>
    intro _ lam _
    change point.number lam = if lam.parts = (0 : Multiset ℕ) then 1 else 0
    simp [Nat.Partition.partition_zero_parts lam, point_number lam]
  | cons a l ih =>
    intro hl lam hlen
    have ha : 0 < a := (hl a (by simp)).1
    cases l with
    | nil =>
      have hne : lam.parts ≠ 0 := by
        intro h
        have := lam.parts_sum
        simp [h] at this
        omega
      have hcard : lam.parts.card = 1 := by
        have hp : lam.parts.card ≠ 0 := fun h => hne (Multiset.card_eq_zero.mp h)
        simp only [List.length_cons, List.length_nil] at hlen
        omega
      obtain ⟨e, he⟩ := Multiset.card_eq_one.mp hcard
      have hea : e = a := by simpa [he] using lam.parts_sum
      have hlam : lam = Nat.Partition.indiscrete a := by
        apply Nat.Partition.ext
        rw [he, hea, Nat.Partition.indiscrete_parts ha.ne']
      rw [hlam]
      simpa [listProduct, Nat.Partition.indiscrete_parts ha.ne'] using
        hP a (hl a (by simp))
    | cons b l =>
      let tail := b :: l
      have ht : ∀ e ∈ tail, e ∈ _root_.Specs.JointGeometry.GEO13.bordismParts :=
        fun e he => hl e (List.mem_cons_of_mem _ he)
      have hb : 0 < tail.sum := by
        have hb' : 0 < b := (ht b (by simp [tail])).1
        change 0 < b + l.sum
        omega
      change Nat.Partition (a + tail.sum) at lam
      change lam.parts.card ≤ (a :: tail).length at hlen
      let A := P a (hl a (by simp))
      let B := listProduct P tail ht
      change (binaryProduct A B).number lam = _
      change (binaryProduct A B).number lam = if lam.parts = (↑(a :: tail) : Multiset ℕ) then 1 else 0
      rw [binary_number A B ha hb]
      have hterm (s : Multiset ℕ) (hs : s ∈ lam.parts.powerset.toFinset) :
          splitNumber A B lam s =
            if lam.parts = (a :: tail : List ℕ) ∧ s = {a} then 1 else 0 := by
        have hsbound := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hs)
        by_cases h : s ≤ lam.parts ∧ s.sum = a
        · have hne : s ≠ 0 := by
            intro he
            simp [he] at h
            omega
          have hspos : 0 < s.card :=
            Nat.pos_of_ne_zero (fun hc => hne (Multiset.card_eq_zero.mp hc))
          have hcards := congrArg Multiset.card (Multiset.sub_add_cancel h.1)
          rw [Multiset.card_add] at hcards
          have htc : (lam.parts - s).card ≤ tail.length := by
            change lam.parts.card ≤ tail.length + 1 at hlen
            omega
          have htail := ih ht (Nat.Partition.ofSums tail.sum (lam.parts - s)
            (complementary_weight lam s h))
              (by simpa only [Nat.Partition.ofSums_parts,
                subparts_pos (lam := lam) (Multiset.sub_le_self _ _) ] using htc)
          change B.number _ = (if (Nat.Partition.ofSums tail.sum (lam.parts - s)
              (complementary_weight lam s h)).parts = (tail : Multiset ℕ) then 1 else 0) at htail
          rw [splitNumber, dite_eq_left h, htail, Nat.Partition.ofSums_parts,
            subparts_pos (lam := lam) (Multiset.sub_le_self _ _)]
          by_cases he : lam.parts - s = (tail : Multiset ℕ)
          · have hsc : s.card = 1 := by
              rw [he, Multiset.coe_card] at hcards
              change lam.parts.card ≤ tail.length + 1 at hlen
              omega
            obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hsc
            have hxa : x = a := by simpa [hx] using h.2
            have hsa : s = {a} := hx.trans (by rw [hxa])
            have hwhole : lam.parts = (↑(a :: tail) : Multiset ℕ) := by
              rw [← Multiset.sub_add_cancel h.1, he, hsa]
              rw [add_comm, Multiset.singleton_add]
              rfl
            have hind : Nat.Partition.ofSums a s h.2 = Nat.Partition.indiscrete a := by
              apply Nat.Partition.ext
              rw [Nat.Partition.ofSums_parts, subparts_pos h.1, hsa,
                Nat.Partition.indiscrete_parts ha.ne']
            rw [ite_eq_left he, hind, mul_one, ite_eq_left ⟨hwhole, hsa⟩]
            exact hP a _
          · have hn : ¬ (lam.parts = (↑(a :: tail) : Multiset ℕ) ∧ s = {a}) := by
              rintro ⟨hw, hs'⟩
              apply he
              rw [hw, hs']
              change (a ::ₘ (tail : Multiset ℕ)) - {a} = _
              rw [← Multiset.singleton_add, add_comm, Multiset.add_sub_cancel_right]
            rw [ite_eq_right he, mul_zero, ite_eq_right hn]
        · have hn : ¬ (lam.parts = (↑(a :: tail) : Multiset ℕ) ∧ s = {a}) := by
            rintro ⟨_, hs'⟩
            exact h ⟨hsbound, by simp [hs']⟩
          simp [splitNumber, h, hn]
      rw [Finset.sum_congr rfl hterm]
      by_cases he : lam.parts = (↑(a :: tail) : Multiset ℕ)
      · have hm : ({a} : Multiset ℕ) ∈ lam.parts.powerset.toFinset := by
          rw [Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.singleton_le, he]
          simp
        rw [ite_eq_left he, Finset.sum_eq_single_of_mem {a} hm]
        · simp [he]
        · intro x _ hx
          simp [he, hx]
      · simp [he]

open _root_.Specs.JointGeometry.GEO13_Fundamental (F₂ closedClassValue)
open JointGeometry.Homology.Specs (kronecker)
open JointGeometry.Flags.Specs (cupRing cohomologyUnit)
open P202Specs.CupProduct (H cocycleValue oneCochain)
open P202Specs.CohomologyPairs (ordinaryCochains)
open P202Specs.LocalOrientation (localPair)
open P202Specs.RelativeFundamentalClass (absoluteLocalValues)
open P202Specs.CompactOrientation (absoluteToSupported HasLocalValues)
open P202.Cohomology.RealProjectiveRing (normalizedRelativeClass localEvaluation_one)

private theorem point_number (lam : Nat.Partition 0) : point.number lam = 1 := by
  let M := point.Carrier
  let : Subsingleton (SmoothManifolds.ModelData.Euclidean 0) :=
    ⟨fun x y => by ext i; exact Fin.elim0 i⟩
  let X := TopCat.of M
  let p : M := (0 : SmoothManifolds.ModelData.Euclidean 0)
  let mu := closedClassValue point.atlas point.closed
  let o := absoluteLocalValues F₂ 0 mu
  have hgen := (Fundamental.closedClass_spec point.atlas point.closed).1 p
  obtain ⟨v, _, hv⟩ := normalizedRelativeClass (localPair M p) 0 (o p) hgen
  have ho : HasLocalValues F₂ o Set.univ (absoluteToSupported F₂ M 0 mu) := fun _ _ => rfl
  let w : H F₂ X 0 := Geo0702.Cohomology.Spec.forgetRelative F₂ (localPair M p) 0 v
  have hw : kronecker F₂ X 0 w mu = 1 := localEvaluation_one F₂ 0 p o mu ho v hv
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective ((ordinaryCochains F₂ F₂ X).homologyπ 0)).mp
    inferInstance w
  let C := cupRing.ring X
  obtain ⟨u, hu, hunit⟩ := C.unit_represents
  let σ := P202Specs.CellularDegrees.pointSimplex X p
  let q := cocycleValue F₂ X 0 c (Finsupp.single σ 1)
  have hcoe : cocycleValue F₂ X 0 c = q • cocycleValue F₂ X 0 u := by
    rw [hu]
    apply Finsupp.lhom_ext
    intro τ r
    have hτ : τ = σ := by
      exact TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim (α := SmoothManifolds.ModelData.Euclidean 0) _ _)
    subst τ
    have hscale := (cocycleValue F₂ X 0 c).map_smul r (Finsupp.single σ 1)
    rw [Finsupp.smul_single_one] at hscale
    simpa [q, oneCochain, P202.SingularChains.augmentationLinear_single, mul_comm] using hscale
  have hcu : c = q • u :=
    P202.CupProduct.cocycleValue_injective F₂ X 0 (hcoe.trans
      ((P202.CupProduct.cocycleValueLinear F₂ X 0).map_smul q u).symm)
  have hwu : w = q • cohomologyUnit X := by
    rw [← hc, hcu, map_smul]
    exact congrArg (q • ·) hunit.symm
  have hq : q = 1 := by
    have hn : q ≠ 0 := by
      intro hq
      rw [hwu, hq, zero_smul] at hw
      let K := kronecker F₂ X 0
      have hz : K 0 mu = 0 := DFunLike.congr_fun K.map_zero mu
      exact zero_ne_one (hz.symm.trans hw)
    exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) q hn
  rw [hwu, hq, one_smul] at hw
  exact hw


open Bundle Topology CategoryTheory
open scoped Bundle ContDiff JointGeometry.Characteristic.Specs
open SmoothManifolds.ModelData (Euclidean)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Geo0702.Spin.StiefelWhitney (pullbackMetricBundle)
open JointGeometry.Characteristic.Specs (bundleClass tangentClass)
open JointGeometry.WhitneySum (totalPullback metricPullbackMap)
open JointGeometry.WhitneySum.Specs (Cohomology homogeneous IsSumTopology)
open private pullbackGroup pullbackModule from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_WhitneySum
open private continuous_base from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Projectivization
open private transportMetric tangentTotalHomeomorph from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Characteristic_BoundaryExtension
open private bundleClass_pullback from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Characteristic_BundleAlgebra

set_option maxHeartbeats 1000000 in
private theorem external_bundleClass {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {m n k : ℕ} (hk : k = m + n + 1)
    {I J K : Type} {E : X → Type} {F : Y → Type} {G : X × Y → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℝ (F y)]
    [∀ p, AddCommGroup (G p)] [∀ p, Module ℝ (G p)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (n + 1)) F)]
    [TopologicalSpace (TotalSpace (Euclidean (k + 1)) G)]
    (A : MetricBundle m I E) (B : MetricBundle n J F) (D : MetricBundle k K G)
    (g : ∀ z : X × Y, G z ≃ₗ[ℝ] (E z.1 × F z.2))
    (h : TotalSpace (Euclidean (k + 1)) G ≃ₜ
      (TotalSpace (Euclidean (m + 1)) E × TotalSpace (Euclidean (n + 1)) F))
    (hg : ∀ z, h z = (⟨z.proj.1, (g z.proj z.2).1⟩, ⟨z.proj.2, (g z.proj z.2).2⟩))
    {d : ℕ} (lam : Nat.Partition d) :
    bundleClass D lam =
      ∑ s ∈ lam.parts.powerset.toFinset,
        totalPullback (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)))
          (bundleClass A (Nat.Partition.ofMultiset s)) *
        totalPullback (TopCat.ofHom (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)))
          (bundleClass B (Nat.Partition.ofMultiset (lam.parts - s))) := by
  classical
  subst k
  let f : C(X × Y, X) := ⟨Prod.fst, continuous_fst⟩
  let f' : C(X × Y, Y) := ⟨Prod.snd, continuous_snd⟩
  let := pullbackGroup (E := E) (f : X × Y → X)
  let := pullbackModule (E := E) (f : X × Y → X)
  let := pullbackGroup (E := F) (f' : X × Y → Y)
  let := pullbackModule (E := F) (f' : X × Y → Y)
  letI : TopologicalSpace (TotalSpace (Euclidean (m+1)) (fun z : X × Y => E z.1)) :=
    Pullback.TotalSpace.topologicalSpace _ E (f : X × Y → X)
  letI : TopologicalSpace (TotalSpace (Euclidean (n+1)) (fun z : X × Y => F z.2)) :=
    Pullback.TotalSpace.topologicalSpace _ F (f' : X × Y → Y)
  let Af := pullbackMetricBundle A f
  let Bf := pullbackMetricBundle B f'
  let V := TotalSpace (Euclidean ((m+n+1)+1)) (fun z : X × Y => E z.1 × F z.2)
  let R := TotalSpace (Euclidean ((m+n+1)+1)) G
  let w : V ≃ R :=
    { toFun := fun z => ⟨z.proj, (g z.proj).symm z.2⟩
      invFun := fun z => ⟨z.proj, g z.proj z.2⟩
      left_inv := fun z => by cases z; simp
      right_inv := fun z => by cases z; simp }
  letI : TopologicalSpace (TotalSpace (Euclidean ((m+n+1)+1))
      (fun z : X × Y => E z.1 × F z.2)) := TopologicalSpace.induced w inferInstance
  letI : TopologicalSpace V := inferInstanceAs (TopologicalSpace
    (TotalSpace (Euclidean ((m+n+1)+1)) (fun z : X × Y => E z.1 × F z.2)))
  let W : V ≃ₜ R := w.toHomeomorphOfIsInducing (IsInducing.induced _)
  let D' := transportMetric D (fun z => (g z).symm) W (fun _ => rfl)
  let L := TotalSpace (Euclidean (m+1)) ((f : X × Y → X) *ᵖ E)
  let N := TotalSpace (Euclidean (n+1)) ((f' : X × Y → Y) *ᵖ F)
  let j (z : V) : L × N := (⟨z.proj, z.2.1⟩, ⟨z.proj, z.2.2⟩)
  let pr (z : L × N) := (Pullback.lift (f : X × Y → X) z.1,
    Pullback.lift (f' : X × Y → Y) z.2)
  have hc : pr ∘ j = h ∘ W := by
    funext z
    rw [Function.comp_apply, Function.comp_apply, hg]
    change ((⟨z.proj.1, z.2.1⟩, ⟨z.proj.2, z.2.2⟩) :
        TotalSpace (Euclidean (m+1)) E × TotalSpace (Euclidean (n+1)) F) =
      (⟨z.proj.1, (g z.proj ((g z.proj).symm z.2)).1⟩,
       ⟨z.proj.2, (g z.proj ((g z.proj).symm z.2)).2⟩)
    rw [LinearEquiv.apply_symm_apply]
  have hp : Continuous pr :=
    ((Pullback.continuous_lift (Euclidean (m+1)) E (f : X × Y → X)).comp continuous_fst).prodMk
      ((Pullback.continuous_lift (Euclidean (n+1)) F (f' : X × Y → Y)).comp continuous_snd)
  have hcomp : IsInducing (pr ∘ j) := hc.symm ▸ h.isInducing.comp W.isInducing
  have hbase : Continuous (TotalSpace.proj : V → X × Y) := by
    have hb₀ := ((continuous_base A).comp continuous_fst).prodMk
      ((continuous_base B).comp continuous_snd)
    convert hb₀.comp (h.continuous.comp W.continuous) using 1
    funext z
    change z.proj = ((h (W z)).1.proj, (h (W z)).2.proj)
    rw [hg]
    rfl
  have hj : IsSumTopology (X := X × Y) (m := m) (n := n)
      (E := fun z => E z.1) (F := fun z => F z.2) := by
    change IsInducing j
    refine IsInducing.of_comp (Continuous.prodMk ?_ ?_) hp hcomp
    · apply (inducing_pullbackTotalSpaceEmbedding (Euclidean (m+1)) E
        (f : X × Y → X)).continuous_iff.mpr
      exact hbase.prodMk hcomp.continuous.fst
    · apply (inducing_pullbackTotalSpaceEmbedding (Euclidean (n+1)) F
        (f' : X × Y → Y)).continuous_iff.mpr
      exact hbase.prodMk hcomp.continuous.snd
  have hD' : bundleClass D' lam = bundleClass D lam :=
    (Characteristic.BundleAlgebra.bundleClass_pullback_of_linear D' D
      (ContinuousMap.id (X × Y)) (fun z => (g z).symm) W.continuous lam).trans
        (by
          ext i
          rw [WhitneySum.totalPullback_component]
          let Hf := P202Specs.CohomologyPairs.ordinaryCohomologyFunctor F₂ F₂ (i : ℤ)
          exact CategoryTheory.congr_fun (Hf.map_id (Opposite.op (TopCat.of (X × Y))))
            ((bundleClass D lam) i))
  rw [← hD']
  trans ∑ s ∈ lam.parts.powerset.toFinset,
      bundleClass Af (Nat.Partition.ofMultiset s) *
        bundleClass Bf (Nat.Partition.ofMultiset (lam.parts - s))
  · letI : TopologicalSpace (TotalSpace (Euclidean ((m+n+1)+1))
        (fun z => ((f : X × Y → X) *ᵖ E) z × ((f' : X × Y → Y) *ᵖ F) z)) :=
      (inferInstance : TopologicalSpace V)
    exact Characteristic.bundleSum Af Bf D' hj lam
  · apply Finset.sum_congr rfl
    intro s _
    rw [bundleClass_pullback Af A f (metricPullbackMap A f),
      bundleClass_pullback Bf B f' (metricPullbackMap B f')]


open JointGeometry.Smooth (Manifold Tangent)
open P202.MetricData (tangentRealization tangentStructure)
open Geo0702.Spin.Projectivization (underlyingMetricBundle)
open P202Specs.AlexanderWhitney (firstProjection secondProjection productSpace Diagonal)
open JointGeometry.Homology.Specs (homologyCross cohomologyCross)
open scoped TensorProduct

private noncomputable abbrev tangentMetric {n : ℕ} {X : Type} [TopologicalSpace X]
    (S : Manifold (n + 1) .euclidean X) :=
  letI := (tangentRealization S).space.topology
  (underlyingMetricBundle (tangentRealization S).space.bundle
    (Classical.choice (Geo0702.exists_riemannianMetric S))).val

private noncomputable def positiveTangentClass {n : ℕ} {X : Type} [TopologicalSpace X]
    (S : Manifold (n + 1) .euclidean X) {d : ℕ} (lam : Nat.Partition d) : Cohomology (TopCat.of X) :=
  letI := (tangentRealization S).space.topology
  bundleClass (tangentMetric S) lam

private theorem positiveTangentClass_degree {n d : ℕ} {X : Type} [TopologicalSpace X]
    (S : Manifold (n + 1) .euclidean X) (lam : Nat.Partition d) :
    positiveTangentClass S lam = homogeneous d (positiveTangentClass S lam d) := by
  letI := (tangentRealization S).space.topology
  exact Characteristic.bundleDegree (tangentMetric S) lam

set_option maxHeartbeats 1000000 in
private theorem product_tangentClass {m n : ℕ} (P : ClosedManifold (m+1)) (Q : ClosedManifold (n+1))
    (lam : Nat.Partition ((m+1)+(n+1))) :
    tangentClass (binaryProduct P Q).atlas lam =
      ∑ s ∈ lam.parts.powerset.toFinset,
        totalPullback (firstProjection (TopCat.of P.Carrier) (TopCat.of Q.Carrier))
          (positiveTangentClass P.atlas (Nat.Partition.ofMultiset s)) *
        totalPullback (secondProjection (TopCat.of P.Carrier) (TopCat.of Q.Carrier))
          (positiveTangentClass Q.atlas (Nat.Partition.ofMultiset (lam.parts - s))) := by
  classical
  let S := P.atlas
  let T := Q.atlas
  let U : Manifold ((m+1)+(n+1)) .euclidean (P.Carrier × Q.Carrier) := (binaryProduct P Q).atlas
  have hP := binaryProduct_atlas P Q
  obtain ⟨g, _, _, h, hh⟩ := ManifoldBundles.productTangent S T
    (productCoordinates (m+1) (n+1)) U hP
      (tangentStructure S) (tangentStructure T) (tangentStructure U)
  letI : TopologicalSpace (TotalSpace (Euclidean (m+1)) (Tangent S)) :=
    (tangentRealization S).space.topology
  letI : TopologicalSpace (TotalSpace (Euclidean (n+1)) (Tangent T)) :=
    (tangentRealization T).space.topology
  letI : TopologicalSpace (TotalSpace (Euclidean ((m+1)+(n+1))) (Tangent U)) :=
    (tangentRealization U).space.topology
  letI : TopologicalSpace (Σ p : P.Carrier, Tangent S p) :=
    (tangentStructure S).topology
  letI : TopologicalSpace (Σ p : Q.Carrier, Tangent T p) :=
    (tangentStructure T).topology
  letI : TopologicalSpace (Σ p : P.Carrier × Q.Carrier, Tangent U p) :=
    (tangentStructure U).topology
  let homeo := (tangentTotalHomeomorph U (tangentStructure U)).trans
    (h.trans ((tangentTotalHomeomorph S (tangentStructure S)).symm.prodCongr
      (tangentTotalHomeomorph T (tangentStructure T)).symm))
  have he z : homeo z = (⟨z.proj.1, (g z.proj z.2).1⟩, ⟨z.proj.2, (g z.proj z.2).2⟩) := by
    change Prod.map (fun x => TotalSpace.mk x.1 x.2) (fun x => TotalSpace.mk x.1 x.2)
      (h ⟨z.proj, z.2⟩) = _
    rw [hh]
    rfl
  exact external_bundleClass (k := m + 1 + n) (by omega)
    (tangentMetric S) (tangentMetric T) (tangentMetric U) g homeo he lam

private theorem homogeneous_external {X Y : TopCat.{0}} {p q : ℕ} (x : H F₂ X p) (y : H F₂ Y q) :
    totalPullback (firstProjection X Y) (homogeneous p x) *
      totalPullback (secondProjection X Y) (homogeneous q y) =
        homogeneous (p + q) (cohomologyCross F₂ X Y p q x y) := by
  rw [show totalPullback (firstProjection X Y) (homogeneous p x) = _
      from cupRing.pullback_homogeneous (firstProjection X Y) p x,
    show totalPullback (secondProjection X Y) (homogeneous q y) = _
      from cupRing.pullback_homogeneous (secondProjection X Y) q y]
  letI := (cupRing.ring (productSpace X Y)).gradedRing
  change DirectSum.of _ p _ * DirectSum.of _ q _ = DirectSum.of _ (p+q) _
  rw [DirectSum.of_mul_of, (cupRing.ring (productSpace X Y)).product_eq]
  rfl

private theorem component_homogeneous_cast (X : TopCat.{0}) {p q : ℕ} (h : p = q)
    (x : H F₂ X p) : (homogeneous p x : Cohomology X) q = h ▸ x := by
  subst q
  exact DirectSum.of_eq_same _ _

private theorem kronecker_cast_zero {X : TopCat.{0}} {r s : ℕ} (h : r = s)
    (x : H F₂ X s) (z : JointGeometry.Homology.Specs.H F₂ X r)
    (hz : kronecker F₂ X (s : ℤ) x (h ▸ z) = 0) :
    kronecker F₂ X (r : ℤ) (h.symm ▸ x) z = 0 := by
  cases h
  exact hz

private theorem off_diagonal {X Y : TopCat.{0}} {a b p q : ℕ} (he : a+b = p+q)
    (hne : a ≠ p) (x : H F₂ X p) (y : H F₂ Y q) (z : JointGeometry.Homology.Specs.H F₂ X a)
    (w : JointGeometry.Homology.Specs.H F₂ Y b) :
    kronecker F₂ (productSpace X Y) ((a+b : ℕ) : ℤ)
      (he.symm ▸ cohomologyCross F₂ X Y p q x y)
      (homologyCross F₂ X Y a b (z ⊗ₜ[F₂] w)) = 0 := by
  have hne' : (⟨(a,b), he⟩ : Diagonal (p+q)) ≠ ⟨(p,q), rfl⟩ :=
    fun h => hne (congrArg (fun i : Diagonal (p+q) => i.val.1) h)
  have hh := P202.DeRhamRing.externalCup_evaluation_offDiagonal F₂ p q
    (P202.EilenbergZilber.externalProductData F₂)
    ((Top03Specs.AbsoluteProductAlgebra.cupRing F₂).ring (productSpace X Y)) x y
    ⟨(a,b), he⟩ hne' z w
  change kronecker F₂ (productSpace X Y) ((p+q : ℕ) : ℤ)
    (cohomologyCross F₂ X Y p q x y)
    (he ▸ homologyCross F₂ X Y a b (z ⊗ₜ[F₂] w)) = 0 at hh
  exact kronecker_cast_zero he _ _ hh

private noncomputable def evaluation {d : ℕ} (P : ClosedManifold d) :
    Cohomology (TopCat.of P.Carrier) →+ F₂ :=
  (((kronecker F₂ (TopCat.of P.Carrier) (d : ℤ)).flip (closedClassValue P.atlas P.closed)).comp
    (DirectSum.component F₂ ℕ (H F₂ (TopCat.of P.Carrier)) d)).toAddMonoidHom

private theorem cast_positiveTangentClass {n : ℕ} {X : Type} [TopologicalSpace X]
    (S : Manifold (n+1) .euclidean X) (l : Multiset ℕ) {d : ℕ} (h : l.sum = d) :
    (h ▸ positiveTangentClass S (Nat.Partition.ofMultiset l) l.sum : H F₂ (TopCat.of X) d) =
      positiveTangentClass S (Nat.Partition.ofSums d l h) d := by
  cases h
  rfl

private theorem exteriorEvaluation_cast {X Y : TopCat.{0}} {a b p q : ℕ}
    (h : p = a) (h' : q = b) (hdeg : p+q = a+b) (x : H F₂ X p) (y : H F₂ Y q)
    (z : JointGeometry.Homology.Specs.H F₂ X a) (w : JointGeometry.Homology.Specs.H F₂ Y b) :
    kronecker F₂ (productSpace X Y) ((a+b : ℕ) : ℤ)
        (hdeg ▸ cohomologyCross F₂ X Y p q x y) (homologyCross F₂ X Y a b (z ⊗ₜ[F₂] w)) =
      kronecker F₂ X (a : ℤ) (h ▸ x) z * kronecker F₂ Y (b : ℤ) (h' ▸ y) w := by
  subst a
  subst b
  exact CompactDuality.exteriorEvaluation X Y p q x y z w

private theorem exterior_split_evaluation {m n : ℕ}
    (P : ClosedManifold (m+1)) (Q : ClosedManifold (n+1))
    (lam : Nat.Partition ((m+1)+(n+1))) (s : Multiset ℕ) (hs : s ≤ lam.parts) :
    evaluation (binaryProduct P Q)
      (totalPullback (firstProjection (TopCat.of P.Carrier) (TopCat.of Q.Carrier))
        (positiveTangentClass P.atlas (Nat.Partition.ofMultiset s)) *
       totalPullback (secondProjection (TopCat.of P.Carrier) (TopCat.of Q.Carrier))
        (positiveTangentClass Q.atlas (Nat.Partition.ofMultiset (lam.parts - s)))) =
      splitNumber P Q lam s := by
  classical
  let X := TopCat.of P.Carrier
  let Y := TopCat.of Q.Carrier
  let z := closedClassValue P.atlas P.closed
  let w := closedClassValue Q.atlas Q.closed
  have hh := congrArg Multiset.sum (Multiset.sub_add_cancel hs)
  rw [Multiset.sum_add, lam.parts_sum] at hh
  have hdeg : s.sum + (lam.parts - s).sum = (m+1)+(n+1) := by omega
  let x := positiveTangentClass P.atlas (Nat.Partition.ofMultiset s) s.sum
  let y := positiveTangentClass Q.atlas (Nat.Partition.ofMultiset (lam.parts - s))
    (lam.parts - s).sum
  have he := CompactDuality.fundamentalClassProduct P.atlas Q.atlas (binaryProduct P Q).atlas
    P.closed Q.closed (binaryProduct P Q).closed
  have hclass :
      totalPullback (firstProjection X Y) (positiveTangentClass P.atlas (Nat.Partition.ofMultiset s)) *
        totalPullback (secondProjection X Y)
          (positiveTangentClass Q.atlas (Nat.Partition.ofMultiset (lam.parts - s))) =
        homogeneous _ (cohomologyCross F₂ X Y s.sum (lam.parts - s).sum x y) := by
    conv_lhs =>
      rw [positiveTangentClass_degree P.atlas, positiveTangentClass_degree Q.atlas]
    exact homogeneous_external x y
  rw [hclass]
  change kronecker F₂ (productSpace X Y) _
    ((homogeneous _ (cohomologyCross F₂ X Y s.sum (lam.parts - s).sum x y)) _) _ = _
  erw [component_homogeneous_cast _ hdeg, ← he]
  by_cases h : s.sum = m + 1
  · let u := Nat.Partition.ofSums (m+1) s h
    let v := Nat.Partition.ofSums (n+1) (lam.parts - s) (complementary_weight lam s ⟨hs,h⟩)
    rw [splitNumber, dite_eq_left ⟨hs,h⟩]
    have hs' := complementary_weight lam s ⟨hs,h⟩
    have hx : (h ▸ x : H F₂ X (m+1)) = positiveTangentClass P.atlas u (m+1) :=
      cast_positiveTangentClass P.atlas s h
    have hy : (hs' ▸ y : H F₂ Y (n+1)) = positiveTangentClass Q.atlas v (n+1) :=
      cast_positiveTangentClass Q.atlas (lam.parts - s) hs'
    change _ = kronecker F₂ X _ (positiveTangentClass P.atlas u _) z *
      kronecker F₂ Y _ (positiveTangentClass Q.atlas v _) w
    refine (exteriorEvaluation_cast (X := X) (Y := Y) h hs' hdeg x y z w).trans ?_
    exact congrArg₂ (· * ·) (congrArg (fun c => kronecker F₂ X (m+1 : ℕ) c z) hx)
      (congrArg (fun c => kronecker F₂ Y (n+1 : ℕ) c w) hy)
  · rw [splitNumber, dite_eq_right (fun h' => h h'.2)]
    exact off_diagonal hdeg.symm (Ne.symm h) x y z w

private theorem binary_number {a b : ℕ} (P : ClosedManifold a) (Q : ClosedManifold b)
    (ha : 0 < a) (hb : 0 < b) (lam : Nat.Partition (a+b)) :
    (binaryProduct P Q).number lam = ∑ s ∈ lam.parts.powerset.toFinset, splitNumber P Q lam s := by
  cases a with
  | zero => omega
  | succ m =>
    cases b with
    | zero => omega
    | succ n =>
      classical
      change evaluation (binaryProduct P Q)
        (tangentClass (binaryProduct P Q).atlas lam) = _
      rw [product_tangentClass P Q]
      erw [map_sum]
      apply Finset.sum_congr rfl
      intro s hs
      exact exterior_split_evaluation P Q lam s (Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hs))

private theorem pairing_of_list
    (hList : ∀ (P : GeneratorFamily), HasTopNumbers P →
      ∀ (l : List ℕ) (hl : ∀ e ∈ l, e ∈ _root_.Specs.JointGeometry.GEO13.bordismParts)
        (lam : Nat.Partition l.sum), lam.parts.card ≤ l.length →
          (listProduct P l hl).number lam = if lam.parts = (l : Multiset ℕ) then 1 else 0) :
    pairing_type := by
  classical
  intro P hP d mu lam hlen
  let l := mu.val.parts.sort
  have hs : l.sum = d := by
    change (↑l : Multiset ℕ).sum = d
    rw [Multiset.sort_eq]
    exact mu.val.parts_sum
  let hl : ∀ e ∈ l, e ∈ _root_.Specs.JointGeometry.GEO13.bordismParts :=
    fun e he => mu.property e ((Multiset.mem_sort (· ≤ ·)).mp he)
  have hcast (d' : ℕ) (hs' : l.sum = d') (lam' : Nat.Partition d')
      (hh : lam'.parts.card ≤ l.length) :
      (hs' ▸ listProduct P l hl : ClosedManifold d').number lam' =
        if lam'.parts = (l : Multiset ℕ) then 1 else 0 := by
    cases hs'
    exact hList P hP l hl lam' hh
  change (hs ▸ listProduct P l hl : ClosedManifold d).number lam = _
  rw [hcast d hs lam (by simpa [l] using hlen), Multiset.sort_eq]
  simp [Nat.Partition.ext_iff]

theorem pairing : pairing_type :=
  pairing_of_list (listProduct_number_of_binary point_number binary_number)

/-- Independence for the canonical instances on the geometric bordism quotient. -/
theorem independentInBordism (P : GeneratorFamily) (hP : HasTopNumbers P) (d : ℕ) :
    ∃ A : AllowedPartition d → Representative d,
      (∀ mu, Nonempty ((onePiece (partitionProduct P mu).atlas).Diffeomorph (A mu).manifold)) ∧
      LinearIndependent (ZMod 2) (fun mu => classOfValue (A mu)) := by
  exact independence_of_numbers pairing P hP d (Bordism.bordismAddCommGroup d)
    (Bordism.classOf_empty d) Bordism.classOf_sum

theorem independent : independent_type := by
  intro P hP d
  exact ⟨Bordism.bordismAddCommGroup d, Bordism.bordismModule d,
    Bordism.classOf_empty d, Bordism.classOf_sum, independentInBordism P hP d⟩

end JointGeometry.Triangular
