import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.ChainSaturation
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SimultaneousRepresentatives
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.SimultaneousWitness

/-! Saturation at a dividing step of a strong chain (SA04). -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra
open ChainSaturationSpec (earlierDividingMeet)
open OperationIdentitiesSpec (signature)
open private homRestrictions from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.ChangeOfDomain
open private isSpecialWNU_pi from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.Projections

universe u

private theorem liftThroughRestriction {n : ℕ} {I : Type} [Finite I]
    {X H Y : Type u} [Finite H] [Finite Y]
    {L : Algebra (signature n) X} {N : Algebra (signature n) H} {P : Algebra (signature n) Y}
    (p : Hom L P) (q : I → Hom L N) (hp : Function.Surjective p)
    (hP : IsSpecialWNU (P.op ())) (hN : IsSpecialWNU (N.op ()))
    (hfree : HasNoProperBinaryAbsorber P ∧ HasNoProperCenter P ())
    {U : Set H} (hU : IsBinaryAbsorber N U ∨ IsCenter N () U)
    (hne : ∃ x : X, ∀ i, q i x ∈ U) :
    ∀ y : Y, ∃ x : X, p x = y ∧ ∀ i, q i x ∈ U := by
  let V : Set Y := {y | ∃ x : X, p x = y ∧ ∀ i, q i x ∈ U}
  have hV : V.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨p x, x, rfl, hx⟩
  have hall := homRestrictions p q hp hP (fun _ => hN) Set.univ (fun _ => U)
  simp only [Set.mem_univ, forall_true_left] at hall
  obtain ⟨hba, hc⟩ := hall hV
  have hfull : V = Set.univ := by
    rcases hU with ⟨hclosed, _, t, ht⟩ | hC
    · obtain ⟨hc', hn', ht'⟩ := hba t (fun _ => hclosed) (fun _ => ht)
      exact hfree.1 V ⟨hc', hn', t, ht'⟩
    · exact hfree.2 V (hc (fun _ => hC)) hV
  intro y
  show y ∈ V
  rw [hfull]
  exact Set.mem_univ _

/-- A subdirect relation with a full column is full when the left algebra
has no proper binary absorber and the right algebra has no proper center. -/
private theorem fullOfFullColumn {n : ℕ} {Y Z : Type u} [Finite Y] [Finite Z] [Nonempty Y]
    {P : Algebra (signature n) Y} {Q : Algebra (signature n) Z}
    {R : Set (Y × Z)} (hR : IsCompatibleRelation P Q R) (hsub : IsSubdirect R)
    (hP : IsSpecialWNU (P.op ())) (hQ : IsSpecialWNU (Q.op ()))
    (hba : HasNoProperBinaryAbsorber P) (hc : HasNoProperCenter Q ())
    (hz : ∃ z : Z, ∀ y : Y, (y, z) ∈ R) :
    ∀ y : Y, ∀ z : Z, (y, z) ∈ R := by
  let Rt : Set (Z × Y) := {v | (v.2, v.1) ∈ R}
  have hRt : IsCompatibleRelation Q P Rt := fun f a ha =>
    hR f (fun i => ((a i).2, (a i).1)) ha
  obtain ⟨hl, hr⟩ := (isSubdirect_iff R).mp hsub
  have hsubt : IsSubdirect Rt := (isSubdirect_iff Rt).mpr ⟨hr, hl⟩
  have hC := isCenter_of_witness (w := ()) (fun _ => hQ.1.2.1.2) hQ hP hba hRt hsubt
  have heq := hc _ hC hz
  intro y z
  have h : z ∈ fullRows Rt := by
    rw [heq]
    exact Set.mem_univ _
  exact h y

private theorem sameClassOfDividingClass {n : ℕ} {A : Type u}
    {M : Algebra (signature n) A} {η : Congruence M} {L H : Set A}
    (hclass : IsDividingClass η L H) {a b : A} (ha : a ∈ L) (hb : b ∈ L) :
    η a b := by
  obtain ⟨q, hq⟩ := hclass
  rw [hq] at ha hb
  exact (η.quotientMap_eq_iff a b).mp (ha.2.trans hb.2.symm)

private theorem memDividingClassOfEq {n : ℕ} {A : Type u}
    {M : Algebra (signature n) A} {η : Congruence M} {L H : Set A}
    (hclass : IsDividingClass η L H) {a b : A} (ha : a ∈ H) (hb : b ∈ L)
    (hab : η.quotientMap a = η.quotientMap b) : a ∈ L := by
  obtain ⟨q, hq⟩ := hclass
  rw [hq] at hb ⊢
  exact ⟨ha, hab.trans hb.2⟩

private abbrev satImage {n : ℕ} {A : Type u} {M : Algebra (signature n) A}
    (σ δ : Congruence M) (E B : Set A) : Set (Quotient σ.toSetoid) :=
  quotientImage σ (saturation δ E ∩ B)

private theorem subsetSatImage {n : ℕ} {A : Type u} {M : Algebra (signature n) A}
    (σ δ : Congruence M) {E B L : Set A} (hEL : E ⊆ L) (hLB : L ⊆ B)
    (hne : E.Nonempty) (hL : IsDividingClass σ L B) :
    quotientImage σ L ⊆ satImage σ δ E B := by
  obtain ⟨a, ha⟩ := hne
  rintro _ ⟨b, hb, rfl⟩
  have hq := (σ.quotientMap_eq_iff a b).mpr (sameClassOfDividingClass hL (hEL ha) hb)
  exact ⟨a, ⟨(mem_saturation_iff δ E a).mpr ⟨a, ha, δ.toSetoid.refl' a⟩,
    hLB (hEL ha)⟩, hq⟩

private theorem satImage_mono {n : ℕ} {A : Type u} {M : Algebra (signature n) A}
    (σ δ : Congruence M) {E H B : Set A} (h : E ⊆ H) :
    satImage σ δ E B ⊆ satImage σ δ H B :=
  Set.image_mono (Set.inter_subset_inter_left _ (Set.preimage_mono (Set.image_mono h)))

private theorem satImage_subset {n : ℕ} {A : Type u} {M : Algebra (signature n) A}
    (σ δ : Congruence M) (E B : Set A) : satImage σ δ E B ⊆ quotientImage σ B :=
  Set.image_mono Set.inter_subset_right

private theorem quotientImage_lt_of_dividingStep {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {σ : Congruence M} {L B : Set A}
    (hstep : IsDividingStep () .D σ L B) :
    quotientImage σ L ⊂ quotientImage σ B := by
  apply lt_of_le_not_ge (Set.image_mono hstep.properSubalgebra.2.le)
  obtain ⟨_, _, _, _, hnt, _⟩ := hstep.1
  obtain ⟨q, hq⟩ := hstep.2.2.2
  let : Nontrivial (quotientImage σ B) := hnt
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (quotientImage σ B)
  intro hle
  apply hxy
  apply Subtype.ext
  obtain ⟨a, ha, hax⟩ := hle x.property
  obtain ⟨b, hb, hby⟩ := hle y.property
  exact hax.symm.trans (((σ.quotientMap_eq_iff a b).mpr
    (sameClassOfDividingClass ⟨q, hq⟩ ha hb)).trans hby)

private theorem chainDomain_mono {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {C B : Set A} (chain : Chain M () C B)
    {i j : Fin (chain.length + 1)} (hij : i ≤ j) :
    chain.domain j ⊆ chain.domain i := by
  have h : Antitone chain.domain := by
    refine Fin.antitone_iff_succ_le.mpr ?_
    intro k
    exact (IsStep.properSubalgebra (chain.step k)).2.le
  exact h hij

private theorem strongInOfChainIndices {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {C B : Set A} (chain : Chain M () C B)
    {i j : Fin (chain.length + 1)} (hij : i ≤ j) :
    IsStrongIn M () (chain.domain j) (chain.domain i) := by
  have hle : i.val ≤ j.val := hij
  let d := j.val - i.val
  have hd : i.val + d = j.val := Nat.add_sub_of_le hle
  let idx (k : Fin (d + 1)) : Fin (chain.length + 1) := ⟨i.val + k.val, by omega⟩
  let idxStep (k : Fin d) : Fin chain.length := ⟨i.val + k.val, by omega⟩
  refine ⟨{
    ambient := chain.ambient
    length := d
    domain := chain.domain ∘ idx
    first := congrArg chain.domain (Fin.ext (Nat.add_zero _))
    last := congrArg chain.domain (Fin.ext hd)
    subalgebra := fun k => chain.subalgebra (idx k)
    label := chain.label ∘ idxStep
    chainType := fun k => chain.chainType (idxStep k)
    step := fun k => chain.step (idxStep k) }⟩

private theorem meet_rel_of_chainDomain {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {C B : Set A} (chain : Chain M () C B)
    (i : Fin chain.length) {a b : A} (ha : a ∈ chain.domain i.castSucc)
    (hb : b ∈ chain.domain i.castSucc) : (earlierDividingMeet chain i).toSetoid a b := by
  apply (Congruence.sInf_rel_iff _ _ _).mpr
  rintro η ⟨j, hji, hj⟩
  have hsub := chainDomain_mono chain (i := j.succ) (j := i.castSucc) (by
    change j.val + 1 ≤ i.val
    omega)
  have hs := chain.step j
  rw [hj] at hs
  exact sameClassOfDividingClass hs.2.2.2 (hsub ha) (hsub hb)

/-- Every target tuple lifts to the indicated domain in one congruence class. -/
private def CoversTuples {n : ℕ} {A : Type u} {M : Algebra (signature n) A}
    (τ α : Congruence M) (B H : Set A) (I : Type) : Prop :=
  ∀ q : I → quotientImage τ B, ∃ a : I → H,
    (∀ i, τ.quotientMap (a i).val = (q i).val) ∧ ∀ i j, α (a i).val (a j).val

private theorem CoversTuples.mono {n : ℕ} {A : Type u} {M : Algebra (signature n) A}
    {τ α : Congruence M} {B G H : Set A} {I : Type}
    (h : CoversTuples τ α B G I) (hGH : G ⊆ H) : CoversTuples τ α B H I := by
  intro q
  obtain ⟨a, ha, hα⟩ := h q
  exact ⟨fun i => ⟨(a i).val, hGH (a i).property⟩, ha, hα⟩

private def tupleWitnesses {n : ℕ} {A : Type u} {M : Algebra (signature n) A}
    (τ α : Congruence M) (B H : Set A) (I : Type) : Set (I → H) :=
  {a | (∀ i, τ.quotientMap (a i).val ∈ quotientImage τ B) ∧
    ∀ i j, α (a i).val (a j).val}

private theorem tupleWitnesses_closed {n : ℕ} {A : Type u} {M : Algebra (signature n) A}
    (τ α : Congruence M) {B H : Set A} (I : Type)
    (hB : IsSubuniverse M B) (hH : IsSubuniverse M H) :
    IsSubuniverse (Algebra.pi fun _ : I => hH.algebra) (tupleWitnesses τ α B H I) := by
  intro f a ha
  constructor
  · intro i
    change τ.quotientMap (M.op f (fun k => (a k i).val)) ∈ quotientImage τ B
    rw [τ.quotientMap.map_op]
    exact quotientImage_isSubuniverse τ hB f _ (fun k => (ha k).1 i)
  · intro i j
    exact α.compatible f (fun k => (a k i).val) (fun k => (a k j).val) (fun k => (ha k).2 i j)

private def tupleWitnessMap {n : ℕ} {A : Type u} {M : Algebra (signature n) A}
    (τ α : Congruence M) {B H : Set A} (I : Type)
    (hB : IsSubuniverse M B) (hH : IsSubuniverse M H) :
    Hom (tupleWitnesses_closed τ α I hB hH).algebra
      (Algebra.pi fun _ : I => quotientImageAlgebra τ hB) :=
  ⟨fun a i => ⟨τ.quotientMap (a.val i).val, a.property.1 i⟩, fun f a =>
    funext fun i => Subtype.ext (τ.quotientMap.map_op f (fun k => (a k |>.val i).val))⟩

private theorem tupleWitnessMap_surj {n : ℕ} {A : Type u} {M : Algebra (signature n) A}
    {τ α : Congruence M} {B H : Set A} {I : Type}
    {hB : IsSubuniverse M B} {hH : IsSubuniverse M H}
    (hall : CoversTuples τ α B H I) : Function.Surjective (tupleWitnessMap τ α I hB hH) := by
  intro q
  obtain ⟨a, ha, hα⟩ := hall q
  refine ⟨⟨a, fun i => ?_, hα⟩, funext fun i => Subtype.ext (ha i)⟩
  rw [ha i]
  exact (q i).property

private theorem tupleProductFree {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {τ : Congruence M} {B : Set A} {I : Type} [Finite I]
    (hB : IsSubuniverse M B) (hdiv : Divides () τ B) :
    let P := Algebra.pi fun _ : I => quotientImageAlgebra τ hB
    IsSpecialWNU (P.op ()) ∧ HasNoProperBinaryAbsorber P ∧ HasNoProperCenter P () := by
  obtain ⟨hM, _, _, _, hnt, hba, hc⟩ := hdiv
  let : Nontrivial (quotientImage τ B) := hnt
  have hw := (IsStrongAmbient.quotientImage hM τ hB).2
  refine ⟨isSpecialWNU_pi (fun _ : I => (quotientImageAlgebra τ hB).op ())
    hw.1.1 (fun _ => hw), ?_⟩
  exact noProperBinaryAbsorber_and_noProperCenter_pi
    (fun _ : I => quotientImageAlgebra τ hB) ()
    (fun _ _ => hw.1.2.1.2) (fun _ => hw) (fun _ => ⟨hba, hc⟩)

private theorem restrictTupleWitnesses {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {τ α : Congruence M} {B H G : Set A} {I : Type} [Finite I]
    (hB : IsSubuniverse M B) (hH : IsSubuniverse M H)
    (hM : IsStrongAmbient M ()) (hdiv : Divides () τ B)
    (hU : BinaryAbsorbsIn hH G ∨ CenterIn () hH G)
    (hne : (G ∩ B).Nonempty) (hall : CoversTuples τ α B H I) :
    CoversTuples τ α B G I := by
  let p := tupleWitnessMap τ α I hB hH
  let q (i : I) := (Hom.piProj (fun _ : I => hH.algebra) i).comp
    (tupleWitnesses_closed τ α I hB hH).inclusion
  have hGH : G ⊆ H := hU.elim And.left And.left
  have hex : ∃ a, ∀ i, q i a ∈ subsetIn G H := by
    obtain ⟨x, hxG, hxB⟩ := hne
    refine ⟨⟨fun _ => ⟨x, hGH hxG⟩,
      fun _ => ⟨x, hxB, rfl⟩, fun _ _ => α.toSetoid.refl' x⟩, fun _ => hxG⟩
  obtain ⟨hw, hfree⟩ := tupleProductFree (I := I) hB hdiv
  have hlift := liftThroughRestriction p q (tupleWitnessMap_surj hall) hw
    (IsStrongAmbient.subuniverse hM hH).2 hfree (hU.imp And.right And.right) hex
  intro y
  obtain ⟨a, hq, ha⟩ := hlift y
  exact ⟨fun i => ⟨(a.val i).val, ha i⟩,
    fun i => congrArg Subtype.val (congrFun hq i), a.property.2⟩

private theorem memSatImage_iff {n : ℕ} {A : Type u} {M : Algebra (signature n) A}
    (σ δ : Congruence M) (E H : Set A) (z : Quotient σ.toSetoid) :
    z ∈ satImage σ δ E H ↔
      ∃ a ∈ E, ∃ b ∈ H, δ a b ∧ σ.quotientMap b = z := by
  constructor
  · rintro ⟨b, ⟨hb, hH⟩, rfl⟩
    obtain ⟨a, ha, hab⟩ := (mem_saturation_iff δ E b).mp hb
    exact ⟨a, ha, b, hH, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, he⟩
    exact ⟨b, ⟨(mem_saturation_iff δ E b).mpr ⟨a, ha, hab⟩, hb⟩, he⟩

private theorem graphOfTwoHoms_closed {n : ℕ} {X Y Z : Type u}
    {L : Algebra (signature n) X} {P : Algebra (signature n) Y} {Q : Algebra (signature n) Z}
    (p : Hom L P) (q : Hom L Q) :
    IsCompatibleRelation P Q {z | ∃ x, p x = z.1 ∧ q x = z.2} := by
  intro f z hz
  choose x hx hy using hz
  refine ⟨L.op f x, ?_, ?_⟩
  · rw [p.map_op, funext hx]
    rfl
  · rw [q.map_op, funext hy]
    rfl

/-- Preserve all tuples when capping their witnesses by an earlier dividing class. -/
private theorem matchRecordedClass {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {τ α η : Congruence M} {B H G : Set A}
    {I : Type} [Finite I] (e : I → quotientImage τ B) (he : Function.Surjective e)
    (i₀ : I)
    (hB : IsSubuniverse M B) (hH : IsSubuniverse M H) (hdiv : Divides () τ B)
    (hstep : IsDividingStep () .D η G H) (hα : α ≤ η)
    (hproj : satImage η τ B H = quotientImage η H ∨
      satImage η τ B H = quotientImage η G)
    (hall : CoversTuples τ α B H I) :
    CoversTuples τ α B G I := by
  let W := tupleWitnesses_closed τ α I hB hH
  let p := tupleWitnessMap τ α I hB hH
  let coord (i : I) := (Hom.piProj (fun _ : I => hH.algebra) i).comp W.inclusion
  let q := (quotientImageMap η hH).comp (coord i₀)
  have hp : Function.Surjective p := tupleWitnessMap_surj hall
  have hsame (a : tupleWitnesses τ α B H I) (i : I) :
      η.quotientMap (a.val i).val = (q a).val :=
    (η.quotientMap_eq_iff _ _).mpr ((Congruence.le_iff.mp hα) (a.property.2 i i₀))
  obtain ⟨b, hb⟩ := hstep.2.2.1
  let v := quotientImageMap η hH ⟨b, hstep.properSubalgebra.2.le hb⟩
  suffices h : ∀ y, ∃ a, p a = y ∧ q a = v by
    intro y
    obtain ⟨a, hy, ha⟩ := h y
    refine ⟨fun i => ⟨(a.val i).val, memDividingClassOfEq hstep.2.2.2
      (a.val i).property hb ((hsame a i).trans (congrArg Subtype.val ha))⟩,
      fun i => congrArg Subtype.val (congrFun hy i), a.property.2⟩
  rcases hproj with hfull | hsingle
  · let R : Set ((I → quotientImage τ B) × quotientImage η H) :=
      {z | ∃ a, p a = z.1 ∧ q a = z.2}
    have hq : Function.Surjective q := by
      intro z
      have hz := (Set.ext_iff.mp hfull z.val).mpr z.property
      obtain ⟨c, hcB, a, haH, hca, hza⟩ := (memSatImage_iff η τ B H z.val).mp hz
      have hqa : τ.quotientMap a ∈ quotientImage τ B :=
        ⟨c, hcB, (τ.quotientMap_eq_iff c a).mpr hca⟩
      exact ⟨⟨fun _ => ⟨a, haH⟩, fun _ => hqa,
        fun _ _ => α.toSetoid.refl' a⟩, Subtype.ext hza⟩
    have hsub : IsSubdirect R := by
      refine (isSubdirect_iff R).mpr ⟨?_, ?_⟩
      · intro y
        obtain ⟨a, ha⟩ := hp y
        exact ⟨q a, a, ha, rfl⟩
      · intro z
        obtain ⟨a, ha⟩ := hq z
        exact ⟨p a, a, rfl, ha⟩
    -- Reindex a lift of the enumeration to obtain every tuple in this column.
    obtain ⟨a, ha⟩ := hp e
    have hcol : ∃ z, ∀ y, (y, z) ∈ R := by
      refine ⟨q a, fun y => ?_⟩
      choose ix hix using fun i : I => he (y i)
      let a' : tupleWitnesses τ α B H I :=
        ⟨fun i => a.val (ix i), fun i => a.property.1 (ix i),
          fun i j => a.property.2 (ix i) (ix j)⟩
      refine ⟨a', funext fun i => ?_, Subtype.ext (hsame a (ix i₀))⟩
      change p a (ix i) = y i
      rw [ha, hix]
    obtain ⟨hw, hba, _⟩ := tupleProductFree (I := I) hB hdiv
    obtain ⟨hM, _, _, _, _, _, hc⟩ := hstep.1
    let : Nonempty (I → quotientImage τ B) := ⟨e⟩
    exact fun y => fullOfFullColumn (graphOfTwoHoms_closed p q) hsub hw
      (IsStrongAmbient.quotientImage hM η hH).2 hba hc hcol y v
  · intro y
    obtain ⟨a, ha⟩ := hp y
    have hmem : (q a).val ∈ satImage η τ B H := by
      obtain ⟨c, hc, heq⟩ := a.property.1 i₀
      exact (memSatImage_iff η τ B H _).mpr
        ⟨c, hc, (a.val i₀).val, (a.val i₀).property,
          (τ.quotientMap_eq_iff _ _).mp heq, rfl⟩
    rw [hsingle] at hmem
    obtain ⟨c, hc, heq⟩ := hmem
    apply Exists.intro a
    refine ⟨ha, Subtype.ext ?_⟩
    exact heq.symm.trans ((η.quotientMap_eq_iff c b).mpr
      (sameClassOfDividingClass hstep.2.2.2 hc hb))

private def saturationWitnesses {n : ℕ} {A : Type u} {M : Algebra (signature n) A}
    (δ : Congruence M) (E B : Set A) : Set (E × B) :=
  {z | δ z.1.val z.2.val}

private theorem saturationWitnesses_closed {n : ℕ} {A : Type u} {M : Algebra (signature n) A}
    (δ : Congruence M) {E B : Set A} (hE : IsSubuniverse M E) (hB : IsSubuniverse M B) :
    IsSubuniverse (hE.algebra.prod hB.algebra) (saturationWitnesses δ E B) :=
  fun f a ha => δ.compatible f (fun k => (a k).1.val) (fun k => (a k).2.val) ha

private def saturationWitnessMap {n : ℕ} {A : Type u} {M : Algebra (signature n) A}
    (σ δ : Congruence M) {E B : Set A} (hE : IsSubuniverse M E) (hB : IsSubuniverse M B) :
    Hom (saturationWitnesses_closed δ hE hB).algebra (quotientImageAlgebra σ hB) :=
  (quotientImageMap σ hB).comp ((Hom.prodSnd hE.algebra hB.algebra).comp
    (saturationWitnesses_closed δ hE hB).inclusion)

private theorem saturationWitnessMap_surj {n : ℕ} {A : Type u}
    {M : Algebra (signature n) A} {σ δ : Congruence M} {E B : Set A}
    {hE : IsSubuniverse M E} {hB : IsSubuniverse M B}
    (hall : satImage σ δ E B = quotientImage σ B) :
    Function.Surjective (saturationWitnessMap σ δ hE hB) := by
  intro z
  have hz := (Set.ext_iff.mp hall z.val).mpr z.property
  obtain ⟨a, ha, b, hb, hab, heq⟩ := (memSatImage_iff σ δ E B _).mp hz
  exact ⟨⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩, Subtype.ext heq⟩

private theorem restrictSaturationWitnesses {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {σ δ : Congruence M} {B H G : Set A}
    (hB : IsSubuniverse M B) (hH : IsSubuniverse M H)
    (hdiv : Divides () σ B) (hGB : G ⊆ B)
    (hU : BinaryAbsorbsIn hH G ∨ CenterIn () hH G) (hne : G.Nonempty)
    (hall : satImage σ δ H B = quotientImage σ B) :
    satImage σ δ G B = quotientImage σ B := by
  let p := saturationWitnessMap σ δ hH hB
  let q := (Hom.prodFst hH.algebra hB.algebra).comp
    (saturationWitnesses_closed δ hH hB).inclusion
  obtain ⟨hM, _, _, _, _, hba, hc⟩ := hdiv
  obtain ⟨x, hx⟩ := hne
  have hGH : G ⊆ H := hU.elim And.left And.left
  have hex : ∃ a, ∀ _ : Unit, q a ∈ subsetIn G H :=
    ⟨⟨(⟨x, hGH hx⟩, ⟨x, hGB hx⟩), δ.toSetoid.refl' x⟩, fun _ => hx⟩
  have hlift := liftThroughRestriction p (fun _ : Unit => q)
    (saturationWitnessMap_surj hall) (IsStrongAmbient.quotientImage hM σ hB).2
    (IsStrongAmbient.subuniverse hM hH).2 ⟨hba, hc⟩ (hU.imp And.right And.right) hex
  refine Set.Subset.antisymm (satImage_subset σ δ G B) ?_
  intro z hz
  obtain ⟨a, he, ha⟩ := hlift ⟨z, hz⟩
  exact (memSatImage_iff σ δ G B _).mpr
    ⟨a.val.1.val, ha (), a.val.2.val, a.val.2.property, a.property, congrArg Subtype.val he⟩

private theorem saturationThroughDividingStep {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {σ δ η : Congruence M} {B L H G : Set A}
    (hB : IsSubuniverse M B) (hH : IsSubuniverse M H)
    (hfirst : IsDividingStep () .D σ L B) (hlast : IsDividingStep () .D η G H)
    (hHL : H ⊆ L) (hall : satImage σ δ H B = quotientImage σ B) :
    satImage σ δ G B = quotientImage σ B := by
  let p := saturationWitnessMap σ δ hH hB
  let q := (quotientImageMap η hH).comp ((Hom.prodFst hH.algebra hB.algebra).comp
    (saturationWitnesses_closed δ hH hB).inclusion)
  let R : Set (quotientImage η H × quotientImage σ B) :=
    {z | ∃ a, q a = z.1 ∧ p a = z.2}
  have hp : Function.Surjective p := saturationWitnessMap_surj hall
  have hHB := hHL.trans hfirst.properSubalgebra.2.le
  obtain ⟨x, hx⟩ := hlast.2.2.1
  let z₀ := quotientImageMap σ hB ⟨x, hHB (hlast.properSubalgebra.2.le hx)⟩
  have hcol (y : quotientImage η H) : (y, z₀) ∈ R := by
    obtain ⟨a, ha⟩ := quotientImageMap_surjective η hH y
    refine ⟨⟨(a, ⟨a.val, hHB a.property⟩), δ.toSetoid.refl' a.val⟩, ha, Subtype.ext ?_⟩
    exact (σ.quotientMap_eq_iff _ _).mpr (sameClassOfDividingClass
      hfirst.2.2.2 (hHL a.property) (hHL (hlast.properSubalgebra.2.le hx)))
  have hsub : IsSubdirect R := by
    refine (isSubdirect_iff R).mpr ⟨fun y => ⟨z₀, hcol y⟩, ?_⟩
    intro z
    obtain ⟨a, ha⟩ := hp z
    exact ⟨q a, a, rfl, ha⟩
  obtain ⟨hM, _, _, _, _, _, hc⟩ := hfirst.1
  obtain ⟨_, _, _, _, hnt, hba, _⟩ := hlast.1
  let : Nontrivial (quotientImage η H) := hnt
  have hR := fullOfFullColumn (graphOfTwoHoms_closed q p) hsub
    (IsStrongAmbient.quotientImage hM η hH).2 (IsStrongAmbient.quotientImage hM σ hB).2
    hba hc ⟨z₀, hcol⟩
  refine Set.Subset.antisymm (satImage_subset σ δ G B) ?_
  intro z hz
  let y := quotientImageMap η hH ⟨x, hlast.properSubalgebra.2.le hx⟩
  obtain ⟨a, ha, he⟩ := hR y ⟨z, hz⟩
  have haG : a.val.1.val ∈ G :=
    memDividingClassOfEq hlast.2.2.2 a.val.1.property hx (congrArg Subtype.val ha)
  exact (memSatImage_iff σ δ G B _).mpr
    ⟨a.val.1.val, haG, a.val.2.val, a.val.2.property, a.property, congrArg Subtype.val he⟩

private theorem earlierDividingMeet_le {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {C B : Set A} {η : Congruence M}
    (chain : Chain M () C B) {j i : Fin chain.length} (hji : j < i)
    (hj : chain.label j = .D η) :
    earlierDividingMeet chain i ≤ η :=
  sInf_le ⟨j, hji, hj⟩

private theorem fullAtDividingStep {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {C : Set A} (chain : Chain M () C Set.univ)
    (i : Fin chain.length) {σ δ : Congruence M} (hlabel : chain.label i = .D σ)
    (hα : ¬ δ ⊓ earlierDividingMeet chain i ≤ σ)
    (hprev : ∀ j : Fin chain.length, j < i → ∀ {η : Congruence M},
      chain.label j = .D η →
      let P := satImage η σ (chain.domain i.castSucc) (chain.domain j.castSucc)
      P = quotientImage η (chain.domain j.castSucc) ∨
        P = quotientImage η (chain.domain j.succ)) :
    satImage σ δ (chain.domain i.succ) (chain.domain i.castSucc) =
      quotientImage σ (chain.domain i.castSucc) := by
  classical
  let B := chain.domain i.castSucc
  let α := δ ⊓ earlierDividingMeet chain i
  have hstep := chain.step i
  rw [hlabel] at hstep
  have hstep : IsDividingStep () .D σ (chain.domain i.succ) B := hstep
  have hB : IsSubuniverse M B := (chain.subalgebra i.castSucc).1
  have hBne : B.Nonempty := (chain.subalgebra i.castSucc).2
  obtain ⟨m, e, he⟩ : ∃ m : ℕ, ∃ e : Fin m → quotientImage σ B, Function.Surjective e := by
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (quotientImage σ B)
    exact ⟨m, e.symm, e.symm.surjective⟩
  obtain ⟨c, hc⟩ := hstep.2.2.1
  have hcB : c ∈ B := hstep.properSubalgebra.2.le hc
  let cQ : quotientImage σ B := ⟨σ.quotientMap c, c, hcB, rfl⟩
  obtain ⟨i₀, hi₀⟩ := he cQ
  have hcover (j : Fin (chain.length + 1)) :
      j ≤ i.castSucc → CoversTuples σ α B (chain.domain j) (Fin m) := by
    induction j using Fin.induction with
    | zero =>
      intro _ q
      obtain ⟨x, a, ha⟩ := simultaneousRepresentatives hstep.1 hα q
      refine ⟨fun j => ⟨a j, ?_⟩, fun j => (ha j).1,
        fun j k => α.toSetoid.trans' (α.toSetoid.symm' (ha j).2) (ha k).2⟩
      rw [chain.first]
      exact Set.mem_univ _
    | succ j ih =>
      intro hj
      have hj' : j.val + 1 ≤ i.val := hj
      have hji : j < i := Nat.lt_of_succ_le hj'
      have hpar : j.castSucc ≤ i.castSucc := Nat.le_of_succ_le hj'
      have hs := chain.step j
      have hne : (chain.domain j.succ ∩ B).Nonempty := by
        obtain ⟨b, hb⟩ := hBne
        exact ⟨b, chainDomain_mono chain hj hb, hb⟩
      cases ht : chain.label j with
      | BA =>
        rw [ht] at hs
        obtain ⟨_, _, hH, hBA⟩ := hs
        exact restrictTupleWitnesses hB hH chain.ambient hstep.1 (Or.inl hBA) hne (ih hpar)
      | C =>
        rw [ht] at hs
        obtain ⟨_, _, hH, hC⟩ := hs
        exact restrictTupleWitnesses hB hH chain.ambient hstep.1 (Or.inr hC) hne (ih hpar)
      | S =>
        rw [ht] at hs
        obtain ⟨_, _, hH, G, hG, hGC⟩ := hs
        have hGB := IsSimultaneous.inter_nonempty_of_isStrongIn hGC
          (strongInOfChainIndices chain hpar)
        exact (restrictTupleWitnesses hB hH chain.ambient hstep.1 (Or.inl hGC.1)
          hGB (ih hpar)).mono hG
      | D η =>
        rw [ht] at hs
        exact matchRecordedClass e he i₀ hB (chain.subalgebra j.castSucc).1
          hstep.1 hs (inf_le_right.trans (earlierDividingMeet_le chain hji ht))
          (hprev j hji ht) (ih hpar)
      | L _ | PC _ | multiple _ =>
        have h := chain.chainType j
        rw [ht] at h
        exact False.elim h
  obtain ⟨a, ha, hsame⟩ := hcover i.castSucc le_rfl e
  have hc' : (a i₀).val ∈ chain.domain i.succ :=
    memDividingClassOfEq hstep.2.2.2 (a i₀).property hc
      ((ha i₀).trans (congrArg Subtype.val hi₀))
  refine Set.Subset.antisymm (satImage_subset σ δ _ _) ?_
  intro z hz
  obtain ⟨j, hj⟩ := he ⟨z, hz⟩
  apply (memSatImage_iff σ δ (chain.domain i.succ) B z).mpr
  refine ⟨(a i₀).val, hc', (a j).val, (a j).property, ?_,
    (ha j).trans (congrArg Subtype.val hj)⟩
  exact ((Congruence.inf_rel_iff _ _ _ _).mp (hsame i₀ j)).1

private theorem saturation_eq_selected_of_le {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {C : Set A} (chain : Chain M () C Set.univ)
    (i : Fin chain.length) {k : Fin (chain.length + 1)} (hik : i.succ ≤ k)
    {σ δ : Congruence M} (hlabel : chain.label i = .D σ)
    (hle : δ ⊓ earlierDividingMeet chain i ≤ σ) :
    satImage σ δ (chain.domain k) (chain.domain i.castSucc) =
      quotientImage σ (chain.domain i.succ) := by
  have hs := chain.step i
  rw [hlabel] at hs
  have hs : IsDividingStep () .D σ (chain.domain i.succ) (chain.domain i.castSucc) := hs
  have hEL := chainDomain_mono chain hik
  have hLB := hs.properSubalgebra.2.le
  refine Set.Subset.antisymm ?_
    (subsetSatImage σ δ hEL hLB (chain.subalgebra k).2 hs.2.2.2)
  intro z hz
  obtain ⟨a, ha, b, hb, hab, hq⟩ := (memSatImage_iff σ δ _ _ z).mp hz
  have haL := hEL ha
  have hα : (δ ⊓ earlierDividingMeet chain i).toSetoid a b :=
    (Congruence.inf_rel_iff _ _ _ _).mpr ⟨hab, meet_rel_of_chainDomain chain i (hLB haL) hb⟩
  have hσ := (Congruence.le_iff.mp hle) hα
  exact ⟨a, haL, ((σ.quotientMap_eq_iff _ _).mpr hσ).trans hq⟩

private theorem saturationForPrefix {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {C : Set A} (chain : Chain M () C Set.univ) (k : ℕ)
    (hk : k ≤ chain.length) (i : Fin chain.length) (hik : i.val < k)
    {σ δ : Congruence M} (hlabel : chain.label i = .D σ)
    (hnle : ¬ δ ⊓ earlierDividingMeet chain i ≤ σ) :
    satImage σ δ (chain.domain ⟨k, by omega⟩) (chain.domain i.castSucc) =
      quotientImage σ (chain.domain i.castSucc) := by
  classical
  induction k using Nat.strong_induction_on generalizing i σ δ with
  | h k ih =>
    have hs := chain.step i
    rw [hlabel] at hs
    have hs : IsDividingStep () .D σ (chain.domain i.succ) (chain.domain i.castSucc) := hs
    by_cases heq : k = i.val + 1
    · have he : (⟨k, by omega⟩ : Fin (chain.length + 1)) = i.succ := Fin.ext heq
      rw [he]
      refine fullAtDividingStep chain i hlabel hnle ?_
      intro j hji η hη
      by_cases hle : σ ⊓ earlierDividingMeet chain j ≤ η
      · exact Or.inr (saturation_eq_selected_of_le chain j (k := i.castSucc)
          (Nat.succ_le_of_lt hji) hη hle)
      · exact Or.inl (ih i.val (by omega) (by omega) j hji hη hle)
    · let j : Fin chain.length := ⟨k - 1, by omega⟩
      have hj : j.val = k - 1 := rfl
      have hji : i.val < j.val := by omega
      have he : (⟨k, by omega⟩ : Fin (chain.length + 1)) = j.succ := Fin.ext (by
        change k = j.val + 1
        omega)
      rw [he]
      have hall := ih j.val (by omega) (Nat.le_of_lt j.isLt) i hji hlabel hnle
      change satImage σ δ (chain.domain j.castSucc) (chain.domain i.castSucc) =
        quotientImage σ (chain.domain i.castSucc) at hall
      have hHL := chainDomain_mono chain (i := i.succ) (j := j.castSucc) (Nat.succ_le_of_lt hji)
      have hHB := hHL.trans hs.properSubalgebra.2.le
      have hGne := (chain.subalgebra j.succ).2
      have hB := (chain.subalgebra i.castSucc).1
      have ht := chain.step j
      cases hl : chain.label j with
      | BA =>
        rw [hl] at ht
        obtain ⟨_, _, hH, hBA⟩ := ht
        exact restrictSaturationWitnesses hB hH hs.1 (hBA.1.trans hHB)
          (Or.inl hBA) hGne hall
      | C =>
        rw [hl] at ht
        obtain ⟨_, _, hH, hC⟩ := ht
        exact restrictSaturationWitnesses hB hH hs.1 (hC.1.trans hHB)
          (Or.inr hC) hGne hall
      | S =>
        rw [hl] at ht
        obtain ⟨_, _, hH, G, hG, hGC⟩ := ht
        have hne := (BinaryAbsorbsIn.isNonemptySubalgebra hGC.1).2
        have hfull := restrictSaturationWitnesses hB hH hs.1 (hGC.1.1.trans hHB)
          (Or.inl hGC.1) hne hall
        refine Set.Subset.antisymm (satImage_subset σ δ _ _) ?_
        rw [← hfull]
        exact satImage_mono σ δ hG
      | D η =>
        rw [hl] at ht
        exact saturationThroughDividingStep hB (chain.subalgebra j.castSucc).1
          hs ht hHL hall
      | L _ | PC _ | multiple _ =>
        have h := chain.chainType j
        rw [hl] at h
        exact False.elim h

/-- Saturation along a chain from the ambient algebra reaches every class of
the dividing parent, or exactly the class selected at that step. In the
second case the divider contains the indicated intersection of congruences. -/
theorem saturationAtDividingStep : ChainSaturationSpec.saturationAtDividingStep := by
  classical
  intro n A _ M C chain i σ hlabel δ
  dsimp only
  have hk : i.succ ≤ Fin.last chain.length := by
    change i.val + 1 ≤ chain.length
    omega
  have hlast := congrArg (fun E => satImage σ δ E (chain.domain i.castSucc)) chain.last
  change (satImage σ δ C _ = _ ∨ satImage σ δ C _ = _) ∧
    (satImage σ δ C _ = _ → _)
  rw [← hlast]
  by_cases hle : δ ⊓ earlierDividingMeet chain i ≤ σ
  · exact ⟨Or.inr (saturation_eq_selected_of_le chain i hk hlabel hle), fun _ => hle⟩
  · have hfull := saturationForPrefix chain chain.length le_rfl i i.isLt hlabel hle
    refine ⟨Or.inl hfull, fun hsingle => ?_⟩
    have hs := chain.step i
    rw [hlabel] at hs
    exact False.elim ((quotientImage_lt_of_dividingStep hs).ne (hsingle.symm.trans hfull))

end TopicsUA.CSP.Strong
