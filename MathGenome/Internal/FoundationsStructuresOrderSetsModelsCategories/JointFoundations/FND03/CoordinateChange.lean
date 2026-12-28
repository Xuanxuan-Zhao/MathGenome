import Mathlib.RingTheory.Flat.Localization
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CoordinateChange
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Coordinates
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.NoDefect
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LiftResidue
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Henselization
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField
universe u v
variable {K : Type u} [Field K] {F L : Type v} [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    {A : ValuationSubring K} {B : ValuationSubring F} {C : ValuationSubring L}
    (i : IsValuedEmbedding A B (algebraMap K F))
    (j : IsValuedEmbedding B C (algebraMap F L))
    (k : IsValuedEmbedding A C (algebraMap K L))

private lemma sidesTower :
    valueMap k = valueMap j ∘ valueMap i ∧
    residueMap k = (residueMap j).comp (residueMap i) := by
  generalize he : algebraMap K L = f at k ⊢
  rw [IsScalarTower.algebraMap_eq K F L] at he
  subst f
  exact side_comp i j k

include i j in
private lemma baseChange [FiniteDimensional F L] {p : ℕ} (b : CoordinateBase i p) :
    CoordinateBase k p := by
  obtain ⟨hp,hc,ha,hh,hr,ht,hd⟩ := b
  have sc := sidesTower i j k
  let := (residueMap i).toAlgebra
  let := (residueMap j).toAlgebra
  let := (residueMap k).toAlgebra
  have : IsScalarTower (Residue A) (Residue B) (Residue C) :=
    IsScalarTower.of_algebraMap_eq' sc.2
  have : FiniteDimensional (Residue B) (Residue C) :=
    (fundamental_inequality j inferInstance).2.1
  have td : Algebra.trdeg K L = Algebra.trdeg K F := by
    rw [← trdeg_add_eq K F, trdeg_eq_zero (R := F), add_zero]
  refine ⟨hp,⟨fun n => by rw [← map_natCast (residueMap j), map_eq_zero_iff _ (residueMap j).injective, CharP.cast_eq_zero_iff _ p]⟩,
    ha,henselian_algebraic hh j,(algebraicRank j).trans hr,td.trans ht,?_⟩
  change Algebra.trdeg K L = rationalRank k + Algebra.trdeg (Residue A) (Residue C)
  refine le_antisymm ?_ (Gauss.inequality k)
  rw [td, show Algebra.trdeg K F = rationalRank i + Algebra.trdeg (Residue A) (Residue B) from hd,
    ← trdeg_add_eq (Residue A) (Residue B) (A := Residue C), trdeg_eq_zero (R := Residue B), add_zero]
  apply add_le_add_left
  have e (x : Gamma A) : valueHom k x = valueHom j (valueHom i x) := congrFun sc.1 x
  let q := QuotientAddGroup.map (valueHom i).range (valueHom k).range (valueHom j)
    (by rintro _ ⟨x,rfl⟩; exact ⟨x,e x⟩)
  have inj : Function.Injective q := by
    apply (injective_iff_map_eq_zero q).mpr
    intro x hx
    obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective (valueHom i).range x
    obtain ⟨a,he⟩ := (QuotientAddGroup.eq_zero_iff (N := (valueHom k).range)
      (valueHom j g)).mp hx
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,(side_embeddings j).1 ((e a).symm.trans he)⟩
  have := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  exact LinearMap.rank_le_of_injective (q.toIntLinearMap.baseChange ℚ)
    (Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) q.toIntLinearMap inj)

open private henselian_of_closed from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselData

private lemma moveHenselization {E H D M : Type v} [Field E] [Field H] [Field D] [Field M]
    [Algebra E H] [Algebra D M] {U : ValuationSubring E} {V : ValuationSubring H}
    {W : ValuationSubring D} {Z : ValuationSubring M}
    (h : IsHenselization.{v,v,v} U V)
    (a : E →+* D) (b : H →+* M) (sa : Function.Surjective a) (sb : Function.Surjective b)
    (ha : IsValuedEmbedding U W a) (hb : IsValuedEmbedding V Z b)
    (comm : ∀ x, b (algebraMap E H x) = algebraMap D M (a x)) :
    IsHenselization.{v,v,v} W Z := by
  let e := RingEquiv.ofBijective b ⟨b.injective,sb⟩
  have be (x : M) : b (e.symm x) = x := e.apply_symm_apply _
  have inv : IsValuedEmbedding Z V e.symm.toRingHom := by
    intro x y
    change _ ↔ Divides V (e.symm x) (e.symm y)
    rw [hb,be,be]
  refine ⟨?_,?_,henselian_of_closed inv h.2.2.1 (fun _ _ x _ => e.symm.surjective x),?_⟩
  · let := a.toAlgebra
    let := b.toAlgebra
    let := (b.comp (algebraMap E H)).toAlgebra
    have : IsScalarTower E H M := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower E D M := IsScalarTower.of_algebraMap_eq comm
    have := h.1
    have : Module.Finite H M := Module.Finite.of_surjective (Algebra.linearMap H M) sb
    have := Algebra.IsAlgebraic.trans E H M
    exact Algebra.IsAlgebraic.tower_top (K := E) D
  · intro x y
    obtain ⟨x,rfl⟩ := sa x
    obtain ⟨y,rfl⟩ := sa y
    rw [← ha,← comm,← comm,← hb]
    exact h.2.1 x y
  · intro T _ R hr f hf
    obtain ⟨g,⟨hg,eg⟩,ug⟩ := h.2.2.2 T R hr _ (embedding_comp ha hf)
    refine ⟨g.comp e.symm.toRingHom,⟨embedding_comp inv hg,?_⟩,?_⟩
    · ext z
      obtain ⟨x,rfl⟩ := sa z
      simp only [RingHom.comp_apply, ← comm, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [show e.symm (b _) = _ from e.symm_apply_apply (algebraMap E H x)]
      exact DFunLike.congr_fun eg x
    · rintro l ⟨hl,el⟩
      have eq : l.comp b = g := ug _ ⟨embedding_comp hb hl, by
        ext x
        simp only [RingHom.comp_apply, comm]
        exact DFunLike.congr_fun el (a x)⟩
      ext x
      exact (congrArg l (be x).symm).trans (DFunLike.congr_fun eq (e.symm x))

private lemma fullDegree (D : IntermediateField F L) [FiniteDimensional F L]
    (e : Module.finrank F D = Module.finrank F L) : D = ⊤ := by
  apply finrank_eq_one_iff_eq_top.mp
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := F) (M := D))
  rw [Module.finrank_mul_finrank, mul_one, e]

private lemma liftGenerator [FiniteDimensional F L] (hc : Henselian C)
    (he : ramificationIndex j = 1) (hd : DegreeEquality j)
    (hs : letI := (residueMap j).toAlgebra
          Algebra.IsSeparable (Residue B) (Residue C)) :
    ∃ x : L, F⟮x⟯ = ⊤ := by
  let := (residueMap j).toAlgebra
  have : FiniteDimensional (Residue B) (Residue C) :=
    (fundamental_inequality j inferInstance).2.1
  have : Algebra.IsSeparable (Residue B) (Residue C) := hs
  obtain ⟨a,ha⟩ := Field.exists_primitive_element (Residue B) (Residue C)
  obtain ⟨_,_,_,x,hx,_,hu⟩ := lift_minimal_residue j a hc (Algebra.IsSeparable.isSeparable _ _)
  refine ⟨x,fullDegree _ ?_⟩
  unfold DegreeEquality at hd
  rw [hu.2.1,hx,← adjoin.finrank (IsIntegral.of_finite (Residue B) a),ha,finrank_top',hd,he,one_mul]
  rfl

private lemma saturated [IsAlgClosed K] (g : Gamma B) (n : ℕ) (hn : 0 < n)
    (h : n • g ∈ (valueHom i).range) : g ∈ (valueHom i).range := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨a,rfl⟩ := value_divisible A d n hn
  rw [map_nsmul] at hd
  exact ⟨a,nsmul_right_injective hn.ne' hd⟩

private lemma rationalize_ne [IsAlgClosed K] {g : Gamma B} (h : g ∉ (valueHom i).range) :
    Gauss.rationalize i g ≠ 0 := by
  intro e
  let D := (valueHom i).range
  let m := TensorProduct.mk ℤ ℚ (Gamma B ⧸ D) 1
  have ez : m (QuotientAddGroup.mk' D g) = 0 := e
  obtain ⟨n,hn⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) m).mp ez
  change n.val • QuotientAddGroup.mk' D g = 0 at hn
  rw [← map_zsmul] at hn
  have mem : n.val • g ∈ D := (QuotientAddGroup.eq_zero_iff _).mp hn
  apply h
  apply saturated i g n.val.natAbs (Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero n.property))
  rw [← Nat.cast_smul_eq_nsmul ℤ,Int.natCast_natAbs]
  rcases abs_choice n.val with he|he
  · rwa [he]
  · rw [he,neg_smul]; exact D.neg_mem mem

private lemma notBoth {p : ℕ} (h : CoordinateBase i p) :
    letI := (residueMap i).toAlgebra
    0 < rationalRank i → 0 < Algebra.trdeg (Residue A) (Residue B) → False := by
  let := (residueMap i).toAlgebra
  intro a b
  have le := Gauss.inequality i
  change rationalRank i + Algebra.trdeg (Residue A) (Residue B) ≤ Algebra.trdeg K F at le
  rw [h.2.2.2.2.2.1] at le
  have bad := (add_le_add le_rfl (Cardinal.one_le_iff_pos.mpr b)).trans le
  have z := (Cardinal.add_le_add_iff_of_lt_aleph0 Cardinal.one_lt_aleph0).mp
    (show rationalRank i + 1 ≤ 0 + 1 by rwa [zero_add])
  exact a.not_ge z

private lemma rrPos [IsAlgClosed K] {g : Gamma B} (h : g ∉ (valueHom i).range) :
    0 < rationalRank i := rank_pos_iff_exists_ne_zero.mpr ⟨_,rationalize_ne i h⟩

include i k in
private lemma residueIndex {p : ℕ} {t : F} (b : CoordinateBase k p)
    (ht : ResidueTranscendental k (algebraMap F L t)) : ramificationIndex j = 1 := by
  have := b.2.2.1
  let := (residueMap k).toAlgebra
  apply AddSubgroup.index_eq_one.mpr
  apply eq_top_iff.mpr
  intro g _
  have mem : g ∈ (valueHom k).range := by
    by_contra hn
    apply notBoth k b (rrPos k hn)
    refine pos_of_ne_zero fun e => ht.2 ?_
    exact (trdeg_eq_zero_iff.mp e).isAlgebraic _
  obtain ⟨a,rfl⟩ := mem
  exact ⟨_,(congrFun (sidesTower i j k).1 a).symm⟩

private def Unram (i : IsValuedEmbedding A B (algebraMap K F)) : Prop :=
  ramificationIndex i = 1 ∧ DegreeEquality i ∧
  (letI := (residueMap i).toAlgebra
   Algebra.IsSeparable (Residue A) (Residue B))

include i j in
private lemma unramTower [FiniteDimensional K F] [FiniteDimensional F L]
    (hi : Unram i) (hj : Unram j) : Unram k := by
  obtain ⟨e,f,_⟩ := tower_degrees i j k inferInstance inferInstance
  obtain ⟨ei,di,si⟩ := hi
  obtain ⟨ej,dj,sj⟩ := hj
  refine ⟨by rw [e,ei,ej,mul_one],?_,?_⟩
  · unfold DegreeEquality at *
    rw [← Module.finrank_mul_finrank K F L,di,dj,e,f,ei,ej]
    simp
  · let := (residueMap i).toAlgebra
    let := (residueMap j).toAlgebra
    let := (residueMap k).toAlgebra
    have : IsScalarTower (Residue A) (Residue B) (Residue C) :=
      IsScalarTower.of_algebraMap_eq' (sidesTower i j k).2
    exact @Algebra.IsSeparable.trans (Residue A) (Residue B) _ _ _ (Residue C) _ _ _ _ si sj

include i k in
private lemma unramTop [FiniteDimensional K L] (h : Unram k) : Unram j := by
  have := FiniteDimensional.left K F L
  have := FiniteDimensional.right K F L
  obtain ⟨e,f,_⟩ := tower_degrees i j k inferInstance inferInstance
  obtain ⟨ek,dk,sk⟩ := h
  have ei : ramificationIndex i = 1 := Nat.eq_one_of_dvd_one ⟨_,ek.symm.trans e⟩
  have ej : ramificationIndex j = 1 := Nat.eq_one_of_dvd_one ⟨_,ek.symm.trans (e.trans (Nat.mul_comm _ _))⟩
  refine ⟨ej,?_,?_⟩
  · unfold DegreeEquality at *
    rw [ek,one_mul,f,← Module.finrank_mul_finrank K F L] at dk
    have le := (fundamental_inequality i inferInstance).2.2
    rw [ei,one_mul] at le
    apply le_antisymm _ (fundamental_inequality j inferInstance).2.2
    rw [ej,one_mul]
    apply Nat.le_of_mul_le_mul_left _ (Module.finrank_pos (R := K) (M := F))
    rw [dk]
    exact Nat.mul_le_mul_right _ le
  · let := (residueMap i).toAlgebra
    let := (residueMap j).toAlgebra
    let := (residueMap k).toAlgebra
    have : IsScalarTower (Residue A) (Residue B) (Residue C) :=
      IsScalarTower.of_algebraMap_eq' (sidesTower i j k).2
    exact ⟨fun x => IsSeparable.tower_top (Residue B) (@Algebra.IsSeparable.isSeparable (Residue A) (Residue C) _ _ _ sk x)⟩

omit [Algebra F L] in
private lemma sideSurj {f : F →+* L} (h : IsValuedEmbedding B C f)
    (s : Function.Surjective f) : Immediate h := by
  constructor
  · intro g
    obtain ⟨x,rfl⟩ := finiteValue_surjective C g
    obtain ⟨y,hy⟩ := s x
    let z := Units.mk0 y (show y ≠ 0 by intro e; exact x.ne_zero (hy.symm.trans (by simp [e])))
    exact ⟨_,(valueMap_finiteValue h z).trans (congrArg (finiteValue C) (Units.ext hy))⟩
  · intro r
    obtain ⟨x,rfl⟩ := residue_surj C r
    obtain ⟨y,rfl⟩ := s x
    exact ⟨_,residueMap_residue h y⟩

omit [Algebra F L] in
private lemma pullEmbedding {D : Type*} [Field D] {V : ValuationSubring D}
    {f : F →+* L} {g : D →+* L} (hf : IsValuedEmbedding B C f)
    (hg : IsValuedEmbedding V C g) (a : F →+* D) (e : ∀ x, g (a x) = f x) :
    IsValuedEmbedding B V a := by
  intro x y
  rw [hg,e,e]
  exact hf x y

private lemma unramSquare {M : Type v} [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] {Z : ValuationSubring M} [FiniteDimensional K F]
    [FiniteDimensional F L] (_j : IsValuedEmbedding B C (algebraMap F L))
    (g : IsValuedEmbedding A Z (algebraMap K M))
    (z : IsValuedEmbedding Z C (algebraMap M L)) (k : IsValuedEmbedding A C (algebraMap K L))
    (h : Unram k) : FiniteDimensional M L ∧ Unram z := by
  have := Module.Finite.trans (R := K) F L
  exact ⟨FiniteDimensional.right K M L,unramTop g z k h⟩

theorem residueCoordinate_tame : Laws.residueCoordinate_tame.{u,v} := by
  intro K _ F L _ _ _ _ _ _ A B C i j k p t ht fin tame
  obtain ⟨b,ht,H,hh,_,fh,d,ed,dd,sd,rd⟩ := ht
  have bc := baseChange i j k b
  let := (residueMap i).toAlgebra
  let := (residueMap j).toAlgebra
  let := (residueMap k).toAlgebra
  have : IsScalarTower (Residue A) (Residue B) (Residue C) :=
    IsScalarTower.of_algebraMap_eq' (sidesTower i j k).2
  let r := IsScalarTower.toAlgHom (Residue A) (Residue B) (Residue C)
  have re : residue C (algebraMap F L t) = r (residue B t) := (residueMap_residue j t).symm
  have rt : ResidueTranscendental k (algebraMap F L t) := by
    refine ⟨?_,?_⟩
    · rw [← (side_embeddings j).2.2.2.2.2.2.1,ht.1]
      exact congrArg WithTop.some (side_embeddings j).2.2.1
    · change Transcendental (Residue A) (residue C _)
      rw [re]
      exact fun e => ht.2 ((isAlgebraic_algHom_iff r r.injective).mp e)
  refine ⟨bc,rt,?_⟩
  let E := K⟮t⟯
  let D := K⟮algebraMap F L t⟯
  let f := IsScalarTower.toAlgHom K F L
  have eq : E.map f = D := by unfold E D; rw [adjoin_map,Set.image_singleton]; rfl
  have mem (x : E) : f x ∈ D := eq ▸ (show f x ∈ E.map f from ⟨x,x.property,rfl⟩)
  let a := (f.toRingHom.comp (algebraMap E F)).codRestrict D mem
  have sa : Function.Surjective a := by
    intro y
    obtain ⟨z,hz,he⟩ := show (y : L) ∈ E.map f from eq.symm ▸ y.property
    exact ⟨⟨z,hz⟩,Subtype.ext he⟩
  let U := B.comap (algebraMap E F)
  let W := C.comap (algebraMap D L)
  let V := B.comap (algebraMap H F)
  have ha : IsValuedEmbedding U W a :=
    pullEmbedding (embedding_comp (show IsValuedEmbedding U B (algebraMap E F) from
      extends_iff_comap.mpr rfl) j) (show IsValuedEmbedding W C (algebraMap D L) from
      extends_iff_comap.mpr rfl) a (fun _ => rfl)
  let m := (algebraMap F L).comp (algebraMap H F)
  let : Algebra H L := m.toAlgebra
  let : SMul H L := m.toAlgebra.toSMul
  have := IsScalarTower.of_algebraMap_eq (R := H) (S := F) (A := L) (fun _ => rfl)
  have hm : IsValuedEmbedding V C (algebraMap H L) := embedding_comp d j
  have hu := unramTower d j hm ⟨ed,dd,sd⟩ ⟨residueIndex i j k bc rt,tame.2.2,tame.2.1⟩
  let M : IntermediateField D L :=
    { m.fieldRange with
      algebraMap_mem' := by
        intro y
        obtain ⟨x,rfl⟩ := sa y
        exact ⟨algebraMap E H x,rfl⟩ }
  let Z := C.comap (algebraMap M L)
  have hz : IsValuedEmbedding Z C (algebraMap M L) := extends_iff_comap.mpr rfl
  let g := m.codRestrict M (fun x => ⟨x,rfl⟩)
  have sg : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := show (y : L) ∈ m.fieldRange from y.property
    exact ⟨x,Subtype.ext hx⟩
  have hg : IsValuedEmbedding V Z g := pullEmbedding hm hz g (fun _ => rfl)
  let : Algebra H M := g.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := H) (S := M) (A := L) (fun _ => rfl)
  obtain ⟨fm,eM,dM,sM⟩ := unramSquare j hg hz hm hu
  refine ⟨M,moveHenselization hh a g sa sg ha hg (fun _ => rfl),
    liftGenerator hz bc.2.2.2.1 eM dM sM,inferInstance,hz,eM,dM,sM,?_⟩
  change Set.range (residueMap hz) = (↑((Residue A)⟮residue C _⟯) : Set (Residue C))
  rw [re,← Set.image_singleton,← adjoin_map]
  change Set.range (residueMap hz) = (residueMap j) '' (↑((Residue A)⟮residue B t⟯) : Set (Residue B))
  rw [← rd,← Set.range_comp]
  have eqr : residueMap j ∘ residueMap d = residueMap hz ∘ residueMap hg := by
    exact funext fun x => DFunLike.congr_fun ((sidesTower d j hm).2.symm.trans (sidesTower hg hz hm).2) x
  rw [eqr,Set.range_comp,(sideSurj hg sg).2.range_eq,Set.image_univ]

/-- Multiplication by the index, followed by taking the exponent modulo the
index, embeds the quotient into Z/e. Counting gives a preimage of one. -/
private lemma divideGenerator {G : Type*} [AddCommGroup G] [HasUniqueDiv G]
    (D : AddSubgroup G) [D.FiniteIndex] (t : G) (tm : t ∈ D)
    (rep : ∀ x ∈ D, ∃ n : ℤ, ∃ y : G, D.index • y = x - n • t ∧ y ∈ D) :
    ∃ x, D.index • x = t := by
  classical
  let e := D.index
  have ep : e ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have : NeZero e := ⟨ep⟩
  let Q := G ⧸ D
  let : Fintype Q := Fintype.ofFinite _
  choose r hr using QuotientAddGroup.mk'_surjective D
  choose n y hy using fun q => rep _ (D.nsmul_index_mem (r q))
  let f : Q → ZMod e := fun q => n q
  have he (q : Q) : e • (r q - y q) = n q • t := by
    rw [smul_sub,(hy q).1,sub_sub_cancel]
  have inj : Function.Injective f := by
    intro a b hab
    obtain ⟨z,hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (n b) (n a) e).mp hab.symm
    have h : r a - y a - (r b - y b) = z • t := by
      rw [← nsmul_right_inj ep]
      rw [smul_sub,he,he,← sub_smul,hz,mul_smul,Nat.cast_smul_eq_nsmul]
    rw [← hr a,← hr b]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [show r a - r b = (r a - y a - (r b - y b)) + (y a - y b) by abel,h]
    exact D.add_mem (D.zsmul_mem tm _) (D.sub_mem (hy a).2 (hy b).2)
  have card : Fintype.card Q = Fintype.card (ZMod e) := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_zmod]
    exact D.index_eq_card.symm
  obtain ⟨q,hq⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩).2 1
  obtain ⟨z,hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (n q) e).mp
    (by rw [Int.cast_one]; exact hq.symm)
  refine ⟨r q - y q - z • t,?_⟩
  rw [smul_sub,he,← Nat.cast_smul_eq_nsmul ℤ e (z • t),← mul_smul,← hz,sub_smul,
    one_smul,sub_sub_cancel]

private lemma hensModel {E : Type v} [Field E] (U : ValuationSubring E) :
    ∃ (H : Type v) (_ : Field H) (_ : Algebra E H) (V : ValuationSubring H),
      IsHenselization.{v,v,v} U V ∧ ∃ a : IsValuedEmbedding U V (algebraMap E H), Immediate a := by
  obtain ⟨W,hw⟩ := exists_extension U (algebraMap E (AlgebraicClosure E))
  obtain ⟨H,hh,hi,_⟩ := henselization_exists.{v,v,v} hw
  exact ⟨H,inferInstance,inferInstance,_,hh.2,hi⟩

private lemma hensImmediate {E : Type v} [Field E] [Algebra E F] {U : ValuationSubring E}
    (h : IsHenselization.{v,v,v} U B) : Immediate h.2.1 := by
  obtain ⟨H,_,_,V,hv,a,im⟩ := hensModel U
  obtain ⟨g,⟨hg,eg⟩,_⟩ := hv.extend_unique h.2.2.1 h.2.1
  obtain ⟨f,⟨hf,ef⟩,_⟩ := h.extend_unique hv.2.2.1 a
  have id : g.comp f = RingHom.id F := by
    apply (h.extend_unique h.2.2.1 h.2.1).unique
    · exact ⟨embedding_comp hf hg,by rw [RingHom.comp_assoc,ef,eg]⟩
    · exact ⟨embedding_id B,rfl⟩
  have ig := sideSurj hg (fun x => ⟨f x,DFunLike.congr_fun id x⟩)
  have hi : Immediate (embedding_comp a hg) := by
    obtain ⟨e,d⟩ := side_comp a hg (embedding_comp a hg)
    unfold Immediate
    rw [e,d]
    exact ⟨ig.1.comp im.1,ig.2.comp im.2⟩
  have tr : ∀ (l : E →+* F) (hl : IsValuedEmbedding U B l),
      l = algebraMap E F → Immediate hl → Immediate h.2.1 := by
    rintro _ _ rfl h'
    exact h'
  exact tr _ _ eg hi

private lemma valueRep [IsAlgClosed K] {t : F} {ht : t ≠ 0}
    (tn : finiteValue B (Units.mk0 t ht) ∉ (valueHom i).range)
    (hh : IsHenselization.{v,v,v} (B.comap (algebraMap K⟮t⟯ F)) B)
    (g : Gamma B) :
    ∃ a : Gamma A, ∃ n : ℤ, g = valueHom i a + n • finiteValue B (Units.mk0 t ht) := by
  let x : Unit → Fˣ := fun _ => Units.mk0 t ht
  let y : Empty → F := Empty.elim
  let := (residueMap i).toAlgebra
  have ind : Gauss.Independent i x y := by
    exact ⟨linearIndependent_unique_iff.mpr (rationalize_ne i tn),
      algebraicIndependent_empty_type⟩
  have sides := (Gauss.sides i x y ind).1 g
  have range : Set.range (Gauss.family x y) = {t} := by
    ext z
    constructor
    · rintro ⟨(_|e),rfl⟩
      · rfl
      · exact e.elim
    · rintro rfl
      exact ⟨.inl (),rfl⟩
  have rx : Set.range (finiteValue B ∘ x) = {finiteValue B (Units.mk0 t ht)} := by
    change Set.range (fun _ : Unit => finiteValue B (Units.mk0 t ht)) = _
    exact Set.range_const
  rw [range,rx,← AddSubgroup.zmultiples_eq_closure] at sides
  obtain ⟨d,hd⟩ := (hensImmediate hh).1 g
  obtain ⟨z,rfl⟩ := finiteValue_surjective _ d
  obtain ⟨_,⟨a,rfl⟩,_,hz,e⟩ := AddSubgroup.mem_sup.mp (sides.mp
    ⟨_,(z.val).property,(valueMap_finiteValue hh.2.1 z).symm.trans hd⟩)
  obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  exact ⟨a,n,e.symm⟩

include i in
omit [Algebra K L] [IsScalarTower K F L] in
private lemma divideOld [IsAlgClosed K] [FiniteDimensional F L] {t : F} {ht : t ≠ 0}
    (tn : finiteValue B (Units.mk0 t ht) ∉ (valueHom i).range)
    (hh : IsHenselization.{v,v,v} (B.comap (algebraMap K⟮t⟯ F)) B) :
    ∃ g : Gamma C, ramificationIndex j • g = valueHom j (finiteValue B (Units.mk0 t ht)) := by
  have := (fundamental_inequality j inferInstance).1
  apply divideGenerator (valueHom j).range _ ⟨_,rfl⟩
  rintro _ ⟨b,rfl⟩
  obtain ⟨a,n,e⟩ := valueRep i tn hh b
  obtain ⟨d,hd⟩ := value_divisible A a (ramificationIndex j)
    (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
  refine ⟨n,_,?_,⟨valueHom i d,rfl⟩⟩
  rw [e, map_add,map_zsmul,add_sub_cancel_right,← hd,map_nsmul,map_nsmul]
  rfl

private lemma closedResidue {p : ℕ} (b : CoordinateBase i p) {t : F}
    (ht : ValueTranscendental i t) :
    Function.Surjective (residueMap i) := by
  have := b.2.2.1
  have := residue_isAlgClosed A
  let := (residueMap i).toAlgebra
  obtain ⟨ht,h⟩ := ht
  have tn := h 1 Nat.one_pos
  rw [one_smul] at tn
  have := trdeg_eq_zero_iff.mp (show Algebra.trdeg (Residue A) (Residue B) = 0 from
    le_antisymm (le_of_not_gt (notBoth i b (rrPos i tn))) zero_le)
  have bij : Function.Bijective (algebraMap (Residue A) (Residue B)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact bij.2

open Polynomial in
private lemma unitRoot [IsAlgClosed K] (sur : Function.Surjective (residueMap k)) (hc : Henselian C)
    (e : ℕ) (ep : 0 < e) (en : (e : Residue C) ≠ 0)
    (z : L) (hz : value C z = 0) : ∃ u : L, value C u = 0 ∧ u ^ e = z := by
  let w : C := ⟨z,(mem_iff_value_nonneg C z).mpr hz.ge⟩
  let r := IsLocalRing.residue C
  have := residue_isAlgClosed A
  obtain ⟨b,hb⟩ := sur (r w)
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq b ep
  let a := residueMap k d
  have ha : a ^ e = r w := by unfold a; rw [← map_pow,hd,hb]
  have an : a ≠ 0 := by
    intro h
    apply (residue_ne_zero_iff C z).mpr hz
    exact (residue_integral C w).trans (ha.symm.trans (by rw [h,zero_pow ep.ne']))
  let q : C[X] := X ^ e - Polynomial.C w
  have red : q.map r = X ^ e - Polynomial.C (r w) := by simp [q]
  obtain ⟨u,hu,he⟩ := hc q a (by rw [red]; simp [ha])
    (by rw [red]; simp [derivative_X_pow,en,an])
  refine ⟨u,(residue_ne_zero_iff C _).mp (by rw [residue_integral,hu];exact an),?_⟩
  have eq : u ^ e = w := by simpa [q,sub_eq_zero] using he
  exact (map_pow C.subtype u e).symm.trans (congrArg C.subtype eq)

include i j in
private lemma transUp {t : F} (ht : ValueTranscendental i t) :
    ValueTranscendental k (algebraMap F L t) := by
  obtain ⟨ht,h⟩ := ht
  refine ⟨(map_ne_zero_iff _ (algebraMap F L).injective).mpr ht,?_⟩
  intro n hn mem
  obtain ⟨a,ha⟩ := mem
  apply h n hn
  refine ⟨a,(side_embeddings j).1 ?_⟩
  change valueHom j (valueHom i a) = valueHom j _
  rw [map_nsmul, show valueHom j _ = _ from valueMap_finiteValue j (Units.mk0 t ht)]
  refine (congrFun (sidesTower i j k).1 a).symm.trans (ha.trans ?_)
  exact congrArg (fun z : Lˣ => n • finiteValue C z) (Units.ext rfl)

open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy

include i in
omit [Algebra K L] [IsScalarTower K F L] in
private lemma generates [IsAlgClosed K] [FiniteDimensional F L] {t : F} {ht : t ≠ 0}
    (tn : finiteValue B (Units.mk0 t ht) ∉ (valueHom i).range)
    (hh : IsHenselization.{v,v,v} (B.comap (algebraMap K⟮t⟯ F)) B)
    (deg : Module.finrank F L = ramificationIndex j)
    (x : Lˣ) (hx : ramificationIndex j • finiteValue C x =
      valueHom j (finiteValue B (Units.mk0 t ht))) :
    F⟮(x : L)⟯ = ⊤ := by
  let M := F⟮(x : L)⟯
  let Z := C.comap (algebraMap M L)
  have a := restrict_extension j M
  have d : IsValuedEmbedding Z C (algebraMap M L) := extends_iff_comap.mpr rfl
  have sub (b : Gamma B) : valueHom j b ∈ (valueHom d).range :=
    ⟨_,(congrFun (sidesTower a d j).1 b).symm⟩
  have xm : finiteValue C x ∈ (valueHom d).range := by
    let z : M := ⟨x,mem_adjoin_simple_self F _⟩
    have zn : z ≠ 0 := fun h => x.ne_zero (congrArg Subtype.val h)
    exact ⟨_,(valueMap_finiteValue d (Units.mk0 z zn)).trans (congrArg (finiteValue C) (Units.ext rfl))⟩
  have := (fundamental_inequality j inferInstance).1
  have ep : ramificationIndex j ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have ed : ramificationIndex d = 1 := by
    apply AddSubgroup.index_eq_one.mpr
    apply eq_top_iff.mpr
    intro g _
    obtain ⟨b,hb⟩ := (valueHom j).range.nsmul_index_mem g
    obtain ⟨c,n,rfl⟩ := valueRep i tn hh b
    obtain ⟨y,hy⟩ := value_divisible A c _ (Nat.pos_of_ne_zero ep)
    have eg : g = valueHom j (valueHom i y) + n • finiteValue C x := by
      rw [← nsmul_right_inj ep,nsmul_add,← map_nsmul,← map_nsmul,hy,
        smul_comm (ramificationIndex j) n,hx,← map_zsmul,← map_add]
      exact hb.symm
    rw [eg]
    exact AddSubgroup.add_mem _ (sub _) (AddSubgroup.zsmul_mem _ xm _)
  have ea := (tower_degrees a d j inferInstance inferInstance).1
  rw [ed,mul_one] at ea
  apply fullDegree
  apply le_antisymm (LinearMap.finrank_le_finrank_of_injective (f := M.val.toLinearMap) M.val.injective)
  rw [deg,ea]
  have le := (fundamental_inequality a inferInstance).2.2
  let := (residueMap a).toAlgebra
  have : FiniteDimensional (Residue B) (Residue Z) := (fundamental_inequality a inferInstance).2.1
  exact le_trans (Nat.le_mul_of_pos_right _ Module.finrank_pos) le

private lemma hensOfGenerator {t : F} {x : L}
    (hh : IsHenselization.{v,v,v} (B.comap (algebraMap K⟮t⟯ F)) B)
    (hc : Henselian C) (mem : algebraMap F L t ∈ K⟮x⟯)
    (gen : F⟮x⟯ = ⊤) (j : IsValuedEmbedding B C (algebraMap F L)) :
    IsHenselization.{v,v,v} (C.comap (algebraMap K⟮x⟯ L)) C := by
  let E := K⟮t⟯
  let D := K⟮x⟯
  let U := B.comap (algebraMap E F)
  let W := C.comap (algebraMap D L)
  have w : IsValuedEmbedding W C (algebraMap D L) := extends_iff_comap.mpr rfl
  obtain ⟨H,_,_,V,hv,_⟩ := hensModel W
  obtain ⟨g,⟨hg,eg⟩,_⟩ := hv.extend_unique hc w
  let f := IsScalarTower.toAlgHom K F L
  have le : E.map f ≤ D := by
    unfold E
    rw [adjoin_map,Set.image_singleton,adjoin_simple_le_iff]
    exact mem
  let a := (f.toRingHom.comp (algebraMap E F)).codRestrict D
    (fun z => le (show f z ∈ E.map f from ⟨z,z.property,rfl⟩))
  have u : IsValuedEmbedding U C ((algebraMap F L).comp (algebraMap E F)) :=
    embedding_comp hh.2.1 j
  have ha := pullEmbedding u w a (fun _ => rfl)
  obtain ⟨l,⟨hl,el⟩,_⟩ := hh.extend_unique hv.2.2.1 (embedding_comp ha hv.2.1)
  have eq : g.comp l = algebraMap F L := by
    apply (hh.extend_unique hc u).unique
    · refine ⟨embedding_comp hl hg,?_⟩
      rw [RingHom.comp_assoc,el,← RingHom.comp_assoc,eg]
      rfl
    · exact ⟨j,rfl⟩
  let M : IntermediateField F L :=
    { g.fieldRange with algebraMap_mem' := fun z => ⟨l z,DFunLike.congr_fun eq z⟩ }
  have top : ⊤ ≤ M := by
    rw [← gen,adjoin_simple_le_iff]
    let z : D := ⟨x,mem_adjoin_simple_self K x⟩
    exact ⟨algebraMap D H z,DFunLike.congr_fun eg z⟩
  have sg : Function.Surjective g := fun y => top (show y ∈ (⊤ : IntermediateField F L) from trivial)
  exact moveHenselization hv (RingHom.id D) g (fun z => ⟨z,rfl⟩) sg (embedding_id W) hg
    (fun z => DFunLike.congr_fun eg z)

theorem valueCoordinate_tame : Laws.valueCoordinate_tame.{u,v} := by
  intro K _ F L _ _ _ _ _ _ A B C i j k p t ht fin tame
  obtain ⟨b,vt,hh⟩ := ht
  have bc := baseChange i j k b
  have hc := bc.2.2.2.1
  have := b.2.2.1
  have := b.2.1
  have := bc.2.1
  have vt' := transUp i j k vt
  have sur := closedResidue k bc vt'
  let e := ramificationIndex j
  have := (fundamental_inequality j fin).1
  have ep : 0 < e := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have en : (e : Residue C) ≠ 0 := by
    have co := tame.1
    rw [ringExpChar,ringChar.eq (Residue B) p,max_eq_left b.1.one_lt.le] at co
    exact fun h => b.1.coprime_iff_not_dvd.mp co.symm ((CharP.cast_eq_zero_iff _ p _).mp h)
  have deg : Module.finrank F L = e := by
    have sj : Function.Surjective (residueMap j) := by
      intro y
      obtain ⟨a,rfl⟩ := sur y
      exact ⟨_,(DFunLike.congr_fun (sidesTower i j k).2 a).symm⟩
    let := (residueMap j).toAlgebra
    have f1 : residueDegree j = 1 :=
      Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr ⟨(residueMap j).injective,sj⟩
    exact tame.2.2.trans (by rw [f1,mul_one])
  obtain ⟨ht,nt⟩ := vt
  have tn := nt 1 Nat.one_pos
  rw [one_smul] at tn
  obtain ⟨g,hg⟩ := divideOld i j tn hh
  obtain ⟨z,rfl⟩ := finiteValue_surjective C g
  let T := Units.map (algebraMap F L).toMonoidHom (Units.mk0 t ht)
  have he : e • finiteValue C z = finiteValue C T :=
    hg.trans (valueMap_finiteValue j _)
  have hz : value C ((T : L) / (z : L) ^ e) = 0 := by
    change value C ((T : L) / ((z ^ e : Lˣ) : L)) = 0
    rw [value_div,value_unit,value_unit,finiteValue_pow,he,
      ← WithTop.LinearOrderedAddCommGroup.coe_sub,sub_self,WithTop.coe_zero]
  obtain ⟨u,hu,ue⟩ := unitRoot k sur hc e ep en _ hz
  have un : u ≠ 0 := by
    intro h
    rw [h,value_zero] at hu
    exact WithTop.top_ne_zero hu
  let x := Units.mk0 u un * z
  have xe : (x : L) ^ e = algebraMap F L t := by
    change (u * (z : L)) ^ e = (T : L)
    rw [mul_pow,ue,div_mul_cancel₀ _ (pow_ne_zero _ z.ne_zero)]
  have xv : finiteValue C x = finiteValue C z := by
    have uv : finiteValue C (Units.mk0 u un) = 0 := by
      apply WithTop.coe_injective
      rw [← value_unit,WithTop.coe_zero]
      exact hu
    unfold x; rw [finiteValue_mul,uv,zero_add]
  have gen := generates i j tn hh deg x (by rw [xv]; exact hg)
  have tr : ValueTranscendental k (x : L) := by
    obtain ⟨ht',nt'⟩ := vt'
    refine ⟨x.ne_zero,fun n hn mem => nt' n hn ?_⟩
    have eq : Units.mk0 (algebraMap F L t) ht' = x ^ e := Units.ext xe.symm
    rw [eq,finiteValue_pow,smul_comm]
    have ex : Units.mk0 (x : L) x.ne_zero = x := Units.ext rfl
    rw [ex] at mem
    exact AddSubgroup.nsmul_mem _ mem _
  have mem : algebraMap F L t ∈ K⟮(x : L)⟯ := by
    rw [← xe]
    exact pow_mem (mem_adjoin_simple_self K _) _
  exact ⟨x,⟨bc,tr,hensOfGenerator hh hc mem gen j⟩,1,by
    rw [Units.val_one,map_one,one_mul]; exact xe.symm⟩

end JointFoundations.FND03.Valued
