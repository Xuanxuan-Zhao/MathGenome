import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImmediateKummer
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.KummerPolynomial
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MovingCenter
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CyclicForms

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial IntermediateField RankOne Module
open private recover_root from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Taylor
open private transport_lt transport_eq immediate_criterion from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate
open private KP.immediateH from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.KummerPolynomial
universe u
namespace IK
variable {K F L : Type u} [Field K] [Field F] [Field L]
  [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
  {A : ValuationSubring K} {B : ValuationSubring F} {V : ValuationSubring L}

open private henselian_of_closed from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselData

/-- Embed an abstract henselization into L. Its image is Henselian, hence all of L
by minimality. Transport the universal property through the resulting equivalence. -/
theorem generated_of_minimal (hv : Henselian V) (z : L)
    (hm : ∀ N : IntermediateField K L, Henselian (V.comap (algebraMap N L)) →
      z ∈ N → ∀ y : L, y ∈ N) : GeneratedHensel V K z := by
  let E := K⟮z⟯
  let D := V.comap (algebraMap E L)
  have hd : IsValuedEmbedding D V (algebraMap E L) := extends_iff_comap.mpr rfl
  obtain ⟨C,hc⟩ := exists_extension D (algebraMap E (AlgebraicClosure E))
  obtain ⟨H,⟨_,hh⟩,_⟩ := henselization_exists.{u,u,u} hc
  obtain ⟨j,⟨hj,ej⟩,_⟩ := hh.extend_unique hv hd
  let f : H →ₐ[E] L := ⟨j, fun a => DFunLike.congr_fun ej a⟩
  let N := f.fieldRange.restrictScalars K
  have hn : Henselian (V.comap (algebraMap N L)) := by
    let e := f.equivFieldRange
    have he : IsValuedEmbedding (V.comap (algebraMap N L))
        (C.comap (algebraMap H (AlgebraicClosure E))) e.symm.toRingEquiv.toRingHom := by
      intro a b
      have ea : j (e.symm a) = (a : L) := congrArg Subtype.val (e.apply_symm_apply a)
      have eb : j (e.symm b) = (b : L) := congrArg Subtype.val (e.apply_symm_apply b)
      refine ((show IsValuedEmbedding (V.comap (algebraMap N L)) V (algebraMap N L) from
        extends_iff_comap.mpr rfl) a b).trans ?_
      change Divides V (a : L) (b : L) ↔ _
      rw [← ea, ← eb]
      exact (hj _ _).symm
    exact henselian_of_closed he hh.2.2.1 fun _ _ y _ => e.symm.surjective y
  have hz : z ∈ N := ⟨algebraMap E H ⟨z,mem_adjoin_simple_self K z⟩,
    f.commutes ⟨z,mem_adjoin_simple_self K z⟩⟩
  have surj : Function.Surjective f := hm N hn hz
  let e := AlgEquiv.ofBijective f ⟨f.injective,surj⟩
  refine ⟨?_,hd,hv,?_⟩
  · let := hh.1
    exact e.isAlgebraic
  intro T _ U hu i hi
  obtain ⟨g,⟨hg,eg⟩,ug⟩ := hh.extend_unique hu hi
  refine ⟨g.comp e.symm.toRingEquiv.toRingHom,⟨?_,?_⟩,?_⟩
  · apply embedding_comp _ hg
    intro a b
    exact (show Divides V a b ↔ Divides V (e (e.symm a)) (e (e.symm b)) by simp).trans
      (hj _ _).symm
  · ext a
    change g (e.symm (algebraMap E L a)) = _
    rw [e.symm.commutes]
    exact DFunLike.congr_fun eg a
  · rintro k ⟨hk,ek⟩
    have eq := ug (k.comp j) ⟨embedding_comp hj hk,by rw [RingHom.comp_assoc,ej,ek]⟩
    ext a
    change k a = g (e.symm a)
    rw [← eq]
    change k a = k (e (e.symm a))
    rw [e.apply_symm_apply]

private lemma affine (x : F) (c a : K) (ha : a ≠ 0) :
    K⟮(x - algebraMap K F c) / algebraMap K F a⟯ = K⟮x⟯ := by
  have hn := (map_ne_zero_iff (algebraMap K F) (algebraMap K F).injective).mpr ha
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (div_mem (sub_mem (mem_adjoin_simple_self K x)
      (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _))
  · apply adjoin_simple_le_iff.mpr
    let t := (x - algebraMap K F c) / algebraMap K F a
    have m := add_mem (mul_mem (mem_adjoin_simple_self K t)
      (K⟮t⟯.algebraMap_mem a)) (K⟮t⟯.algebraMap_mem c)
    have e : t * algebraMap K F a + algebraMap K F c = x := by
      unfold t
      rw [div_mul_cancel₀ _ hn,sub_add_cancel]
    rwa [e] at m

private lemma constant_of_alg [IsAlgClosed K] {x : F} (hx : IsAlgebraic K x) :
    ∃ a : K, algebraMap K F a = x := by
  have := isAlgebraic_adjoin_simple hx.isIntegral
  exact mem_bot.mp (adjoin_simple_eq_bot_iff.mp (eq_bot_of_isAlgClosed_of_isAlgebraic K⟮x⟯))

-- Both cases retain the rational subfield and give a simple leading exponent.
private lemma reduced [IsAlgClosed K] [CharZero K]
    (h : IsValuedEmbedding A B (algebraMap K F)) (hr : IsRankOne (Gamma A))
    {p : ℕ} (hp : p.Prime) [CharP (Residue A) p]
    {x : F} (hx : Transcendental K x) (hi : ImmediateIntermediate A B K⟮x⟯)
    (hh : GeneratedHensel B K x) {b : F} (hb : ∀ y : F, y^p ≠ b) :
    ∃ (t d : F) (g : K[X]) (i : ℕ), K⟮t⟯ = K⟮x⟯ ∧ value B t = 0 ∧
      d ≠ 0 ∧ b = d^p * (1 + aeval t g) ∧ 0 < i ∧ (i : Residue A) ≠ 0 ∧
      g.coeff i ≠ 0 ∧ ∀ j, 0 < j → j ≠ i → value A (g.coeff i) < value A (g.coeff j) := by
  have bn : b ≠ 0 := fun e => hb 0 ((zero_pow hp.ne_zero).trans e.symm)
  obtain ⟨c,a,g,d,ha,hd,hv,he,_,hg⟩ := kummerPolynomial h hr p hp x hx hi hh b bn hb
  let t := (x - algebraMap K F c) / algebraMap K F a
  have et : K⟮t⟯ = K⟮x⟯ := affine x c a ha
  rcases hg with ⟨hn,hl⟩ | high
  · refine ⟨t,d,g,1,et,hv,hd,he,by decide,by simp,hn,?_⟩
    intro j hj hne
    exact hl j (by omega)
  have ht : Transcendental K t := by
    intro ht
    obtain ⟨k,hk⟩ := constant_of_alg ht
    have em : K⟮x⟯ = ⊥ := et.symm.trans (adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr ⟨k,hk⟩))
    obtain ⟨r,rfl⟩ := mem_bot.mp (adjoin_simple_eq_bot_iff.mp em)
    exact hx (isAlgebraic_algebraMap r)
  have nt : ¬ ∃ y : F, y^p = 1 + aeval t g := by
    rintro ⟨y,hy⟩
    apply hb (d*y)
    rw [mul_pow,hy]
    exact he.symm
  let : CharZero F := charZero_of_injective_ringHom (algebraMap K F).injective
  let : CharP (Residue B) p := charP_of_injective_ringHom (residueMap h).injective p
  obtain ⟨c',a',ha',hv',g',_,⟨e,hen,ee⟩,i,ip,iu,hn,hl⟩ :=
    movingCenter h hh.2.2.1 p hp t ht (by rw [et]; exact hi) hv g high nt
  refine ⟨_,d*e,g',i,(affine t c' a' ha').trans et,hv',mul_ne_zero hd hen,?_,ip,
    mt (CharP.cast_eq_zero_iff _ p i).mp iu,hn,hl⟩
  change b = d^p * (1 + aeval t g) at he
  rw [he,ee,mul_pow,mul_assoc]

-- Uniqueness of the valued extension forces the map into N to be the given inclusion.
private lemma contains_base (k : IsValuedEmbedding B V (algebraMap F L))
    (hv : Henselian V) {x : F} (hh : GeneratedHensel B K x)
    (N : IntermediateField K L) (hn : Henselian (V.comap (algebraMap N L)))
    {t : F} (et : K⟮t⟯ = K⟮x⟯) (ht : algebraMap F L t ∈ N) :
    ∀ y : F, algebraMap F L y ∈ N := by
  let i := IsScalarTower.toAlgHom K F L
  have sub : K⟮x⟯ ≤ N.comap i := by
    rw [← et]
    exact adjoin_simple_le_iff.mpr ht
  let j := (algebraMap F L).comp (algebraMap K⟮x⟯ F)
  let f := j.codRestrict N (fun a => sub a.property)
  have hj := embedding_comp hh.2.1 k
  have inc : IsValuedEmbedding (V.comap (algebraMap N L)) V (algebraMap N L) :=
    extends_iff_comap.mpr rfl
  have hf : IsValuedEmbedding (B.comap (algebraMap K⟮x⟯ F)) (V.comap (algebraMap N L)) f :=
    fun a b => (hj a b).trans (inc (f a) (f b)).symm
  obtain ⟨g,⟨hg,eg⟩,_⟩ := IsHenselization.extend_unique hh hn hf
  have eq : (algebraMap N L).comp g = algebraMap F L := by
    apply (IsHenselization.extend_unique hh hv hj).unique
    · exact ⟨embedding_comp hg inc,by rw [RingHom.comp_assoc,eg]; rfl⟩
    · exact ⟨k,rfl⟩
  intro y
  rw [← eq]
  exact (g y).property

private lemma immediate_image (h : IsValuedEmbedding A B (algebraMap K F))
    (k : IsValuedEmbedding B V (algebraMap F L)) (hi : Immediate h) (t : F) :
    ImmediateIntermediate A V K⟮algebraMap F L t⟯ := by
  let i := IsScalarTower.toAlgHom K F L
  have hk : IsValuedEmbedding A V (algebraMap K L) := by
    rw [IsScalarTower.algebraMap_eq K F L]
    exact embedding_comp h k
  apply (immediate_criterion hk _).mpr
  have eq : K⟮algebraMap F L t⟯ = K⟮t⟯.map i := by
    rw [adjoin_map,Set.image_singleton]
    rfl
  rw [eq]
  intro y hy hn
  obtain ⟨w,_,rfl⟩ := (mem_map _).mp hy
  obtain ⟨a,ha⟩ := immediate_improve h hi w (fun e => hn (by rw [e,map_zero]))
  refine ⟨a,?_⟩
  change value V (algebraMap F L w) < value V (algebraMap F L w - algebraMap K L a)
  rw [IsScalarTower.algebraMap_apply K F L,← map_sub]
  exact (transport_lt k _ _).mpr ha

end IK
open IK

theorem immediateKummer : Laws.immediateKummer.{u} := by
  intro K F L _ _ _ _ _ _ _ _ _ A B V h k hr p hp _ x hx hi hh _ _ _ hd
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
  have roots : (primitiveRoots p F).Nonempty :=
    ⟨_,(mem_primitiveRoots hp.pos).mpr (hζ.map_of_injective (algebraMap K F).injective)⟩
  obtain ⟨w,b,ew,hw⟩ := CyclicForms.kummerGenerator F L p hd roots
  have hirr := irreducible_X_pow_sub_C_of_root_adjoin_eq_top (hd.symm ▸ ew :
    w ^ finrank F L = algebraMap F L b) hw
  rw [hd] at hirr
  have hb := pow_ne_of_irreducible_X_pow_sub_C hirr (dvd_refl p) hp.ne_one
  obtain ⟨t,d,g,i,et,vt,dn,eb,ip,iu,gn,gl⟩ := reduced h hr hp hx hi hh hb
  let z := w / algebraMap F L d
  have dn' := (map_ne_zero_iff (algebraMap F L) (algebraMap F L).injective).mpr dn
  have ez : z^p = algebraMap F L (1 + aeval t g) := by
    unfold z
    rw [div_pow,ew,eb,map_mul,map_pow,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ dn')]
  have wz : w = z * algebraMap F L d := (div_mul_cancel₀ _ dn').symm
  have hv := henselian_algebraic hh.2.2.1 k
  refine ⟨z,?_,generated_of_minimal hv z ?_⟩
  · intro hz
    obtain ⟨a,ea⟩ := constant_of_alg hz
    rw [IsScalarTower.algebraMap_apply K F L] at ea
    apply hb (algebraMap K F a * d)
    apply (algebraMap F L).injective
    rw [map_pow,map_mul,ea,← wz,ew]
  intro N hn hz y
  let j := IsScalarTower.toAlgHom K F L
  have hg : aeval (j t) g ∈ N := by
    rw [aeval_algHom_apply]
    rw [map_add,map_one] at ez
    change algebraMap F L (aeval t g) ∈ N
    rw [eq_sub_iff_add_eq'.mpr ez.symm]
    exact sub_mem (pow_mem hz _) (one_mem N)
  have vt' : value V (algebraMap F L t) = 0 := by
    simpa using (transport_eq k t 1).mpr (by simpa using vt)
  -- The reduced value lies in N since it is z^p - 1. Recover t, then F, then w.
  have ht := recover_root (immediate_image h k (KP.immediateH h hr hi hh) t) vt'
    g i ip iu gn gl N hn hg
  have base := contains_base k hv hh N hn et ht
  have wm : w ∈ N := wz.symm ▸ mul_mem hz (base d)
  exact IntermediateField.adjoin_induction F (s := {w}) (motive := fun a _ => a ∈ N)
    (fun a ha => (Set.mem_singleton_iff.mp ha).symm ▸ wm) base
    (fun _ _ _ _ => add_mem) (fun _ _ => inv_mem) (fun _ _ _ _ => mul_mem)
    (x := y) (by rw [hw]; exact mem_top)
end JointFoundations.FND03.Valued
