import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.TowerLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PrimeComplete
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Cobar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ModOperations
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Field.ZMod
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.AdamsCompletion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PrimeAdams
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ExactCouple

noncomputable section
open CategoryTheory MonoidalCategory CategoryTheory.Limits
universe u
namespace IndexGeometry.TOP05.PrimeAdams
open PrimeAdamsSpec
open TheoriesSpec AdamsSpec AdamsCompletionSpec TowerSpec TowerSpec.Multiplication
open TowerLimitSpec CobarSpec Couples PrimeCompleteSpec
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

lemma bidualAux (p : Nat.Primes) (V : Type u) [AddCommGroup V] [Finite V]
    [Fact p.val.Prime] [Module (ZMod p.val) V] : Function.Bijective (eval p V) := by
  let e := Module.evalEquiv (ZMod p.val) V
  constructor
  · intro x y eq
    apply e.injective
    ext f
    exact DFunLike.congr_fun eq f.toAddMonoidHom
  · intro f
    let g : Module.Dual (ZMod p.val) V →+ ZMod p.val :=
      { toFun := fun a => f a.toAddMonoidHom
        map_zero' := map_zero f
        map_add' := fun a b => map_add f a.toAddMonoidHom b.toAddMonoidHom }
    obtain ⟨x,hx⟩ := e.surjective (g.toZModLinearMap p.val)
    refine ⟨x,?_⟩
    ext a
    exact DFunLike.congr_fun hx (a.toZModLinearMap p.val)

lemma bidual (p : Nat.Primes) (V : Type u) [AddCommGroup V] [Finite V]
    (h : ∀ x : V, p.val • x = 0) : Function.Bijective (eval p V) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let : Module (ZMod p.val) V := AddCommGroup.zmodModule h
  exact bidualAux p V

variable {P : Presentation.{u}} {p : Nat.Primes} {E X : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {D : Resolution F X} {V : Data D}

def first (A : Couple.{u}) (s n : ℤ) := (j A (s+1) (n+1)).comp (k A s n)

lemma cycles (A : Couple.{u}) (S : Sequence A) (s n : ℤ) (x : A.E s n) :
    Z A 1 s n x ↔ first A s n x = 0 := by
  exact (nextZ (t := 0) (q := s+1) (by omega) (Down.refl _ (k A s n x))).symm.trans
    (S.initial _ _ _).2

lemma images (A : Couple.{u}) (s n : ℤ) (x : A.E (s+1) (n+1)) :
    B A 1 (s+1) (n+1) x ↔ x ∈ (first A s n).range := by
  rw [B_at (a := s) (by omega)]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,g,hz⟩ := hy.unstep (by omega)
    obtain rfl := g.diag
    obtain ⟨a,rfl⟩ := (ki (n := n) _).mp hz
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    refine ⟨k A s n a,?_,rfl⟩
    have h := (Down.refl (C := A) (n := n+1) (s+1) (k A s n a)).step (a := s)
    rwa [(ki _).mpr ⟨a,rfl⟩] at h

variable (I : Identification V)
def coord (I : Identification V) (s : ℕ) (n t : ℤ) (h : t = s-n) : V.cpl.E s n ≃+ C R X s t := by
  subst t
  exact I.iso s n

lemma castCoord (s : ℕ) (n t : ℤ) (h : t = s-n) (x : V.cpl.E s n) :
    (coord I s n t h x).val = (by rw [h]; exact (I.iso s n x).val) := by
  subst t; rfl

lemma transport (s : ℕ) (n t : ℤ) (h : t = s-n) (x : V.cpl.E s n) :
    (coord I (s+1) (n+1) t (by omega) (first V.cpl s n x)).val =
      differential P E R X s t (coord I s n t h x).val := by
  subst t
  have e := I.chain s n x
  rw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at e
  refine Eq.trans ?_ e
  exact castCoord I (s+1) (n+1) (s-n) (by omega) _

def diff (I : Identification V) (s : ℕ) (t : ℤ) : C R X s t →+ C R X (s+1) t :=
  (coord I (s+1) (s-t+1) t (by omega)).toAddMonoidHom.comp
    ((first V.cpl s (s-t)).comp (coord I s (s-t) t (by omega)).symm.toAddMonoidHom)

lemma diff_coord (s : ℕ) (n t : ℤ) (h : t = s-n) (x : V.cpl.E s n) :
    diff I s t (coord I s n t h x) =
      coord I (s+1) (n+1) t (by omega) (first V.cpl s n x) := by
  have hn : n = (s:ℤ)-t := by omega
  subst n
  simp [diff]

lemma zero_diff (s : ℕ) (n t : ℤ) (h : t = s-n) (x : V.cpl.E s n) :
    diff I s t (coord I s n t h x) = 0 ↔ Z V.cpl 1 s n x := by
  rw [diff_coord, map_eq_zero_iff _ (coord I _ _ _ _).injective, cycles V.cpl V.pages]

def projection (I : Identification V) (s : ℕ) (n t : ℤ) (h : t = s-n) :
    (diff I s t).ker →+ (V.pages.page 1 s n).G := by
  let e := coord I s n t h
  have hz (x : (diff I s t).ker) : Z V.cpl 1 s n (e.symm x.val) :=
    (zero_diff I s n t h _).mp (by
      rw [show coord I s n t h = e from rfl, e.apply_symm_apply]
      exact x.property)
  let Q := V.pages.page 1 s n
  refine { toFun := fun x => Q.cls _ (hz x)
           map_zero' := (Q.zero _ _).mpr ?_
           map_add' := ?_ }
  · change B _ _ _ _ (e.symm 0)
    rw [map_zero]
    exact Bzero
  · intro x y
    obtain ⟨_,a⟩ := Q.plus _ _ (hz x) (hz y)
    exact ((Q.eq _ _ (hz (x+y)) _).mpr (by
      rw [AddSubgroup.coe_add,map_add,sub_self]; exact Bzero)).trans a

lemma projected (s : ℕ) (n t : ℤ) (h : t = s-n) (x : (diff I s t).ker) :
    projection I s n t h x = 0 ↔ B V.cpl 1 s n ((coord I s n t h).symm x.val) := by
  unfold projection
  exact (V.pages.page 1 s n).zero _ _

lemma projExact (s : ℕ) (n t : ℤ) (h : t = s-n) (x : (diff I (s+1) t).ker) :
    projection I (s+1) (n+1) t (by omega) x = 0 ↔ x.val ∈ (diff I s t).range := by
  rw [projected]
  let e := coord I (s+1) (n+1) t (by omega)
  change B V.cpl 1 (↑s+1) (n+1) (e.symm x.val) ↔ _
  rw [images]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨coord I s n t h a,?_⟩
    rw [diff_coord,ha]
    exact e.apply_symm_apply _
  · rintro ⟨a,ha⟩
    obtain ⟨b,rfl⟩ := (coord I s n t h).surjective a
    rw [diff_coord] at ha
    exact ⟨b,e.eq_symm_apply.mpr ha⟩

lemma page (I : Identification V) (he : ModPrime p E) (hf : FiniteLayers F X) :
    Nonempty (ExtPage p V) := by
  have fin (s : ℕ) (t : ℤ) : Finite (C R X s t) := by
    have : Finite (V.cpl.E s (s-t)) := hf s _
    exact Finite.of_surjective _ (coord I s (s-t) t (by omega)).surjective
  refine ⟨⟨diff I,?_,?_,fin,?_,fun s t =>
    { toFun := fun f => f.comp (diff I s t)
      map_zero' := rfl
      map_add' := fun _ _ => rfl },fun _ _ _ _ => rfl,
    fun s t => projection I s (s-t) t (by omega),I,?_,?_,?_,?_⟩⟩
  · intro s t x
    obtain ⟨y,rfl⟩ := (coord I s (s-t) t (by omega)).surjective x
    rw [diff_coord,transport]
  · intro s t x
    obtain ⟨y,rfl⟩ := (coord I s (s-t) t (by omega)).surjective x
    rw [diff_coord,zero_diff]
    exact Bj _
  · intro s t
    have := fin s t
    apply bidual
    intro x
    obtain ⟨y,rfl⟩ := (coord I s (s-t) t (by omega)).surjective x
    rw [← map_nsmul, show p.val • y = 0 from AdamsCompletion.layerTorsion R he _ _ y,map_zero]
  · intro s t x
    let e := coord I s (s-t) t (by omega)
    have hz := (zero_diff I s (s-t) t (by omega) (e.symm x.val)).mp (by
      rw [show coord I s (s-t) t _ = e from rfl,e.apply_symm_apply]
      exact x.property)
    exact ⟨_,hz,e.apply_symm_apply _,rfl⟩
  · intro s t x
    obtain ⟨y,hy,rfl⟩ := (V.pages.page 1 s (s-t)).onto x
    let e := coord I s (s-t) t (by omega)
    let v : (diff I s t).ker := ⟨e y,(zero_diff I _ _ _ _ _).mpr hy⟩
    refine ⟨v,((V.pages.page 1 s (s-t)).eq _ _ _ _).mpr ?_⟩
    change B _ _ _ _ (e.symm (e y) - y)
    rw [e.symm_apply_apply,sub_self]
    exact Bzero
  · intro t
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    rw [projected] at hx
    have hz (n : ℤ) (y : V.cpl.E 0 n) (hy : B V.cpl 1 0 n y) : y = 0 := by
      obtain ⟨l,rfl⟩ : ∃ l : ℤ, n = l+1 := ⟨n-1,by omega⟩
      have hs : Subsingleton (V.cpl.E (-1) l) := inferInstanceAs (Subsingleton (ULift.{u} (Fin 1)))
      have a := images V.cpl (-1) l
      have b : ∀ z : V.cpl.E (-1+1) (l+1), B V.cpl 1 (-1+1) (l+1) z → z = 0 := by
        intro z h
        obtain ⟨w,rfl⟩ := (a z).mp h
        rw [Subsingleton.elim w 0,map_zero]
      rw [show (-1:ℤ)+1 = 0 by omega] at b
      exact b y hy
    apply Subtype.ext
    apply (coord I 0 (0-t) t (by omega)).symm.injective
    rw [AddSubgroup.coe_zero,map_zero]
    exact hz _ _ hx
  · intro s t
    have aux (l : ℤ) (h : t = ((s+1:ℕ):ℤ)-l) (x : (diff I (s+1) t).ker) :
        projection I (s+1) l t h x = 0 ↔ x.val ∈ (diff I s t).range := by
      have hl : l = (s:ℤ)-t+1 := by omega
      subst l
      exact projExact I s _ _ (by omega) x
    exact aux _ _

open scoped Classical DirectSum
open RightBasisSpec
section
variable (p : Nat.Primes) [Fact p.val.Prime]
  {Y : Type u} [AddCommGroup Y] [Module (ZMod p.val) Y]
  {J : Type u} (b : Module.Basis J (ZMod p.val) Y)
  {W : Type (u+1)} [AddCommGroup W]

lemma cover (f : W →+ Y) (g : J → W) (fg : ∀ i, f (g i) = b i)
    (gen : ∀ (a : W →+ W), (∀ i, a (g i) = g i) → a = AddMonoidHom.id W)
    (kill : ∀ w : W, p.val • w = 0) : Function.Bijective f := by
  let : Module (ZMod p.val) W := AddCommGroup.zmodModule kill
  let l := (b.constr (ZMod p.val) g).toAddMonoidHom
  have hl (i : J) : l (b i) = g i := b.constr_basis (ZMod p.val) g i
  have left := gen (l.comp f) (by intro i; rw [AddMonoidHom.comp_apply,fg,hl])
  have right : (f.comp l).toZModLinearMap p.val = LinearMap.id := by
    apply b.ext
    intro i
    change f (l (b i)) = b i
    rw [hl,fg]
  exact ⟨Function.LeftInverse.injective (g := l) (fun x => DFunLike.congr_fun left x),
    fun y => ⟨l y,DFunLike.congr_fun right y⟩⟩
end

open AdamsCompletion
lemma coeff [Preadditive Ho.{u}] (S : SphereSystem P)
    (e : ∀ j X, (S.S j ⟶ X) ≃+ group X j)
    (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
    (R : StableRing P E) (h : ModPrime p E) (n d : ℤ) :
    letI := P.derived
    letI : MonObj E := R
    (∀ a : S.S n ⟶ S.S d ⊗ E, p.val • a = 0) ∧
    (n ≠ d → Subsingleton (S.S n ⟶ S.S d ⊗ E)) ∧
    (n = d → Nonempty ((S.S n ⟶ S.S n ⊗ E) ≃+ ZMod p.val)) ∧
    (n = d → ∀ a : S.S n ⟶ S.S n ⊗ E, ∃ z : ℤ,
      a = z • ((ρ_ (S.S n)).inv ≫ S.S n ◁ MonObj.one)) := by
  let := P.derived
  let : MonObj E := R
  let pair (k l : ℤ) (h : 0 = l+k) : tensorLeft (S.S k) ⋙ tensorLeft (S.S l) ≅ 𝟭 Ho.{u} :=
    (tensorLeftTensor _ _).symm ≪≫ (curriedTensor Ho.{u}).mapIso
      ((S.split l k 0 h).symm ≪≫ S.zero) ≪≫ leftUnitorNatIso Ho.{u}
  let L := tensorLeft (S.S d)
  let eqv := CategoryTheory.Equivalence.mk L (tensorLeft (S.S (-d)))
      (pair _ _ (by omega)).symm (pair _ _ (by omega))
  let : L.IsEquivalence := eqv.isEquivalence_functor
  let : L.Additive := al _
  have bij (j : ℤ) (i : S.S n ≅ L.obj (S.S j)) :
      Function.Bijective (fun a : S.S j ⟶ E => i.hom ≫ L.map a) :=
    by
      constructor
      · intro a b hab
        exact L.map_injective ((cancel_epi i.hom).mp hab)
      · intro f
        obtain ⟨g,hg⟩ := L.map_surjective (i.inv ≫ f)
        exact ⟨g,by simp [hg]⟩
  by_cases hn : n = d
  · subst d
    let z := (e 0 E).trans h.1.some
    let i : S.S n ≅ L.obj (S.S 0) := S.split n 0 n (by omega)
    let a₀ : (S.S 0 ⟶ E) →+ (S.S n ⟶ S.S n ⊗ E) :=
      { toFun := fun a => i.hom ≫ L.map a
        map_zero' := by rw [L.map_zero,comp_zero]
        map_add' := fun _ _ => by rw [L.map_add,Preadditive.comp_add] }
    have sur := (bij 0 i).2
    let a : S.S 0 ⟶ E := S.zero.hom ≫ AdamsSpec.unit P R
    have ne : z a ≠ 0 := by
      intro ha
      have ha' := z.injective (ha.trans (map_zero z).symm)
      apply unitNonzero R h
      have u : AdamsSpec.unit P R = 0 := (cancel_epi S.zero.hom).mp (by rw [comp_zero]; exact ha')
      have := piAdditive P 0
      rw [u,(homotopy 0).map_zero]
    let : Fact p.val.Prime := ⟨p.property⟩
    refine ⟨?_,fun l => (l rfl).elim,fun _ => ⟨(AddEquiv.ofBijective a₀ (bij 0 i)).symm.trans z⟩,fun _ x => ?_⟩
    · intro x
      obtain ⟨v,rfl⟩ := sur x
      have hv : p.val • v = 0 := z.injective (by rw [map_nsmul,map_zero,nsmul_eq_mul,
        ZMod.natCast_self,zero_mul])
      rw [← Preadditive.comp_nsmul,← L.map_nsmul,hv,L.map_zero,comp_zero]
    · obtain ⟨v,rfl⟩ := sur x
      let k : ℤ := (z v / z a).val
      have hv : v = k • a := by
        apply z.injective
        rw [map_zsmul,zsmul_eq_mul]
        simp only [k,Int.cast_natCast,ZMod.natCast_zmod_val,div_mul_cancel₀ _ ne]
      refine ⟨k,?_⟩
      change i.hom ≫ L.map v = _
      rw [hv,L.map_zsmul,Preadditive.comp_zsmul]
      congr 1
      unfold a
      rw [L.map_comp,← Category.assoc]
      exact congrArg (· ≫ S.S n ◁ (AdamsSpec.unit P R)) (S.rightUnit n)
  · have := h.2 (n-d) (by omega)
    have : Subsingleton (S.S (n-d) ⟶ E) := (e _ _).injective.subsingleton
    have hs := (bij (n-d) (S.split d (n-d) n (by omega))).2.subsingleton
    exact ⟨fun _ => @Subsingleton.elim _ hs _ _,fun _ => hs,fun l => (hn l).elim,fun e => (hn e).elim⟩

def basisVal {J Y : Type u} {p : ℕ} [Fact p.Prime] [AddCommGroup Y] [Module (ZMod p) Y]
    (b : Module.Basis J (ZMod p) Y) (j : J) : Y := b j

lemma basis [Preadditive Ho.{u}] (S : SphereSystem P)
    (e : ∀ j X, (S.S j ⟶ X) ≃+ group X j)
    (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
    (R : StableRing P E) (h : ModPrime p E) (Y : Ho.{u}) :
    letI := P.derived
    letI : MonObj E := R
    ∃ (I : Type u) (d : I → ℤ) (b : ∀ i, S.S (d i) ⟶ Y ⊗ E),
       Basis E S.S d b := by
  let := P.derived
  let : MonObj E := R
  let : Fact p.val.Prime := ⟨p.property⟩
  let := P.braiding
  let modp (n : ℤ) : Module (ZMod p.val) (AdamsSpec.M P Y E n) :=
    AddCommGroup.zmodModule (fun x => by
      let a := ((homotopy n).mapIso (β_ Y E)).addCommGroupIsoToAddEquiv
      apply a.injective
      rw [map_nsmul,map_zero]
      exact layerTorsion R h Y n _)
  let J (n : ℤ) := Module.Basis.ofVectorSpaceIndex (ZMod p.val) (AdamsSpec.M P Y E n)
  let b (n : ℤ) : Module.Basis (J n) (ZMod p.val) (AdamsSpec.M P Y E n) :=
    Module.Basis.ofVectorSpace _ _
  let vec (n : ℤ) : J n → AdamsSpec.M P Y E n := fun j => basisVal (b n) j
  let v (i : Σ n, J n) : S.S i.1 ⟶ Y ⊗ E := (e i.1 _).symm (vec i.1 i.2)
  refine ⟨Σ n, J n,Sigma.fst,v,?_⟩
  intro n
  let : DecidableEq (Σ n, J n) := Classical.typeDecidableEq _
  let W (i : Σ n, J n) := S.S n ⟶ S.S i.1 ⊗ E
  let f := DirectSum.toAddMonoid fun i => post (S.S n) (extend E (v i))
  let g (j : J n) := DirectSum.of W ⟨n,j⟩ ((ρ_ (S.S n)).inv ≫ S.S n ◁ MonObj.one)
  suffices hh : Function.Bijective ((e n (Y ⊗ E)).toAddMonoidHom.comp f) from
    ⟨fun _ _ eq => hh.1 (congrArg (e n _) eq),fun y => by
      obtain ⟨x,hx⟩ := hh.2 (e n _ y)
      exact ⟨x,(e n _).injective hx⟩⟩
  apply cover p (b n) _ g
  · intro j
    unfold g f
    erw [AddMonoidHom.comp_apply,DirectSum.toAddMonoid_of]
    change e n _ (((ρ_ (S.S n)).inv ≫ S.S n ◁ MonObj.one) ≫ extend E (v ⟨n,j⟩)) = _
    rw [Category.assoc,RightBasis.onGenerator]
    exact (e n _).apply_symm_apply _
  · intro a ha
    apply DirectSum.addHom_ext
    rintro ⟨d,j⟩ x
    by_cases hd : n = d
    · subst d
      obtain ⟨z,rfl⟩ := (coeff S e al R h n n).2.2.2 rfl x
      rw [map_zsmul,map_zsmul,ha j]
      rfl
    · have : Subsingleton (W ⟨d,j⟩) := (coeff S e al R h n d).2.1 hd
      rw [Subsingleton.elim x 0,map_zero,map_zero,map_zero]
  · intro w
    induction w using DirectSum.induction_on with
    | zero => exact smul_zero _
    | of i x => rw [← map_nsmul,(coeff S e al R h n i.1).1 x,map_zero]
    | add a b ha hb => rw [smul_add,ha,hb,add_zero]

section
variable {C₀ : Type (u+1)} [Category.{u+1} C₀] [MonoidalCategory C₀]
  {H Y T : C₀} [MonObj H] [(tensorRight H).IsLeftAdjoint]
  {J : Type u} {B : J → C₀} (v : ∀ i, B i ⟶ Y ⊗ H)
  (hw : IsColimit (Cofan.mk (Y ⊗ H) fun i => extend H (v i)))

omit [(tensorRight H).IsLeftAdjoint] in
lemma push {U : C₀} (a : U ⟶ Y) (f : Y ⟶ T ⊗ H) :
    a ▷ H ≫ extend H f = extend H (a ≫ f) := by
  rw [extend,extend,comp_whiskerRight,Category.assoc]

include hw in
lemma realize (g : ∀ i, B i ⟶ T ⊗ H) :
    ∃ f : Y ⟶ T ⊗ H, ∀ i, v i ≫ extend H f = g i := by
  let q := Cofan.IsColimit.desc hw fun i => extend H (g i)
  have hq (i) : extend H (v i) ≫ q = extend H (g i) :=
    Cofan.IsColimit.fac hw _ i
  have law : extend H (𝟙 (Y ⊗ H)) ≫ q = extend H q := by
    have hc := isColimitCofanMkObjOfIsColimit (tensorRight H) (fun i => B i ⊗ H)
      (fun i => extend H (v i)) hw
    apply Cofan.IsColimit.hom_ext hc
    intro i
    change extend H (v i) ▷ H ≫ _ = extend H (v i) ▷ H ≫ _
    rw [← Category.assoc,push,Category.comp_id,push,hq,
      ← Category.id_comp (extend H (v i)),RightBasis.assoc,Category.assoc,hq,
      ← RightBasis.assoc,Category.id_comp]
  let a := (ρ_ Y).inv ≫ Y ◁ (MonObj.one (X := H))
  have hf : extend H (a ≫ q) = q := by
    rw [← push,← law,← Category.assoc,push,Category.comp_id]
    unfold a
    rw [RightBasis.extendGenerator,Category.id_comp]
  refine ⟨a ≫ q,fun i => ?_⟩
  rw [hf,← RightBasis.onGenerator (v i),Category.assoc,Category.assoc,hq,RightBasis.onGenerator]

include hw in
omit [(tensorRight H).IsLeftAdjoint] in
lemma unique (f g : Y ⟶ T ⊗ H)
    (h : ∀ i, v i ≫ extend H f = v i ≫ extend H g) : f = g := by
  have e : extend H f = extend H g := by
    apply Cofan.IsColimit.hom_ext hw
    intro i
    exact (RightBasis.assoc _ _).symm.trans
      ((congrArg (extend H) (h i)).trans (RightBasis.assoc _ _))
  rw [← RightBasis.onGenerator f,e,RightBasis.onGenerator]
end

lemma rightDual [Preadditive Ho.{u}] (S : SphereSystem P)
    (e : ∀ j X, (S.S j ⟶ X) ≃+ group X j)
    (he : ∀ j X f, e j X f = (homotopy j).map f (S.a j))
    (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)
    (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
    (R : StableRing P E) (h : ModPrime p E) (n : ℤ) :
    letI := P.derived
    letI : MonObj E := R
    ∃ z : (S.S n ⟶ S.S n ⊗ E) ≃+ ZMod p.val,
    ∀ Y : Ho.{u}, ∃ dual : (Y ⟶ S.S n ⊗ E) ≃+ ((S.S n ⟶ Y ⊗ E) →+ ZMod p.val),
      ∀ f x, dual f x = z (x ≫ extend E f) := by
  let := P.derived
  let : MonObj E := R
  obtain ⟨z⟩ := (coeff S e al R h n n).2.2.1 rfl
  refine ⟨z,?_⟩
  intro Y
  obtain ⟨K,d',w,hw⟩ := basis S e al R h Y
  let G := P.comparison.inverse
  let iso j := RightBasis.piIso P j (Triangles.P j) (Triangles.πfac j)
  let u j X := (e j X).trans ((iso j).symm.app X).addCommGroupIsoToAddEquiv
  have nat j X Y (f : X ⟶ Y) b :
      u j Y (b ≫ f) = (Triangles.P j).map (G.map f) (u j X b) := by
    unfold u
    simp only [AddEquiv.trans_apply,he]
    change (iso j).inv.app Y ((homotopy j).map (b ≫ f) (S.a j)) =
      (Triangles.P j).map (G.map f) ((iso j).inv.app X ((homotopy j).map b (S.a j)))
    rw [CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply]
    exact ConcreteCategory.congr_hom ((iso j).inv.naturality f) _
  have hd : RightBasis.Detects S.S := RightBasis.detectTransfer G Triangles.P S.S u nat RightBasis.whitehead
  have hc : RightBasis.CompactFamily S.S := RightBasis.compactTransfer G Triangles.P S.S u nat Compactness.piCoproduct
  let := RightBasis.coproducts.{u}
  let : HasCoproducts.{u} Ho.{u} := fun _ => Adjunction.hasColimitsOfShape_of_equivalence G
  let adj := RightBasis.leftAdjoints P
  obtain ⟨col⟩ := RightBasis.wedge hc hd hw
  let t : (Y ⟶ S.S n ⊗ E) →+ ((S.S n ⟶ Y ⊗ E) →+ ZMod p.val) :=
    { toFun := fun f => z.toAddMonoidHom.comp (post _ (extend E f))
      map_zero' := by
        ext x
        change z (x ≫ extend E 0) = 0
        have hz : (0 : Y ⟶ S.S n ⊗ E) ▷ E = 0 := (tensorRight E).map_zero _ _
        rw [extend,hz,zero_comp,comp_zero,map_zero]
      map_add' := by
        intro f g
        ext x
        change z (x ≫ extend E (f+g)) = z (x ≫ extend E f) + z (x ≫ extend E g)
        have ha : (f+g) ▷ E = f ▷ E + g ▷ E := (tensorRight E).map_add
        simp only [extend,ha,Preadditive.add_comp,Preadditive.comp_add,map_add] }
  suffices ht : Function.Bijective t from ⟨AddEquiv.ofBijective t ht,fun _ _ => rfl⟩
  constructor
  · intro f g eq
    apply unique w col
    intro i
    by_cases l : d' i = n
    · subst n
      exact z.injective (DFunLike.congr_fun eq (w i))
    · exact @Subsingleton.elim _ ((coeff S e al R h (d' i) n).2.1 l) _ _
  · intro l
    let vals (m : ℤ) (x : S.S m ⟶ Y ⊗ E) : S.S m ⟶ S.S n ⊗ E :=
      if hm : m = n then by subst m; exact z.symm (l x) else 0
    obtain ⟨f,hf⟩ := realize w col fun i => vals _ (w i)
    refine ⟨f,?_⟩
    ext x
    obtain ⟨a,rfl⟩ := (hw n).2 x
    induction a using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
    | of i a =>
      rw [DirectSum.toAddMonoid_of]
      by_cases hn : n = d' i
      · subst n
        obtain ⟨k,rfl⟩ := (coeff S e al R h _ _).2.2.2 rfl a
        rw [map_zsmul,map_zsmul,map_zsmul]
        congr 1
        change t f (((ρ_ _).inv ≫ _ ◁ MonObj.one) ≫ extend E (w i)) = l (((ρ_ _).inv ≫ _ ◁ MonObj.one) ≫ extend E (w i))
        rw [Category.assoc,RightBasis.onGenerator]
        change z (w i ≫ extend E f) = l (w i)
        rw [hf]
        simp [vals]
      · have hs := (coeff S e al R h n (d' i)).2.1 hn
        rw [Subsingleton.elim a 0,map_zero,map_zero,map_zero]


lemma coop (R : StableRing P E) (h : ModPrime p E) (c : StableComm P E R) :
    Cooperations P p E R := by
  let := P.derived
  let := P.braiding
  let : MonObj E := R
  let : IsCommMonObj E := c
  obtain ⟨pr,S,e,he,ar,al,_,co⟩ := Cobar.algebraCore.{u} P
  let := pr
  obtain ⟨gp,cmp⟩ := co E
  obtain ⟨J,d,v,hv⟩ := basis S e al R h E
  refine ⟨?_,pr,S,fun j Y => ⟨e j Y,he j Y⟩,?_,gp,(cmp d v hv).2,J,d,v,hv⟩
  have hb : AdamsCompletion.Bounded E 0 := by
    refine ⟨?_,fun j hj => h.2 j (by omega)⟩
    intro j
    have : Finite (group E j) := by
      by_cases hj : j = 0
      · subst j
        have : NeZero p.val := ⟨p.property.ne_zero⟩
        exact Finite.of_injective _ h.1.some.injective
      · have := h.2 j hj
        infer_instance
    exact Module.Finite.of_finite
  let a := (spherePi P 0).some.addCommGroupIsoToAddEquiv.trans sphereDegree.{u}.2.choose
  have sur := (cyclicMap a h.1.some _ (unitNonzero R h)).1
  obtain ⟨bd,onto⟩ := smashArrow P hb hb sur
  intro j
  refine ⟨?_,layerTorsion R h E j,?_⟩
  · have : Module.Finite ℤ (Gamma P E j) := bd.1 j
    apply Module.finite_of_fg_torsion
    intro x
    refine ⟨⟨(p.val : ℤ),mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast p.property.ne_zero)⟩,?_⟩
    change (p.val : ℤ) • x = 0
    rw [natCast_zsmul]
    exact layerTorsion R h _ _ _
  · intro hj
    rcases hj.eq_or_lt with rfl|lt
    · have inj : Function.Injective ((homotopy 0).map (MonObj.mul (X := E))) := by
        intro x y eq
        obtain ⟨a,rfl⟩ := onto x
        obtain ⟨b,rfl⟩ := onto y
        have law : right P (AdamsSpec.unit P R) E ≫ MonObj.mul = (λ_ E).hom := MonObj.one_mul E
        erw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
          ← CategoryTheory.Functor.map_comp,law] at eq
        exact congrArg _ (((homotopy 0).mapIso (λ_ E)).addCommGroupIsoToAddEquiv.injective eq)
      exact ⟨fun x y => Subtype.ext (inj (x.property.trans y.property.symm))⟩
    · have : Subsingleton (Gamma P E j) := bd.2 j lt
      infer_instance

  intro n
  obtain ⟨z,duals⟩ := rightDual S e he ar al R h n
  refine ⟨z,?_⟩
  choose dual hd using duals
  refine ⟨dual,hd,?_⟩
  intro Y i f g x
  have eta : ((ρ_ Y).inv ≫ Y ◁ MonObj.one) ≫ extend E f = f := by
    rw [Category.assoc,RightBasis.onGenerator]
  rw [hd,hd,← comp_whiskerRight,eta,Category.assoc,push]


lemma barPage (A : ExtPage p V) : BarPage A := by
  let e (s : ℕ) (t : ℤ) := AddEquiv.ofBijective _ (A.dual s t)
  have law (s : ℕ) (t : ℤ) (x : C R X s t) :
      barD A s t (e s t x) = e (s+1) t (A.d s t x) := by
    ext f
    exact A.transpose s t f x
  have iff (s : ℕ) (t : ℤ) (x : C R X s t) :
      e s t x ∈ (barD A s t).ker ↔ x ∈ (A.d s t).ker := by
    rw [AddMonoidHom.mem_ker,AddMonoidHom.mem_ker,law,map_eq_zero_iff _ (e _ _).injective]
  let k (s : ℕ) (t : ℤ) : (barD A s t).ker ≃+ (A.d s t).ker :=
    { toFun := fun y => ⟨(e s t).symm y.val,(iff _ _ _).mp (by rw [AddEquiv.apply_symm_apply]; exact y.property)⟩
      invFun := fun x => ⟨e s t x.val,(iff _ _ _).mpr x.property⟩
      left_inv := fun _ => Subtype.ext (AddEquiv.apply_symm_apply _ _)
      right_inv := fun _ => Subtype.ext (AddEquiv.symm_apply_apply _ _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  refine ⟨law,fun s t => (A.cls s t).comp (k s t).toAddMonoidHom,
    fun s t => (A.surj s t).comp (k s t).surjective,
    fun t => (A.initial t).comp (k 0 t).injective,?_,?_⟩
  · intro s t x
    change A.cls (s+1) t (k _ _ x) = 0 ↔ _
    rw [A.exact]
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨e s t a,?_⟩
      rw [law,ha]
      exact (e _ _).apply_symm_apply _
    · rintro ⟨a,ha⟩
      obtain ⟨v,rfl⟩ := (e s t).surjective a
      rw [law] at ha
      exact ⟨v,(e _ _).eq_symm_apply.mpr ha⟩
  · intro s t x y hy
    exact congrArg (A.cls s t) (show k s t y = x from
      Subtype.ext ((e s t).symm_apply_eq.mpr hy))

lemma lowerBound (I : Identification V) [IsIso F.loc] (h : Input P X) (he : ModPrime p E) :
    ∃ b : ℤ, ∀ (s : ℕ) (t : ℤ), t < b+s → Subsingleton (C R X s t) := by
  let := V.lim.add
  obtain ⟨b,hb⟩ := inputBounded (bounds h)
  have hs (s : ℕ) : AdamsCompletion.Bounded (stage F X s) b := by
    induction s with
    | zero => exact hb
    | succ s ih => exact (oneStep F he _ _ ih).1
  refine ⟨b,?_⟩
  intro s t ht
  have hz : Subsingleton (V.cpl.E s (s-t)) := by
    let j := -((s:ℤ)-t)
    have ha := (hs s).2 j (by unfold j; omega)
    have hc := (hs (s+1)).2 (j-1) (by unfold j; omega)
    have hh (a : V.cpl.E s (s-t)) : a = 0 := by
      have : Subsingleton (V.cpl.D (s+1) (s-t+1)) := by
        rw [show j-1 = -((s:ℤ)-t+1) by unfold j; omega] at hc
        exact hc
      obtain ⟨v,rfl⟩ := (jk a).mp (Subsingleton.elim _ _)
      rw [@Subsingleton.elim _ ha v 0,map_zero]
    exact ⟨fun a b => (hh a).trans (hh b).symm⟩
  exact (coord I s (s-t) t (by omega)).surjective.subsingleton

lemma sameLimit {T : Quotients D} (L K : Completion T) (v : derivedVanishes T) :
    ∃ a : L.target ≅ K.target, ∀ s, a.hom ≫ K.into ≫ K.pr s = L.into ≫ L.pr s := by
  obtain ⟨f,hf⟩ := Tower.Completed.assembleLimit K (fun s => L.into ≫ L.pr s) (by
    intro s
    let := L.add
    have e := congrArg (fun g => g ≫ L.pr s) (Tower.triangleZero L.limit)
    rw [Category.assoc,L.formula,Preadditive.comp_sub,zero_comp] at e
    rw [Category.assoc]
    exact (sub_eq_zero.mp e).symm)
  have : IsIso f := by
    apply whitehead P
    intro j
    have r (x : group L.target j) (s : ℕ) :
        TowerLimit.res K j s ((homotopy j).map f x) = TowerLimit.res L j s x := by
      unfold TowerLimit.res
      rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,hf]
    constructor
    · intro x y hxy
      apply (TowerLimit.milnor L v j _ (TowerLimit.compat L j y)).unique _ (fun _ => rfl)
      intro s
      exact (r x s).symm.trans (by rw [hxy,r])
    · intro y
      obtain ⟨x,hx,_⟩ := TowerLimit.milnor L v j (fun s => TowerLimit.res K j s y) (TowerLimit.compat K j y)
      refine ⟨x,(TowerLimit.milnor K v j _ (TowerLimit.compat K j y)).unique ?_ (fun _ => rfl)⟩
      exact fun s => (r x s).trans (hx s)
  exact ⟨asIso f,hf⟩

section Words
open PrimeAdamsSpec
variable [Preadditive Ho.{u}] (S : SphereSystem P)
variable (R)
  (z : ∀ t, group (shiftH E S t) t ≃+ ZMod p.val)

lemma pullProlong {Y Z T : Ho.{u}} (a : Y ⟶ Z) (f : Z ⟶ smash P E T) :
    letI := P.derived
    E ◁ a ≫ prolong R f = prolong R (a ≫ f) := by
  let := P.derived
  simp only [prolong,whiskerLeft_comp,Category.assoc]

lemma unitProlong {Y Z : Ho.{u}} (f : Y ⟶ smash P E Z) :
    insert P R Y ≫ prolong R f = f := by
  let := P.derived
  let : MonObj E := R
  change Y ⟶ E ⊗ Z at f
  change front E Y ≫ E ◁ f ≫ contract E Z = f
  rw [Cobar.frontNat_assoc,front,contract,leftUnitor_tensor_inv,Category.assoc,
    Category.assoc,associator_inv_naturality_left_assoc,Iso.hom_inv_id_assoc,
    ← comp_whiskerRight,MonObj.one_mul,← comp_whiskerRight,Iso.inv_hom_id,
    id_whiskerRight,Category.comp_id]

lemma barFaces (X : Ho.{u}) (s : ℕ) (i t : ℤ) (g : shiftH E S i ⟶ shiftH E S t)
    (f : Chains S E X (s+1) i) :
    face P E R X (s+1) 0 ≫ cons R g f = f ≫ g ∧
    ∀ j : Fin (s+1), face P E R X (s+1) j.succ ≫ cons R g f =
      cons R g (face P E R X s j ≫ f) := by
  let := P.derived
  constructor
  · change insert P R _ ≫ prolong R f ≫ g = _
    rw [← Category.assoc,unitProlong]
  · intro j
    change E ◁ face P E R X s j ≫ prolong R f ≫ g = _
    rw [← Category.assoc,pullProlong]
    rfl

include z in
lemma dualMiddle (Y : Ho.{u}) (i t : ℤ) (g : shiftH E S i ⟶ shiftH E S t)
    (f : Y ⟶ shiftH E S i) (x : group (smash P E Y) t) :
    letI := P.derived
    letI : MonObj E := R
    test S R p z _ t ((homotopy t).map (middle E Y) x) (cons R g f) =
      test S R p z Y t x (f ≫ g) := by
  let := P.derived
  let : MonObj E := R
  have h : middle E Y ≫ prolong R (cons R g f) = prolong R (f ≫ g) := by
    change E ◁ insert P R Y ≫ _ = _
    rw [pullProlong,cons,← Category.assoc,unitProlong]
  unfold test
  erw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,h]
  rfl

lemma dualFace (X : Ho.{u}) (s : ℕ) (t : ℤ) (y : group (CobarSpec.power P E X (s+1)) t)
    (f : Chains S E X (s+1) t) (j : Fin (s+1)) :
    test S R p z _ t ((homotopy t).map (face P E R X (s+1) j.succ) y) f =
    test S R p z _ t y (face P E R X s j ≫ f) := by
  let := P.derived
  have h : face P E R X (s+1) j.succ ≫ prolong R f = prolong R (face P E R X s j ≫ f) :=
    pullProlong R _ _
  unfold test
  erw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,h]
  rfl

lemma barDifferential (A : ExtPage p V) (s : ℕ) (t : ℤ) (x : C R X s t)
    (i : ℤ) (g : shiftH E S i ⟶ shiftH E S t) (f : Chains S E X s i) :
    let y := (homotopy t).map (identify P E X s).hom x.val
    test S R p z _ t ((homotopy t).map (identify P E X (s+1)).hom (A.d s t x).val) (cons R g f) =
      z t ((homotopy t).map g ((homotopy t).map (prolong R f) y)) -
      ∑ j : Fin (s+1), (-1 : ℤ)^j.val • test S R p z _ t y (face P E R X s j ≫ cons R g f) := by
  intro y
  have h : (homotopy t).map (identify P E X (s+1)).hom (A.d s t x).val =
      ∑ j : Fin (s+2), (-1 : ℤ)^j.val • (homotopy t).map (face P E R X (s+1) j) y := by
    rw [A.formula]
    unfold CobarSpec.differential
    simp only [AddMonoidHom.finsetSum_apply,AddMonoidHom.smul_apply,
      map_sum,map_zsmul]
    apply Finset.sum_congr rfl
    intro j _
    unfold y
    simp only [CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply]
    erw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,
      Iso.inv_hom_id,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]
  rw [h,Fin.sum_univ_succ]
  have h0 : face P E R X (s+1) 0 ≫ prolong R (cons R g f) = cons R g f :=
    unitProlong R _
  simp only [test,map_add,map_neg,map_sum,map_zsmul,Fin.val_zero,pow_zero,one_smul,Fin.val_succ,
    pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]
  congr 1
  · have eq (v : group (CobarSpec.power P E X (s+1)) t) :
        (homotopy t).map (prolong R (cons R g f)) ((homotopy t).map (face P E R X (s+1) 0) v) =
          (homotopy t).map g ((homotopy t).map (prolong R f) v) := by
        erw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,h0]
        exact ConcreteCategory.congr_hom ((homotopy t).map_comp (prolong R f) g) v
    exact congrArg (z t) (eq y)
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg ((-1 : ℤ)^j.val • ·) (dualFace R S z X s t y (cons R g f) j)
end Words

section Normalize
variable [Preadditive Ho.{u}] (S : SphereSystem P) (R : StableRing P E)
variable (p : Nat.Primes) (X : Ho.{u})

lemma tensor_ext {s : ℕ} {t : ℤ} (h : FreeStep S R p X s t)
    (a b : Chains S E X (s+1) t →+ ZMod p.val)
    (hab : ∀ i (g : shiftH E S i ⟶ shiftH E S t) (f : Chains S E X s i),
      a (cons R g f) = b (cons R g f)) : a = b := by
  have hz := h.2 (fun _ => 0)
  have hsub : a - b = 0 := hz.unique (by
    intro i g f
    exact sub_eq_zero.mpr (hab i g f)) (fun _ _ _ => rfl)
  exact sub_eq_zero.mp hsub

lemma restrictWord {s : ℕ} {t : ℤ} (h : FreeStep S R p X s t)
    (a : Chains S E X (s+1) t →+ ZMod p.val)
    (i : ℤ) (g : shiftH E S i ⟶ shiftH E S t) :
    ∃ b : Chains S E X s i →+ ZMod p.val, ∀ f, b f = a (cons R g f) := by
  refine ⟨AddMonoidHom.mk' (fun f => a (cons R g f)) ?_,fun _ => rfl⟩
  intro x y
  rw [(h.1 i g g x y).2,map_add]

lemma contractProlong {Y Z : Ho.{u}} (f : Y ⟶ smash P E Z) :
    letI := P.derived
    letI : MonObj E := R
    contract E Y ≫ prolong R f = prolong R (prolong R f) := by
  let := P.derived
  let : MonObj E := R
  have m : contract E (E ⊗ Z) ≫ contract E Z =
      E ◁ contract E Z ≫ contract E Z := Cobar.adjacentFold P E R Z 0 0
  simp only [prolong,Cobar.contractNat_assoc,whiskerLeft_comp,Category.assoc]
  exact congrArg (E ◁ E ◁ f ≫ ·) m

def degeneracyWord (t : ℤ) : (s : ℕ) → Fin (s+1) →
    (Chains S E X s t → Chains S E X (s+1) t)
  | _, ⟨0,_⟩, f => prolong R f
  | k+1, ⟨j+1,h⟩, f => Cobar.foldAt P E R X k ⟨j,Nat.lt_of_succ_lt_succ h⟩ ≫ f

lemma degPull (t : ℤ) (s : ℕ) (j : Fin (s+1)) (f : Chains S E X s t) :
    Cobar.foldAt P E R X s j ≫ prolong R f =
      prolong R (degeneracyWord S R X t s j f) := by
  cases s with
  | zero =>
    have hj : j = 0 := by apply Fin.ext; simp
    subst j
    exact contractProlong R f
  | succ k =>
    refine Fin.cases ?_ (fun j => ?_) j
    · exact contractProlong R f
    · exact pullProlong R (Cobar.foldAt P E R X k j) f

lemma annIff (h : ∀ s t, FreeStep S R p X s t) (s : ℕ) (t : ℤ)
    (a : Chains S E X (s+1) t →+ ZMod p.val) :
    (∀ j f, a (degeneracyWord S R X t s j f) = 0) ↔ Reduced S R p X (s+1) t a := by
  induction s generalizing t with
  | zero =>
    rw [Reduced]
    constructor
    · intro ha
      refine ⟨fun f => ?_,fun i g => ?_⟩
      · rw [cons,Category.comp_id]
        exact ha 0 f
      · obtain ⟨b,hb⟩ := restrictWord S R p X (h _ _) a i g
        exact ⟨b,hb,by rw [Reduced]; trivial⟩
    · intro ha j f
      have hj : j = 0 := by apply Fin.ext; simp
      subst j
      have q := ha.1 f; rw [cons,Category.comp_id] at q; exact q
  | succ s ih =>
    rw [Reduced]
    constructor
    · intro ha
      refine ⟨fun f => ?_,fun i g => ?_⟩
      · rw [cons,Category.comp_id]
        exact ha 0 f
      · obtain ⟨b,hb⟩ := restrictWord S R p X (h _ _) a i g
        refine ⟨b,hb,(ih i b).mp ?_⟩
        intro j f
        rw [hb,cons,← degPull,Category.assoc]
        exact ha j.succ (cons R g f)
    · intro ha j
      refine Fin.cases ?_ (fun k => ?_) j
      · intro f
        have q := ha.1 f; rw [cons,Category.comp_id] at q; exact q
      · let d := Cobar.foldAt P E R X s k
        let b : Chains S E X (s+1) t →+ ZMod p.val :=
          AddMonoidHom.mk' (fun f => a (d ≫ f)) (by
            intro f g
            rw [Preadditive.comp_add,map_add])
        suffices hb : b = 0 from fun f => DFunLike.congr_fun hb f
        apply tensor_ext S R p X (h s t)
        intro i g f
        obtain ⟨c,hc,hr⟩ := ha.2 i g
        have hz := (ih i c).mpr hr k f
        rw [hc,cons,← degPull,Category.assoc] at hz
        exact hz
end Normalize

section Compare
variable [Preadditive Ho.{u}] (S : SphereSystem P)
variable (R) (z : ∀ t, group (shiftH E S t) t ≃+ ZMod p.val)
variable (w : ∀ s t, group (CobarSpec.power P E X (s+1)) t ≃+ (Chains S E X s t →+ ZMod p.val))
  (hw : ∀ s t x f, w s t x f = test S R p z _ t x f)
  (h : ∀ s t, FreeStep S R p X s t)

include hw h in
lemma normalizedIff (s : ℕ) (t : ℤ) (x : group (cobarObject P E X s) t) :
    x ∈ C R X s t ↔ Reduced S R p X s t
        (w s t ((homotopy t).map (identify P E X s).hom x)) := by
  cases s with
  | zero => simp [C,normalized,Reduced]
  | succ s =>
    rw [← annIff S R p X h]
    change x ∈ normalized P E R X (s+1) t ↔ _
    rw [normalized,AddSubgroup.mem_iInf]
    apply forall_congr'
    intro j
    let a := ((homotopy t).mapIso (identify P E X s)).addCommGroupIsoToAddEquiv.trans (w s t)
    change (homotopy t).map (degeneracy P E R X s j) x = 0 ↔ _
    rw [← a.injective.eq_iff, map_zero]
    constructor
    · intro ha f
      have hx := DFunLike.congr_fun ha f
      change w s t ((homotopy t).map (identify P E X s).hom
        ((homotopy t).map (degeneracy P E R X s j) x)) f = 0 at hx
      erw [hw,test,← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,
        ← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,
        Cobar.foldAt_eq_assoc,degPull S R X t] at hx
      erw [hw,test,← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
      exact hx
    · intro ha
      ext f
      change w s t ((homotopy t).map (identify P E X s).hom
        ((homotopy t).map (degeneracy P E R X s j) x)) f = 0
      specialize ha f
      erw [hw,test,← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp] at ha
      erw [hw,test,← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,
        ← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,
        Cobar.foldAt_eq_assoc,degPull S R X t]
      exact ha
end Compare
section Assembly
variable [Preadditive Ho.{u}] (S : SphereSystem P)
  (e : ∀ j X, (S.S j ⟶ X) ≃+ group X j)
  (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)

include e al in
lemma shiftDegree (Y : Ho.{u}) (i t : ℤ) :
    Nonempty (group (smash P Y (S.S i)) t ≃+ group Y (t-i)) := by
  let := P.derived
  let := P.braiding
  let pair (k l : ℤ) (h : 0 = l+k) : tensorLeft (S.S k) ⋙ tensorLeft (S.S l) ≅ 𝟭 Ho.{u} :=
    (tensorLeftTensor _ _).symm ≪≫ (curriedTensor Ho.{u}).mapIso
      ((S.split l k 0 h).symm ≪≫ S.zero) ≪≫ leftUnitorNatIso Ho.{u}
  let L := tensorLeft (S.S i)
  let eqv := CategoryTheory.Equivalence.mk L (tensorLeft (S.S (-i)))
      (pair _ _ (by omega)).symm (pair _ _ (by omega))
  let : L.IsEquivalence := eqv.isEquivalence_functor
  let : L.Additive := al _
  let a := S.split i (t-i) t (by omega)
  let f : (S.S (t-i) ⟶ Y) →+ (S.S t ⟶ L.obj Y) :=
    { toFun := fun x => a.hom ≫ L.map x
      map_zero' := by rw [L.map_zero,comp_zero]
      map_add' := fun _ _ => by rw [L.map_add,Preadditive.comp_add] }
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact L.map_injective ((cancel_epi a.hom).mp h)
    · intro x
      obtain ⟨g,hg⟩ := L.map_surjective (a.inv ≫ x)
      exact ⟨g,by change a.hom ≫ L.map g = _; rw [hg,Iso.hom_inv_id_assoc]⟩
  exact ⟨((homotopy t).mapIso (β_ Y (S.S i))).addCommGroupIsoToAddEquiv.trans
    ((e t _).symm.trans ((AddEquiv.ofBijective f hf).symm.trans (e (t-i) Y)))⟩

include e al in
lemma shifts (he : ModPrime p E) (i t : ℤ) :
    Nonempty (group (smash P E (shiftH E S i)) t ≃+ Gamma P E (t-i)) ∧
    (i ≠ t → Subsingleton (group (shiftH E S i) t)) := by
  let := P.derived
  refine ⟨⟨((homotopy t).mapIso (α_ E E (S.S i)).symm).addCommGroupIsoToAddEquiv.trans
    (shiftDegree S e al (E ⊗ E) i t).some⟩,fun hi => ?_⟩
  have := he.2 (t-i) (by omega)
  exact (shiftDegree S e al E i t).some.injective.subsingleton

lemma powersBound (R : StableRing P E) (he : ModPrime p E) {b : ℤ}
    (hb : Bounded X b) (s : ℕ) : Bounded (CobarSpec.power P E X s) b := by
  induction s with
  | zero => exact hb
  | succ s ih =>
    have he' : Bounded E 0 := by
      refine ⟨?_,fun j hj => he.2 j (by omega)⟩
      intro j
      have : Finite (group E j) := by
        by_cases hj : j = 0
        · subst j
          have : NeZero p.val := ⟨p.property.ne_zero⟩
          exact Finite.of_injective _ he.1.some.injective
        · have := he.2 j hj
          infer_instance
      exact Module.Finite.of_finite
    let a := (spherePi P 0).some.addCommGroupIsoToAddEquiv.trans sphereDegree.{u}.2.choose
    have sur := (cyclicMap a he.1.some _ (unitNonzero R he)).1
    exact (smashArrow P ih he' sur).1

lemma powersFinite (R : StableRing P E) (he : ModPrime p E) {b : ℤ}
    (hb : Bounded X b) (s : ℕ) (t : ℤ) : Finite (group (CobarSpec.power P E X (s+1)) t) := by
  have : Module.Finite ℤ (group (CobarSpec.power P E X (s+1)) t) :=
    (powersBound R he hb (s+1)).1 t
  apply Module.finite_of_fg_torsion
  intro x
  refine ⟨⟨(p.val : ℤ),mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast p.property.ne_zero)⟩,?_⟩
  change (p.val : ℤ) • x = 0
  rw [natCast_zsmul]
  exact layerTorsion R he _ _ _
end Assembly
section
variable [Preadditive Ho.{u}] (S : SphereSystem P)
  (e : ∀ j X, (S.S j ⟶ X) ≃+ group X j)
  (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)

include e al in
lemma assemble (he : ModPrime p E) (hx : Input P X) (A : ExtPage p V)
    (z : ∀ t, group (shiftH E S t) t ≃+ ZMod p.val)
    (dual : ∀ Y t, ∃ e : (Y ⟶ shiftH E S t) ≃+ (group (smash P E Y) t →+ ZMod p.val),
      ∀ f x, e f x = test S R p z Y t x f)
    (h : ∀ s t, FreeStep S R p X s t) : WordModel S A := by
  obtain ⟨b,hb⟩ := inputBounded (bounds hx)
  have fin := powersFinite R he hb
  refine ⟨z,shifts S e al he,dual,fun s t => ⟨fin s t,h s t⟩,dualMiddle R S z,?_⟩
  have pair (s : ℕ) (t : ℤ) :
      ∃ w : group (CobarSpec.power P E X (s+1)) t ≃+ (Chains S E X s t →+ ZMod p.val),
        ∀ x f, w x f = test S R p z _ t x f := by
    let Y := CobarSpec.power P E X s
    obtain ⟨a,ha⟩ := dual Y t
    let B := group (smash P E Y) t
    have : Finite B := fin s t
    let d := AddEquiv.ofBijective _ (bidual p B (layerTorsion R he Y t))
    let c : ((B →+ ZMod p.val) →+ ZMod p.val) ≃+ (Chains S E X s t →+ ZMod p.val) :=
      { toFun := fun f => f.comp a.toAddMonoidHom
        invFun := fun f => f.comp a.symm.toAddMonoidHom
        left_inv := by intro f; ext x; exact congrArg f (a.apply_symm_apply x)
        right_inv := by intro f; ext x; exact congrArg f (a.symm_apply_apply x)
        map_add' := fun _ _ => rfl }
    exact ⟨d.trans c,fun x f => ha f x⟩
  choose w hw using pair
  refine ⟨w,hw,normalizedIff R S z w hw h,?_,?_,barFaces R S X⟩
  intro s t x i g f
  simp only [hw]
  exact barDifferential R S z A s t x i g f
  intro i t g f
  change insert P R X ≫ prolong R f ≫ g = _
  rw [← Category.assoc,unitProlong]
end

open BraidedCategory in
lemma swapProlong (R : StableRing P E) (hc : StableComm P E R)
    {Y Z : Ho.{u}} (f : Y ⟶ smash P E Z) :
    letI := P.derived
    letI := P.braiding
    letI : MonObj E := R
    (β_ E Y).hom ≫ extend E (f ≫ (β_ E Z).hom) = prolong R f ≫ (β_ E Z).hom := by
  let := P.derived
  let := P.braiding
  let : MonObj E := R
  let : IsCommMonObj E := hc
  change Y ⟶ E ⊗ Z at f
  erw [extend,comp_whiskerRight,Category.assoc,← braiding_naturality_right_assoc,
    prolong,contract,Category.assoc,Category.assoc,braiding_naturality_left,
    braiding_tensor_right_hom,braiding_tensor_left_hom]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [← braiding_tensor_left_hom_assoc,← braiding_naturality_left,← comp_whiskerRight_assoc,IsCommMonObj.mul_comm,braiding_naturality_left,braiding_tensor_left_hom]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]

def postIso [Preadditive Ho.{u}] (T : Ho.{u}) {Y Z : Ho.{u}} (a : Y ≅ Z) :
    (T ⟶ Y) ≃+ (T ⟶ Z) where
  toFun f := f ≫ a.hom
  invFun f := f ≫ a.inv
  left_inv := by intro; simp
  right_inv := by intro; simp
  map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _

lemma leftDual [Preadditive Ho.{u}] (S : SphereSystem P)
    (e : ∀ j X, (S.S j ⟶ X) ≃+ group X j)
    (he : ∀ j X f, e j X f = (homotopy j).map f (S.a j))
    (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)
    (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
    (R : StableRing P E) (h : ModPrime p E) (hc : StableComm P E R) :
    ∃ z : ∀ t, group (shiftH E S t) t ≃+ ZMod p.val,
    ∀ Y t, ∃ a : (Y ⟶ shiftH E S t) ≃+ (group (smash P E Y) t →+ ZMod p.val),
      ∀ f x, a f x = test S R p z Y t x f := by
  let := P.derived
  let := P.braiding
  let : MonObj E := R
  choose c hc' using rightDual S e he ar al R h
  let k (t : ℤ) (Y : Ho.{u}) := (e t (E ⊗ Y)).symm.trans (postIso _ (β_ E Y))
  refine ⟨fun t => (k t (S.S t)).trans (c t),?_⟩
  intro Y t
  obtain ⟨b,hb⟩ := hc' t Y
  let d : ((S.S t ⟶ Y ⊗ E) →+ ZMod p.val) ≃+ (group (smash P E Y) t →+ ZMod p.val) :=
    { toFun := fun f => f.comp (k t Y).toAddMonoidHom
      invFun := fun f => f.comp (k t Y).symm.toAddMonoidHom
      left_inv := by intro f; ext x; exact congrArg f ((k t Y).apply_symm_apply x)
      right_inv := by intro f; ext x; exact congrArg f ((k t Y).symm_apply_apply x)
      map_add' := fun _ _ => rfl }
  refine ⟨(postIso Y (β_ E (S.S t))).trans (b.trans d),?_⟩
  intro f x
  obtain ⟨v,rfl⟩ := (e t (E ⊗ Y)).surjective x
  change b (f ≫ (β_ E (S.S t)).hom) (k t Y (e t _ v)) =
    c t (k t (S.S t) ((homotopy t).map (prolong R f) (e t _ v)))
  have nat : (homotopy t).map (prolong R f) (e t _ v) = e t _ (v ≫ prolong R f) := by
    rw [he,he,← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
  rw [hb,nat]
  simp only [k,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  erw [AddEquiv.symm_apply_apply]
  change c t ((v ≫ (β_ E Y).hom) ≫ extend E (f ≫ (β_ E (S.S t)).hom)) =
    c t ((v ≫ prolong R f) ≫ (β_ E (S.S t)).hom)
  rw [Category.assoc,swapProlong R hc,Category.assoc]

lemma finiteDetect {W : Type*} [AddCommGroup W] [Finite W] {I : Type*}
    {B : I → Type*} [∀ i, AddCommGroup (B i)] (r : ∀ i, W →+ B i)
    (h : ∀ x : W, (∀ i, r i x = 0) → x = 0) :
    ∃ K : Finset I, ∀ x y : W, (∀ i ∈ K, r i x = r i y) → x = y := by
  classical
  have ex (x : {x : W // x ≠ 0}) : ∃ i, r i x.val ≠ 0 := by
    by_contra! he
    exact x.property (h x.val he)
  choose f hf using ex
  let := Fintype.ofFinite {x : W // x ≠ 0}
  refine ⟨Finset.univ.image f,fun x y he => ?_⟩
  by_contra ne
  let a : {x : W // x ≠ 0} := ⟨x-y,sub_ne_zero.mpr ne⟩
  apply hf a
  exact (map_sub (r (f a)) x y).trans (sub_eq_zero.mpr
    (he _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)))

section Coordinates
variable [Preadditive Ho.{u}] (S : SphereSystem P) (R : StableRing P E)
    (p : Nat.Primes) (X : Ho.{u}) (s : ℕ) (t : ℤ)
    {I : Type u} (d : I → ℤ)
    (r : ∀ j, shiftH E S (d j) ⟶ CobarSpec.power P E X (s+1))
    (q : ∀ j, Chains S E X s (d j))

def restrictOp (j : I) : Chains S E X (s+1) t →+ (shiftH E S (d j) ⟶ shiftH E S t) :=
  AddMonoidHom.mk' (fun f => r j ≫ f) (fun _ _ => Preadditive.comp_add _ _ _ _ _ _)

lemma freeCoordinates [Finite (Chains S E X (s+1) t)]
    (det : ∀ a : Chains S E X (s+1) t, (∀ j, r j ≫ a = 0) → a = 0)
    (diag : ∀ j, r j ≫ prolong R (q j) = 𝟙 _)
    (off : ∀ j k, j ≠ k → r j ≫ prolong R (q k) = 0)
    (scalar : ∀ j (f : Chains S E X s (d j)), ∃ n : ℤ, r j ≫ prolong R f = n • 𝟙 _)
    (other : ∀ j i, d j ≠ i → ∀ f : Chains S E X s i, r j ≫ prolong R f = 0)
    (inj : ∀ i (g : shiftH E S i ⟶ shiftH E S t), g ≠ 0 →
      Function.Injective (fun f : Chains S E X s i => cons R g f))
    (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive) :
    FreeStep S R p X s t := by
  classical
  let := P.derived
  let : MonObj E := R
  have add (i : ℤ) (g : shiftH E S i ⟶ shiftH E S t) (x y : Chains S E X s i) :
      cons R g (x+y) = cons R g x + cons R g y := by
    have a : E ◁ (x+y) = E ◁ x + E ◁ y := (tensorLeft E).map_add
    simp only [cons,prolong,a,Preadditive.add_comp]
  refine ⟨fun i g g' x y => ⟨Preadditive.comp_add _ _ _ _ _ _,add i g x y⟩,?_⟩
  intro l
  let v := restrictOp S X s t d r
  obtain ⟨K,hK⟩ := finiteDetect v det
  have dec (x : Chains S E X (s+1) t) :
      x = ∑ j ∈ K, cons R (v j x) (q j) := by
    apply hK
    intro j hj
    rw [map_sum,Finset.sum_eq_single_of_mem j hj]
    · change _ = r j ≫ prolong R (q j) ≫ v j x
      rw [← Category.assoc,diag,Category.id_comp]
    · intro k _ hk
      change r j ≫ prolong R (q k) ≫ v k x = 0
      rw [← Category.assoc,off _ _ (Ne.symm hk),zero_comp]
  let a : Chains S E X (s+1) t →+ ZMod p.val :=
    AddMonoidHom.mk' (fun x => ∑ j ∈ K, l _ (v j x) (q j)) (by
      intros; simp only [map_add,AddMonoidHom.add_apply,Finset.sum_add_distrib])
  refine ⟨a,?_,?_⟩
  · intro i g f
    by_cases hg : g = 0
    · subst g
      simp [cons]
    let m : Chains S E X s i →+ Chains S E X (s+1) t :=
      AddMonoidHom.mk' _ (add i g)
    have aux (j : I) : ∃ y : Chains S E X s i,
        cons R (v j (m f)) (q j) = m y ∧ l _ (v j (m f)) (q j) = l _ g y := by
      by_cases eq : d j = i
      · subst i
        obtain ⟨n,hn⟩ := scalar j f
        have hv : v j (m f) = n • g := by
          change r j ≫ prolong R f ≫ g = _
          rw [← Category.assoc,hn,Preadditive.zsmul_comp,Category.id_comp]
        refine ⟨n • q j,?_,?_⟩
        · rw [hv,map_zsmul,cons,Preadditive.comp_zsmul]; rfl
        · rw [hv,map_zsmul,map_zsmul,AddMonoidHom.smul_apply]
      · have hv : v j (m f) = 0 := by
          change r j ≫ prolong R f ≫ g = _
          rw [← Category.assoc,other j i eq,zero_comp]
        exact ⟨0,by simp [hv,cons],by simp [hv]⟩
    choose y hy hy' using aux
    have eq : f = ∑ j ∈ K, y j := by
      apply inj i g hg
      change m f = m _
      rw [map_sum,dec (m f)]
      exact Finset.sum_congr rfl fun j _ => hy j
    change (∑ j ∈ K, l _ (v j (m f)) (q j)) = _
    exact (Finset.sum_congr rfl (fun j _ => hy' j)).trans
      ((map_sum (l i g) y K).symm.trans (congrArg (l i g) eq.symm))
  · intro b hb
    ext x
    change b x = ∑ j ∈ K, l _ (v j x) (q j)
    calc
      _ = b (∑ j ∈ K, cons R (v j x) (q j)) := congrArg b (dec x)
      _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun j _ => hb _ _ _
end Coordinates

lemma scalar_cancel {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (p : Nat.Primes) (x : A) (y : B) (hx : p.val • x = 0) (hy : p.val • y = 0)
    (hne : y ≠ 0) (m n : ℤ) (h : m • y = n • y) : m • x = n • x := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have div : (p.val : ℤ) ∣ m-n := by
    rw [← addOrderOf_eq_prime hy hne,addOrderOf_dvd_iff_zsmul_eq_zero,sub_smul,h,sub_self]
  obtain ⟨k,hk⟩ := div
  rw [← sub_eq_zero,← sub_smul,hk,mul_comm,mul_smul,natCast_zsmul,hx,smul_zero]

section
variable [Preadditive Ho.{u}] (S : SphereSystem P) (R : StableRing P E)
    (p : Nat.Primes) (X : Ho.{u}) (s : ℕ)
    {I : Type u} (d : I → ℤ)
    (r : ∀ j, shiftH E S (d j) ⟶ CobarSpec.power P E X (s+1))

lemma cons_injective
    (det : ∀ i (a b : Chains S E X (s+1) i), (∀ j, r j ≫ a = r j ≫ b) → a = b)
    (scalar : ∀ j (f : Chains S E X s (d j)), ∃ n : ℤ, r j ≫ prolong R f = n • 𝟙 _)
    (other : ∀ j i, d j ≠ i → ∀ f : Chains S E X s i, r j ≫ prolong R f = 0)
    (kill : ∀ Y t (f : Y ⟶ shiftH E S t), p.val • f = 0)
    (i t : ℤ) (g : shiftH E S i ⟶ shiftH E S t) (hg : g ≠ 0) :
    Function.Injective (fun f : Chains S E X s i => cons R g f) := by
  intro f f' h
  suffices eq : prolong R f = prolong R f' by
    rw [← unitProlong R f,← unitProlong R f',eq]
  apply det i
  intro j
  by_cases e : d j = i
  · subst i
    obtain ⟨m,hm⟩ := scalar j f
    obtain ⟨n,hn⟩ := scalar j f'
    rw [hm,hn]
    apply scalar_cancel p _ g (kill _ _ _) (kill _ _ _) hg
    change prolong R f ≫ g = prolong R f' ≫ g at h
    have hh := congrArg (r j ≫ ·) h
    rwa [← Category.assoc,← Category.assoc,hm,hn,Preadditive.zsmul_comp,
      Preadditive.zsmul_comp,Category.id_comp] at hh
  · rw [other j i e,other j i e]
end

lemma freeStep [Preadditive Ho.{u}] (S : SphereSystem P)
    (e : ∀ j X, (S.S j ⟶ X) ≃+ group X j)
    (he : ∀ j X f, e j X f = (homotopy j).map f (S.a j))
    (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)
    (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
    (R : StableRing P E) (h : ModPrime p E) (comm : StableComm P E R)
    (kill : ∀ Y t (f : Y ⟶ shiftH E S t), p.val • f = 0)
    (X : Ho.{u}) (s : ℕ) (t : ℤ) [Finite (Chains S E X (s+1) t)] :
    FreeStep S R p X s t := by
  classical
  let := P.derived
  let := P.braiding
  let : MonObj E := R
  let Y := CobarSpec.power P E X s
  obtain ⟨K,d',w,hw⟩ := basis S e al R h Y
  let G := P.comparison.inverse
  let iso j := RightBasis.piIso P j (Triangles.P j) (Triangles.πfac j)
  let u j X := (e j X).trans ((iso j).symm.app X).addCommGroupIsoToAddEquiv
  have nat j X Y (f : X ⟶ Y) b :
      u j Y (b ≫ f) = (Triangles.P j).map (G.map f) (u j X b) := by
    unfold u
    simp only [AddEquiv.trans_apply,he]
    change (iso j).inv.app Y ((homotopy j).map (b ≫ f) (S.a j)) =
      (Triangles.P j).map (G.map f) ((iso j).inv.app X ((homotopy j).map b (S.a j)))
    rw [CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply]
    exact ConcreteCategory.congr_hom ((iso j).inv.naturality f) _
  have hd : RightBasis.Detects S.S := RightBasis.detectTransfer G Triangles.P S.S u nat RightBasis.whitehead
  have hc : RightBasis.CompactFamily S.S := RightBasis.compactTransfer G Triangles.P S.S u nat Compactness.piCoproduct
  let := RightBasis.coproducts.{u}
  let : HasCoproducts.{u} Ho.{u} := fun _ => Adjunction.hasColimitsOfShape_of_equivalence G
  let adj := RightBasis.leftAdjoints P
  obtain ⟨col⟩ := RightBasis.wedge hc hd hw
  let b i := β_ E (S.S i)
  let r (j : K) : shiftH E S (d' j) ⟶ CobarSpec.power P E X (s+1) :=
    (b (d' j)).hom ≫ extend E (w j) ≫ (β_ E Y).inv
  have det (i : ℤ) (a a' : Chains S E X (s+1) i) (ha : ∀ j, r j ≫ a = r j ≫ a') : a = a' := by
    apply (cancel_epi (β_ E Y).inv).mp
    apply Cofan.IsColimit.hom_ext col
    intro j
    apply (cancel_epi (b (d' j)).hom).mp
    have hj := ha j
    simp only [r,Category.assoc] at hj
    exact hj
  let val (j : K) (i : ℤ) (f : Chains S E X s i) := w j ≫ extend E (f ≫ (b i).hom)
  have move (j : K) i (f : Chains S E X s i) :
      (r j ≫ prolong R f) ≫ (b i).hom = (b (d' j)).hom ≫ extend E (val j i f) := by
    have swap : prolong R f ≫ (b i).hom = (β_ E Y).hom ≫ extend E (f ≫ (b i).hom) :=
      (swapProlong R comm f).symm
    simp only [r,val,Category.assoc,swap,Iso.inv_hom_id_assoc,RightBasis.assoc]
  have gone (j : K) i (f : Chains S E X s i) (hz : val j i f = 0) :
      r j ≫ prolong R f = 0 := by
    apply (cancel_mono (b i).hom).mp
    rw [move,hz,extend]
    have hz' : (0 : S.S (d' j) ⟶ S.S i ⊗ E) ▷ E = 0 := (tensorRight E).map_zero _ _
    rw [hz',zero_comp,comp_zero,zero_comp]
  have other (j : K) i (ne : d' j ≠ i) (f : Chains S E X s i) : r j ≫ prolong R f = 0 :=
    gone j i f (@Subsingleton.elim _ ((coeff S e al R h _ _).2.1 ne) _ _)
  let gen (i : ℤ) : S.S i ⟶ S.S i ⊗ E := (ρ_ _).inv ≫ _ ◁ MonObj.one
  have scalar (j : K) (f : Chains S E X s (d' j)) :
      ∃ n : ℤ, r j ≫ prolong R f = n • 𝟙 _ := by
    obtain ⟨n,hn⟩ := (coeff S e al R h _ _).2.2.2 rfl (val j _ f)
    refine ⟨n,(cancel_mono (b (d' j)).hom).mp ?_⟩
    change val j _ f = n • gen _ at hn
    have scale : extend E (n • gen (d' j)) = n • extend E (gen (d' j)) := by
      have hs : (n • gen (d' j)) ▷ E = n • (gen (d' j) ▷ E) := (tensorRight E).map_zsmul
      rw [extend,hs,Preadditive.zsmul_comp]; rfl
    rw [move,hn,scale,Preadditive.comp_zsmul,Preadditive.zsmul_comp,Category.id_comp]
    unfold gen
    rw [RightBasis.extendGenerator,Category.comp_id]
  have proj (k : K) : ∃ q : Chains S E X s (d' k), r k ≫ prolong R q = 𝟙 _ ∧
      ∀ j, j ≠ k → r j ≫ prolong R q = 0 := by
    let g (j : K) : S.S (d' j) ⟶ S.S (d' k) ⊗ E :=
      if hj : j = k then by subst j; exact gen _ else 0
    obtain ⟨f,hf⟩ := realize w col g
    let q : Chains S E X s (d' k) := f ≫ (b (d' k)).inv
    have v (j : K) : val j _ q = g j := by
      unfold val q
      rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,hf]
    refine ⟨q,(cancel_mono (b (d' k)).hom).mp ?_,fun j ne => gone j _ q ?_⟩
    · have hk : g k = gen (d' k) := by simp [g]
      rw [move,v,hk,Category.id_comp]
      unfold gen
      rw [RightBasis.extendGenerator,Category.comp_id]
    · rw [v]; simp [g,ne]
  choose q hq ho using proj
  refine freeCoordinates S R p X s t d' r q ?_ hq (fun j k => ho k j) scalar other ?_ al
  · exact fun a ha => det t a 0 fun j => (ha j).trans (comp_zero.symm)
  · exact fun i => cons_injective S R p X s d' r det scalar other kill i t

lemma algebraicPage (h : Input P X) (he : ModPrime p E) (hc : StableComm P E R)
    (A : ExtPage p V) : AlgebraicPage A := by
  let := P.derived
  let := P.braiding
  obtain ⟨pr,S,e,he',ar,al,_,_⟩ := Cobar.algebraCore.{u} P
  let := pr
  obtain ⟨z,dual⟩ := leftDual S e he' ar al R he hc
  refine ⟨pr,S,assemble S e al he h A z dual ?_⟩
  have kill (Y : Ho.{u}) (t : ℤ) (f : Y ⟶ shiftH E S t) : p.val • f = 0 := by
    obtain ⟨a,_⟩ := dual Y t
    apply a.injective
    rw [map_nsmul,map_zero]
    ext x
    rw [AddMonoidHom.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,AddMonoidHom.zero_apply]
  intro s t
  obtain ⟨b,hb⟩ := inputBounded (bounds h)
  let Y := CobarSpec.power P E X (s+1)
  have : Finite (group (smash P E Y) t) := powersFinite R he hb (s+1) t
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  obtain ⟨a,_⟩ := dual Y t
  have : Finite (group (smash P E Y) t →+ ZMod p.val) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have : Finite (Chains S E X (s+1) t) := Finite.of_injective _ a.injective
  exact freeStep S e he' ar al R he hc kill X s t

lemma calculate [IsIso F.loc] (h : Input P X) (he : ModPrime p E)
    (V : Data D) (U : Symbols V) : Calculation p V U := by
  obtain ⟨hb,W,⟨N⟩,hv⟩ := moorePart P p X h
  obtain ⟨b,hb'⟩ := inputBounded hb
  obtain ⟨fg,deep⟩ := controlOfStep V (p := p) (by intro; exact oneStep F he) b hb'
  have fin : FiniteLayers F X := fun s j => finiteLayers he D fg j s
  obtain ⟨L,a,van,ha,_⟩ := comparisonOf V.quot W N he hb (finiteLayers he D fg)
    (denseOfDeep V U he fg deep) (cofinalOfDeep V deep)
  obtain ⟨g,hg⟩ := sameLimit L V.lim van
  let q := a ≪≫ g
  have eq (s : ℕ) : N.compare ≫ q.hom ≫ V.res s = V.quot.q s := by
    unfold q Data.res
    rw [Iso.trans_hom,Category.assoc,hg,← Category.assoc,ha,L.compatible]
  have hm := PrimeComplete.moore P p X h W N
  obtain ⟨I⟩ := Cobar.comparison V
  obtain ⟨fq,mil,sc,_⟩ := TowerLimit.convergence V.lim (.inl fin)
  obtain ⟨A⟩ := page I he fin
  refine ⟨⟨A,barPage A⟩,lowerBound I h he,fin,fq fin,mil,sc,?_,(TowerLimit.pages D).2 V U (.inl fin),
    W,N,q,hv,hm,eq⟩
  intro j
  obtain ⟨e,ee⟩ := hm j
  refine ⟨((homotopy j).mapIso q.symm).addCommGroupIsoToAddEquiv.trans e,?_⟩
  intro x
  have hx : (homotopy j).map V.lim.compare x = (homotopy j).map (N.compare ≫ q.hom) x := by
    apply (mil j _ (TowerLimit.compat V.lim j ((homotopy j).map (N.compare ≫ q.hom) x))).unique _
      (fun _ => rfl)
    intro s
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,
      V.lim.compatible,Category.assoc,eq]
  change e ((homotopy j).map q.inv ((homotopy j).map V.lim.compare x)) = _
  rw [hx,← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,
    Category.assoc,q.hom_inv_id,Category.comp_id,ee]

theorem result : PrimeAdamsSpec.result.{u} := by
  intro P p E R he hc
  refine ⟨coop R he hc,?_⟩
  intro X h
  obtain ⟨F,i,D,_⟩ := Tower.unitResolution P R X
  obtain ⟨J,A,U,m⟩ := Tower.multiplicative F
  exact ⟨F,i,D,A X D,U X D,J,calculate h he _ _,algebraicPage h he hc,fun f => m D D D f⟩

open private onSequential from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Adams

open ModOperationsSpec in
theorem model (p : Nat.Primes) :
    ∃ (P : Presentation.{u}) (E : Ho.{u}) (R : StableRing P E), ModPrime p E ∧ StableComm P E R := by
  obtain ⟨P,_,R,c,_⟩ := ModOperations.Coefficients.coefficientData.{u} p.val p.property
  let h := Linearize.spectrum (field.{u} p.val)
  let X := OrthogonalSpec.restrict (EMSpec.HSp h)
  refine ⟨P,underlying P X,R,?_,c⟩
  obtain ⟨⟨e,_⟩,hv⟩ := EM.groupsH (field.{u} p.val)
  let a (j : ℤ) := ((onSequential P j).app X).addCommGroupIsoToAddEquiv
  exact ⟨⟨(a 0).trans (e.symm.trans AddEquiv.ulift)⟩, fun j hj => by
    have := hv j hj
    exact ⟨fun x y => (a j).injective (@Subsingleton.elim _ this _ _)⟩⟩

end IndexGeometry.TOP05.PrimeAdams
