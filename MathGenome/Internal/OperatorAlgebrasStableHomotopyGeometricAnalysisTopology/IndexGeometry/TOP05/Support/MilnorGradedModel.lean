import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorGradedModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Milnor

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.MilnorGradedModel
open UniversalHomologySpec EMRepresentSpec ModOperationsSpec TheoriesSpec MilnorSpec
open OrdinarySpectrumSpec ExactSpec IndexGeometry.TOP05.Sequential OddPowerSpec
open Cohomology ProductSpec SmashSpec MilnorDetectionSpec MilnorExpansionSpec
open MilnorGradedModelSpec Milnor MilnorProduct ModOperations.Pairings
open MilnorConvolutionSpec (delta)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {p : ℕ}

theorem forgetModel {ι : Family.{0}} {A : ∀ n, Action p n} (h : realized ι p A) :
    computation ι p A := by
  obtain ⟨P,pre,spec,M,c,S,π,u,m,a,s,e,t,nat,d,hd,hev,cmp,pres,_⟩ := h
  exact ⟨P,pre,spec,M,c,S,π,u,m,a,s,e,t,nat,d,hd,hev,cmp,pres⟩

section
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {F : C} [MonObj F] {S : ℤ → C}
  [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive] [Fact p.Prime]
  {ι : Family.{0}} {A : ∀ n, Action p n} {a : Words F S p}
  (ex : Expansion ι A) (coord : CoordinatesOnWords a)
  [IsCommMonObj F] {D : CW.{0} → C} {T : WordAction p}
  (e : ∀ (n : ℕ) X, H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ F))

/-- Retain the extra information about the specific coherent join before
passing to the existential presentation. -/
theorem normalizedBasis (hd : Duality F S (field.{0} p))
    (u : S 0 ≅ 𝟙_ C) (j : Join S)
    (hs : (β_ (S 1) (S 1)).hom ▷ F = -𝟙 _)
    (ms : ∀ i l, Nonempty (S i ⊗ S l ≅ S (i+l)))
    (fin : ∀ i, Finite (StableWord p i))
    (ha : Pair.Acts ex e a (coherentJoin u j) T) (hi : WordId T) (hw : WordCons T)
    (he : ExteriorCartan T)
    (c : ℕ → ℕ → ℤ) (hn : ∀ n l, (c n l : ZMod p) ≠ 0)
    (hc : Pair.ComparesProducts e (coherentJoin u j) c)
    (hl : Pair.LiftAll e) (hu : ∀ n, Pair.LiftAt e (unit F S u) n)
    (hm : Pair.Multiplicative ex coord (coherentJoin u j))
    {ξ : ∀ k, HH F S (xiDeg p k)} {τ : ∀ k, HH F S (tauDeg p k)}
    (h0 : castGrade S (show xiDeg p 0 = 0 by simp [xiDeg]) (ξ 0) = unit F S u)
    (hξ : ∀ k, dualTo F S p a (ξ k) (tower p k))
    (hτ : p ≠ 2 → ∀ k, dualTo F S p a (τ k) (tower p k ++ [0])) :
    Normal u (coherentJoin u j) ξ τ ex coord ∧
    ∀ d, Function.Bijective (fun v : Index p d →₀ ZMod p =>
      v.sum fun l r => r.val • mon u (coherentJoin u j) ξ τ d l) := by
  have hp : p.Prime := Fact.out
  have x (k : ℕ) := Pair.dual ex coord (ξ k) (xiWord hp k) ⟨k,Or.inl rfl⟩ (hξ k)
  have y (h : p ≠ 2) (k : ℕ) := Pair.dual ex coord (τ k) (tauWord hp h k)
    ⟨k,Or.inr ⟨h,rfl⟩⟩ (hτ h k)
  have z : wordPair ex coord (unit F S u) = delta p [] :=
    (congrArg (fun v => wordPair ex coord v) h0.symm).trans
      ((Pair.movePair ex coord _ _).trans (x 0))
  have ev := Pair.evenProduct ex coord e hd u j hs ha hi he c hn hc hl hu z hm
  refine ⟨⟨z,x,y,ev,fun k i => Pair.powers ex coord ev u z (x k) i,
    Pair.composition ex coord e u j ms ha hi hw hl⟩,?_⟩
  intro d
  let : Finite (Index p d) := Finite.of_injective _ (Exponents.correspondence hp d).symm.injective
  apply Pair.basis hp a coord
  exact fun w v _ => Pair.tests ex coord hp hm u x y d w v

end

/-- The algebraic construction, stated independently of any
choice of the CW comparison. -/
def Build : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {C : Type 1} [Category.{1} C] [MonoidalCategory C]
    [SymmetricCategory C] [Preadditive C] [∀ Z : C, (tensorRight Z).Additive]
    [∀ Z : C, (tensorLeft Z).Additive] {F : C} [MonObj F] [IsCommMonObj F]
    {S : ℤ → C} {ι : Family.{0}} {A : ∀ n, Action p n} {a : Words F S p}
    (ex : Expansion ι A) (coord : CoordinatesOnWords a)
    (u : S 0 ≅ 𝟙_ C) (j : Join S)
    (ξ : ∀ k, HH F S (xiDeg p k)) (τ : ∀ k, HH F S (tauDeg p k)),
    let m := coherentJoin u j
    Duality F S (field.{0} p) →
    (∀ i l, Nonempty (S i ⊗ S l ≅ S (i+l))) →
    (∀ i : ℤ, i < 0 → Subsingleton (S i ⟶ F ⊗ F)) →
    (∀ i, Finite (StableWord p i)) →
    (β_ (S 1) (S 1)).hom ▷ F = -𝟙 _ →
    castGrade S (show xiDeg p 0 = 0 by simp [xiDeg]) (ξ 0) = unit F S u →
    Normal u m ξ τ ex coord →
    (∀ d, Function.Bijective (fun v : Index p d →₀ ZMod p =>
      v.sum fun l r => r.val • mon u m ξ τ d l)) →
    ∃ N : Model p, GeneratorLaws N ∧ Transport u m ξ τ N

open ModOperations.Coefficients ModOperations.Models CategoryTheory.Limits
open SteenrodBasisSpec EMNormalization
set_option backward.defeqAttrib.useBackward true

private theorem comparison (build : Build) [Fact p.Prime] {ι : Family.{0}}
    (rep : Represents ι) (sus : SuspensionLaw ι) (products : Products ι)
    {A : ∀ n, Action p n} (basis : SteenrodBasisSpec.Basis ι A)
    (stable : ∀ n, 0 < n → StableBasis (A n) (ι (ZMod p) n))
    (ex : Expansion ι A) (cartan : MilnorProductSpec.ProductLaw ι A)
    {T : WordAction p} (pull : PullsWords A T) (idT : WordId T) (cons : WordCons T)
    (extT : ExteriorCartan T) : realized ι p A := by
  have hp : p.Prime := Fact.out
  obtain ⟨P,add,ringF,commF,S,π,nat,tensor,zero,derived,dual,_,shift⟩ := coefficientData.{0} p hp
  let := P.derived
  let := P.braiding
  let V := field.{0} p
  let R := OrthogonalSpec.restrict (EMSpec.HSp (Linearize.spectrum V))
  let L := localizeSpectrum ⋙ P.comparison.functor
  let F := underlying P R
  let : MonObj (L.obj R) := ringF
  let : IsCommMonObj (L.obj R) := commF
  let := RightBasis.coproducts.{0}
  let : HasCoproducts.{0} Ho.{0} := fun _ =>
    Adjunction.hasColimitsOfShape_of_equivalence P.comparison.inverse
  let := RightBasis.leftAdjoints P
  let right := fun Y : Ho.{0} => RightBasis.additiveTensor (tensorRight Y)
  let adj (Y : Ho.{0}) : (tensorLeft Y).IsLeftAdjoint :=
    ((Adjunction.ofIsLeftAdjoint (tensorRight Y)).ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight Y).symm).isLeftAdjoint
  let left := fun Y : Ho.{0} => RightBasis.additiveTensor (tensorLeft Y)
  let q₀ := (ModOperations.chooseCoordinates P S tensor zero shift).some
  let j : Join S := fun i k => eqToIso (congrArg S (Nat.cast_add i k)) ≪≫ (tensor i k).some.symm
  let m := coherentJoin q₀.z j
  let f := q₀.d 0 ≪≫ (tensorLeft _).mapIso q₀.z ≪≫ ρ_ _
  let q : Coordinates L S := { q₀ with d := Align.step q₀.z j f }
  let s := fun n : ℕ => q.expand n R
  obtain ⟨e,ev,natural⟩ := spaceCoordinates P ι V rep sus (fun n : ℕ => S n ⊗ F) s
  let er := Align.oriented (S := S) (p := p) (D := imageCW P) (E := F) e
  have orientedNat (n : ℕ) (X Y : CW.{0}) (g : BasedMap X.val Y.val) (x : H Y.val V n) :
      er n X (pullH g V n x) = pushCW P X Y g ≫ er n Y x := by
    change e n X (orient n • pullH g V n x) = _ ≫ e n Y (orient n • x)
    rw [← map_zsmul,natural n X Y]
  have erNat : Pair.Natural (S := S) (p := p) (D := imageCW P) (E := F) er :=
    fun X Y g => ⟨pushCW P X Y g,fun n => orientedNat n X Y g⟩
  have lifts : Pair.LiftAll (S := S) (p := p) (D := imageCW P) (E := F) er := by
    intro i x
    obtain ⟨n,_,r,lift⟩ := liftUniversal rep P V S π nat q e ev 1 i x
    refine ⟨n,orient n • ι V n,r,?_⟩
    change Lifts (e n (classifyingSpace V n) (orient n • orient n • ι V n)) x r
    rwa [ModOperations.orient_cancel]
  have units (n : ℕ) : Pair.LiftAt er (unit F S q₀.z) n :=
    Pair.unitAt (D := imageCW P) (p := p) er rep erNat q₀.z n
      (EMHomologyRigidity.sphereCW n) (sphereImage P S q n)
  obtain ⟨c,nonzero,cross⟩ := compareProducts rep products P p F S dual (sphereImage P S q)
    (Pair.grades m q.mul) er orientedNat
  have compare : Pair.ComparesProducts (D := imageCW P) (p := p) (E := F) er m c := by
    intro X Y h
    refine ⟨(smashIso P X Y h).hom,fun n l x y z hz => ?_⟩
    simpa only [Pair.sumIso_eq] using cross n l X Y h x y z hz
  choose ops action using fun k l => ModOperations.compareDegree rep sus P V S π nat k l dual q e ev
  have act (k l : ℕ) b n (X : CW.{0}) x :
      e (l+n) X ((ops k l b).val n X.val X.property.2 x) =
        composeOp F b (e (k+n) X x) ≫ (q.mul (k+n) ((l : ℤ) - k) (l+n) (by omega)).hom ▷ F :=
    universalAction P rep V F S k l e natural
      (fun i => q.mul (k+i) ((l : ℤ) - k) (l+i) (by omega)) b _ (ops k l b).property
      (action k l b) n X x
  obtain ⟨a,ξ,τ,coord,orientation,h0,hx,hy⟩ := Align.coordinates e dual basis stable q₀.z j
    q.mul ops act (Align.calibrate q₀.z j f q.m)
  have cmp := Align.convert e orientation
  have mult : Pair.Multiplicative ex coord m :=
    cartan ex P _ S π q₀.z a s e q.mul ops _ nat tensor derived dual ev act
      (cartanTransfer rep products P p S π nat dual q e ops ev natural (fun i k b => act i k b 0))
      cmp coord m
  have acts := Pair.naturalActs (D := imageCW P) ex er rep pull erNat orientation
  have twist := SphereSwap.sphere_sign rep sus products P p S dual q
  have neg := negative_homology rep dual ops
  have fin := fun i => (basis i).1
  obtain ⟨norm,bij⟩ := normalizedBasis ex coord er dual q₀.z j twist tensor fin acts
    idT cons extT c nonzero compare lifts units mult h0 hx hy
  exact ⟨P,add,Linearize.spectrum V,ringF,commF,S,π,q₀.z,m,a,s,e,_,nat,derived,dual,ev,cmp,
    Pair.assemble (ξ := ξ) (τ := τ) ex coord er dual q₀.z j twist tensor neg fin acts
      idT cons extT c nonzero compare lifts units mult h0 hx hy,
    ex,coord,ξ,τ,norm,build ex coord q₀.z j ξ τ dual tensor neg fin twist h0 norm bij⟩

theorem reduction (construct : ThomComoduleSpec.milnorIndices → ThomComoduleSpec.atTwo → Build) :
    MilnorGradedModelSpec.realization := by
  intro indices two
  have build : Build := construct indices two
  obtain ⟨ι,norm,rep,_,sus,_,prod⟩ := EMRepresent.classification.{0}
  obtain ⟨basisTwo,basisOdd⟩ := SteenrodBasis.result ι rep sus
  obtain ⟨expandTwo,expandOdd⟩ := MilnorExpansion.result ι norm rep sus prod
  obtain ⟨cartanTwo,cartanOdd⟩ := MilnorProduct.result ι norm rep sus prod
  refine ⟨ι,norm,rep,sus,prod,fun Q => ?_,?_⟩
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h : WordCons (@sqWord Q) := sqCons Q
    exact comparison build rep sus prod (basisTwo Q)
      (fun n hn => ((UniversalHomology.calculation ι rep n hn).1 Q).2)
      (expandTwo Q) (cartanTwo Q) (pullsTwo Q) (fun _ => rfl) h
      (exteriorOfSingle (fun _ => rfl) h (sqAdd Q) (Detection.singleOfBase (Detection.baseTwo Q)))
  intro p hp odd ne P B laws beta
  let : Fact p.Prime := ⟨hp⟩
  have h : WordCons (oddWord P B ne) := oddCons P B ne
  exact comparison build rep sus prod (basisOdd p hp odd ne P B laws beta)
    (fun n hn => ((UniversalHomology.calculation ι rep n hn).2 p hp odd P B laws beta).2)
    (expandOdd p hp odd ne P B laws beta) (cartanOdd p hp odd ne P B laws beta)
    (pullsOdd ne laws beta) (fun _ => rfl) h
    (exteriorOfSingle (fun _ => rfl) h (fun x y W => UniversalOddIndependence.testAct_add ne x y W)
      (Detection.singleOfBase (Detection.baseOdd ne laws beta)))
open ThomComoduleSpec (encodePowers SplitIndex powersOf)
open scoped Classical
def code (x : B p) := encodePowers p x.val

theorem code_injective : Function.Injective (code (p := p)) := by
  intro x y eq
  unfold code encodePowers at eq
  split at eq
  · have h := congrArg Prod.fst eq
    apply Subtype.ext
    apply Prod.ext <;> ext i <;>
      have hi := DFunLike.congr_fun h i <;>
      simp only [Finsupp.add_apply] at hi <;>
      have hx := x.property.2.1 i <;> have hy := y.property.2.1 i <;> omega
  exact Subtype.ext eq

def combine (x y : B p) : Vec p (B p) :=
  if h : ∃ k : B p, code k = code x + code y then
    ((-1 : ZMod p)^inversions x.val.2 y.val.2) • b p h.choose
  else 0

theorem combine_apply (x y k : B p) :
    combine x y k = if code k = code x + code y then
      (-1 : ZMod p)^inversions x.val.2 y.val.2 else 0 := by
  unfold combine
  split
  next h =>
    have e : code k = code x + code y ↔ h.choose = k := by
      conv => lhs; rhs; rw [← h.choose_spec]
      simp [code_injective.eq_iff,eq_comm]
    simp [e,b,Finsupp.single_apply]
  next h => simp [show code k ≠ code x + code y from fun e => h ⟨_,e⟩]

theorem combine_poly {x y k : B p} (hx : P x) (h : k.val = (x.val.1+y.val.1,y.val.2)) :
    combine x y = b p k := by
  have he : code k = code x + code y := by
    unfold P at hx
    unfold code encodePowers
    simp only [h,hx]
    split <;> apply Prod.ext <;> simp [hx,add_left_comm,add_comm]
  ext z
  simp only [combine_apply,← he,code_injective.eq_iff]
  unfold P at hx
  simp [inversions,hx,b,Finsupp.single_apply,eq_comm]

theorem noCarry {x y k : B p} (h : code k = code x + code y) (hk : E k) :
    E x ∧ E y ∧ k.val.2 = x.val.2 + y.val.2 := by
  unfold E at *
  have each (i : ℕ) : x.val.1 i = 0 ∧ y.val.1 i = 0 ∧ k.val.2 i = x.val.2 i + y.val.2 i := by
    unfold code encodePowers at h
    split at h
    · have e := DFunLike.congr_fun (congrArg Prod.fst h) i
      simp only [Prod.fst_add,Finsupp.add_apply,hk,Finsupp.zero_apply] at e
      have := k.property.2.1 i
      omega
    · have e := DFunLike.congr_fun (congrArg Prod.fst h) i
      have f := DFunLike.congr_fun (congrArg Prod.snd h) i
      simp only [Prod.fst_add,Prod.snd_add,Finsupp.add_apply,hk,Finsupp.zero_apply] at e f
      omega
  exact ⟨Finsupp.ext fun i => (each i).1,Finsupp.ext fun i => (each i).2.1,
    Finsupp.ext fun i => (each i).2.2⟩

theorem combine_ideal [Fact p.Prime] (k : B p) :
    ¬ E k ↔ ∃ i j, P i ∧ i ≠ one p ∧ combine i j = b p k := by
  constructor
  · intro h
    let i : B p := ⟨(k.val.1,0),k.property.1,by simp⟩
    let j : B p := ⟨(0,k.val.2),rfl,k.property.2⟩
    refine ⟨i,j,rfl,fun eq => h (congrArg (fun x : B p => x.val.1) eq),combine_poly rfl ?_⟩
    simp [i,j]
  rintro ⟨i,j,hi,ne,eq⟩ hk
  have nz : combine i j k ≠ 0 := by simp [eq,b]
  rw [combine_apply] at nz
  split at nz
  next e =>
    apply ne
    exact Subtype.ext (Prod.ext (noCarry e hk).1 hi)
  exact nz rfl

theorem combine_exterior {i j : B p} (hi : E i) (hj : E j) :
    project E (combine i j) = exteriorMul p i j := by
  ext k
  simp only [project,Finsupp.filter_apply,combine_apply]
  by_cases hk : E k
  · rw [ite_eq_left hk]
    unfold exteriorMul
    by_cases h : ∀ a, (i.val.2 + j.val.2) a ≤ 1
    · rw [dite_eq_left h]
      let l : B p := ⟨(0,i.val.2+j.val.2),rfl,h,fun e => by
        simp [i.property.2.2 e,j.property.2.2 e]⟩
      have hl : code l = code i + code j := by
        unfold E at hi hj
        unfold code encodePowers
        split <;> apply Prod.ext <;> simp [l,hi,hj]
      change _ = ((-1 : ZMod p)^inversions i.val.2 j.val.2 • b p l) k
      simp [← hl,code_injective.eq_iff,b,Finsupp.single_apply,eq_comm]
    · have hn : code k ≠ code i + code j := fun eq => h (by rw [← (noCarry eq hk).2.2]; exact k.property.2.1)
      rw [dite_eq_right h,ite_eq_right hn,Finsupp.zero_apply]
  rw [ite_eq_right hk]
  unfold exteriorMul
  split
  · simp only [Finsupp.smul_apply,b,Finsupp.single_apply]
    split
    next e => exact (hk (by rw [← e]; rfl)).elim
    simp
  rfl

theorem project_basis (q : B p → Prop) (i : B p) :
    project q (b p i) = if q i then b p i else 0 := by
  ext k
  by_cases e : i = k
  · subst k; by_cases h : q i <;> simp [project,h]
  by_cases h : q i <;> simp [project,b,h,e]

theorem project_combine (q : B p → Prop)
    (h : ∀ x y k : B p, code k = code x + code y → q k → q x ∧ q y) (i j : B p) :
    project q (combine i j) = project q (times combine (project q (b p i)) (project q (b p j))) := by
  rw [project_basis,project_basis]
  by_cases both : q i ∧ q j
  · rw [ite_eq_left both.1,ite_eq_left both.2]
    simp [times,ext,b]
  have vanish : project q (combine i j) = 0 := by
    ext k
    simp only [project,Finsupp.filter_apply,combine_apply,Finsupp.zero_apply]
    split
    next hk => exact ite_eq_right (fun e => both (h i j k e hk))
    rfl
  rw [vanish]
  by_cases hi : q i
  · have hj : ¬ q j := fun hj => both ⟨hi,hj⟩
    simp [hi,hj,times,ext,b,project,Finsupp.filter_zero]
  simp [hi,times,ext,project,Finsupp.filter_zero]

theorem noCarry0 {x y k : B p} (eq : code k = code x + code y) (hk : E0 k) :
    E0 x ∧ E0 y := by
  obtain ⟨hx,hy,add⟩ := noCarry eq hk.1
  have h (i) (ne : i ≠ slot p 0) := hk.2 i ne
  simp only [add,Finsupp.add_apply,Nat.add_eq_zero_iff] at h
  exact ⟨⟨hx,fun i hi => (h i hi).1⟩,hy,fun i hi => (h i hi).2⟩

@[simp] theorem combine_left (j : B p) : combine (one p) j = b p j :=
  combine_poly rfl (by simp [one])
@[simp] theorem combine_right (i : B p) : combine i (one p) = b p i := by
  have z : code (one p) = 0 := by simp [code,one,encodePowers]
  ext k
  simp [combine_apply,z,code_injective.eq_iff,b,Finsupp.single_apply,eq_comm,
    show inversions i.val.2 (one p).val.2 = 0 by simp [one,inversions]]

def augment (i : B p) : ZMod p := if i = one p then 1 else 0

theorem dual_primitive (j : ℕ) (x y : B p) :
    combine x y (t p j) =
      augment x * (b p y) (t p j) + (b p x) (t p j) * augment y := by
  have ht : one p ≠ t p j := by
    intro eq
    have := congrArg (fun z : B p => z.val.2 (slot p j)) eq
    simp [one,t] at this
  by_cases hx : x = one p
  · subst x; simp [b,augment,ht]
  by_cases hy : y = one p
  · subst y; simp [b,augment,ht]
  have impossible : code (t p j) ≠ code x + code y := by
    intro e
    obtain ⟨a,c,g⟩ := noCarry e (show E (t p j) from rfl)
    have v (i : ℕ) : (if slot p j = i then 1 else 0) = x.val.2 i + y.val.2 i := by
      simpa only [t,Finsupp.single_apply,Finsupp.add_apply] using DFunLike.congr_fun g i
    have w := v (slot p j)
    simp only [ite_true] at w
    by_cases h : x.val.2 (slot p j) = 0
    · apply hx
      refine Subtype.ext (Prod.ext a (Finsupp.ext fun i => ?_))
      change x.val.2 i = 0
      by_cases q : slot p j = i
      · exact q ▸ h
      have := v i
      rw [ite_eq_right q] at this
      omega
    apply hy
    refine Subtype.ext (Prod.ext c (Finsupp.ext fun i => ?_))
    change y.val.2 i = 0
    by_cases q : slot p j = i
    · subst i; omega
    have := v i
    rw [ite_eq_right q] at this
    omega
  simp [combine_apply,impossible,augment,hx,hy]

open ThomComoduleSpec (degreeSum milnorIndices)
open MilnorSpec (xiDeg tauDeg)
def weightCode (p : ℕ) (a : Exp × Exp) :=
  degreeSum (xiDeg p) a.1 + degreeSum (tauDeg p) a.2

theorem code_degree (hi : milnorIndices) (x : B p) : weightCode p (code x) = deg x := by
  obtain ⟨f,hf⟩ := hi p (deg x)
  let l := f (idx x)
  have key : (powersOf l.val.1,powersOf l.val.2) = code x := hf (idx x)
  rw [← key]
  simpa only [weightCode,degreeSum,powersOf,Multiset.toFinsupp_toMultiset,
    Multiset.map_coe,Multiset.sum_coe] using l.property.2.2.2.2

theorem combine_degree (hi : milnorIndices) (x y : B p) :
    homogeneous deg (deg x + deg y) (combine x y) := by
  intro z hz
  rw [Finsupp.mem_support_iff,combine_apply] at hz
  split at hz
  next h =>
    rw [← code_degree hi z,h,← code_degree hi x,← code_degree hi y]
    simp only [weightCode,Prod.fst_add,Prod.snd_add,degreeSum,map_add,
      Multiset.map_add,Multiset.sum_add]
    exact add_add_add_comm _ _ _ _
  exact (hz rfl).elim

theorem combine_aug (x y : B p) : combine x y (one p) = augment x * augment y := by
  by_cases hx : x = one p
  · subst x; simp [augment,b,Finsupp.single_apply]
  have ne : code (one p) ≠ code x + code y := by
    intro h
    obtain ⟨a,_,g⟩ := noCarry h (show E (one p) from rfl)
    apply hx
    refine Subtype.ext (Prod.ext a (Finsupp.ext fun i => ?_))
    have e := DFunLike.congr_fun g i
    simp only [one,Finsupp.zero_apply,Finsupp.add_apply] at e ⊢
    omega
  simp [combine_apply,ne,augment,hx]

theorem restrict_project (x : Vec p (B p)) : project E0 (project E x) = project E0 x := by
  ext k
  by_cases h : E0 k
  · simp [project,h,h.1]
  simp [project,h]

theorem square_two (k : ℕ) : combine (xi 2 k) (xi 2 k) = b 2 (polyGen 2 k) := by
  cases k with
  | zero => simp [xi,polyGen]
  | succ j =>
    have eq : code (polyGen 2 (j+1)) = code (xi 2 (j+1)) + code (xi 2 (j+1)) := by
      simp [code,encodePowers,polyGen,xi,t,slot]
    ext z
    have hn : (-1 : ZMod 2) = 1 := by decide
    simp [combine_apply,← eq,code_injective.eq_iff,hn,b,Finsupp.single_apply,eq_comm]

theorem generator_power (k : ℕ) :
    pow combine (xi p k) (if p = 2 then 2 else 1) = b p (polyGen p k) := by
  by_cases h : p = 2
  · subst p
    simp [pow,times,ext,b,square_two]
  have eq : xi p k = polyGen p k := by simp [xi,polyGen,h]
  simp [h,pow,times,ext,b,eq]
end IndexGeometry.TOP05.MilnorGradedModel

namespace IndexGeometry.TOP05.MilnorGradedModel
open MilnorGradedModelSpec
variable {p : ℕ}
open scoped Classical

private theorem ext_zero_at {I J : Type} (f : I → Vec p J) (x : Vec p I) (j : J)
    (h : ∀ i ∈ x.support, f i j = 0) : ext f x j = 0 := by
  simp only [ext,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => by simp [h i hi]

theorem kernel_times (q : B p → Prop)
    (fac : ∀ x y k : B p, code k = code x + code y → q k → q x ∧ q y)
    (x y : Tensor p (B p) (B p)) (h : project₂ q x = 0) :
    project₂ q (ttimes combine x y) = 0 := by
  ext z
  simp only [project₂,Finsupp.filter_apply,Finsupp.zero_apply]
  split
  next hz =>
    apply ext_zero_at
    intro i hi
    apply ext_zero_at
    intro j _
    rw [Finsupp.smul_apply]
    suffices e : ten (combine i.1 j.1) (combine i.2 j.2) z = 0 by rw [e,smul_zero]
    apply ext_zero_at
    intro a ha
    apply ext_zero_at
    intro c hc
    by_cases e : (a,c) = z
    · subst z
      rw [Finsupp.mem_support_iff,combine_apply] at ha hc
      have eq1 : code a = code i.1 + code j.1 := by split at ha <;> simp_all only [ne_eq,not_true_eq_false]
      have eq2 : code c = code i.2 + code j.2 := by split at hc <;> simp_all only [ne_eq,not_true_eq_false]
      have h1 := (fac _ _ _ eq1 hz.1).1
      have h2 := (fac _ _ _ eq2 hz.2).1
      have hh := DFunLike.congr_fun h i
      rw [Finsupp.mem_support_iff] at hi
      exact (hi (by simpa [project₂,h1,h2] using hh)).elim
    simp [b,e]
  rfl

theorem kernel_poly (D : B p → Tensor p (B p) (B p))
    (poly : ∀ i, P i → project₂ P (D i) = D i)
    (left : ∀ i, ext (fun z : B p × B p => augment z.1 • b p z.2) (D i) = b p i)
    (i : B p) (hi : P i) (ne : i ≠ one p) : project₂ E (D i) = 0 := by
  have h : D i (one p,one p) = 0 := by
    have e := DFunLike.congr_fun (left i) (one p)
    simp only [ext,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finsetSum_apply,
      Finsupp.smul_apply,smul_eq_mul,augment,b,Finsupp.single_apply,ne,ite_false] at e
    rw [Finset.sum_eq_single (one p,one p)] at e
    · simpa using e
    · rintro ⟨a,c⟩ _ hn
      by_cases ha : a = one p
      · subst a
        have hc : c ≠ one p := by intro hc; exact hn (by rw [hc])
        simp [hc]
      simp [ha]
    · intro hn
      simp [Finsupp.notMem_support_iff.mp hn]
  ext z
  have e := DFunLike.congr_fun (poly i hi) z
  simp only [project₂,Finsupp.filter_apply,Finsupp.zero_apply] at e ⊢
  split
  next hz =>
    split at e
    next hp =>
      have a : z.1 = one p := Subtype.ext (Prod.ext hz.1 hp.1)
      have c : z.2 = one p := Subtype.ext (Prod.ext hz.2 hp.2)
      rwa [show z = (one p,one p) from Prod.ext a c]
    exact e.symm
  rfl

theorem kernel_E [Fact p.Prime] (D : B p → Tensor p (B p) (B p))
    (poly : ∀ i, P i → project₂ P (D i) = D i)
    (left : ∀ i, ext (fun z : B p × B p => augment z.1 • b p z.2) (D i) = b p i)
    (compat : ∀ i j, ext D (combine i j) = ttimes combine (D i) (D j))
    (k : B p) (hk : ¬ E k) : project₂ E (D k) = 0 := by
  obtain ⟨i,j,hi,ne,h⟩ := (combine_ideal k).mp hk
  have e := kernel_times E (fun _ _ _ eq he =>
    ⟨(noCarry eq he).1,(noCarry eq he).2.1⟩) _ (D j) (kernel_poly D poly left i hi ne)
  rw [← compat,h] at e
  simpa [ext,b] using e

theorem split_exterior (k : B p) (he : E k) (h : ¬ E0 k) :
    ∃ (j : ℕ) (y : B p), j ≠ 0 ∧ code k = code (t p j) + code y := by
  obtain ⟨a,ne,ha⟩ : ∃ a, a ≠ slot p 0 ∧ k.val.2 a ≠ 0 := by
    by_contra! hn
    exact h ⟨he,hn⟩
  have ha1 : k.val.2 a = 1 := by have := k.property.2.1 a; omega
  obtain ⟨j,hj⟩ : ∃ j, slot p j = a := by
    by_cases hp : p = 2
    · have nz : a ≠ 0 := fun e => ha (e.symm ▸ k.property.2.2 hp)
      exact ⟨a-1,by simp [slot,hp]; omega⟩
    exact ⟨a,by simp [slot,hp]⟩
  have hsmall (i : ℕ) : (k.val.2.erase a) i ≤ 1 := by
    rw [Finsupp.erase_apply]; split
    · exact Nat.zero_le _
    exact k.property.2.1 _
  have hzero (hp : p = 2) : (k.val.2.erase a) 0 = 0 := by
    simp [Finsupp.erase_apply,k.property.2.2 hp]
  let y : B p := ⟨(0,k.val.2.erase a),rfl,hsmall,hzero⟩
  have key : k.val.2 = (t p j).val.2 + y.val.2 := by
    ext i
    by_cases eq : a = i
    · subst i; simp [t,y,hj,ha1]
    simp [t,y,hj,Ne.symm eq]
  refine ⟨j,y,fun e => ne (hj.symm.trans (congrArg (slot p) e)),?_⟩
  unfold E at he
  have ht : (t p j).val.1 = 0 := rfl
  have hy : y.val.1 = 0 := rfl
  unfold code ThomComoduleSpec.encodePowers
  split <;> apply Prod.ext <;> simp [he,ht,hy,key]

theorem project₂_nested (x : Tensor p (B p) (B p)) :
    project₂ E0 (project₂ E x) = project₂ E0 x := by
  ext z
  by_cases h : E0 z.1 ∧ E0 z.2
  · simp [project₂,h.1,h.2,h.1.1,h.2.1]
  simp only [project₂,Finsupp.filter_apply,ite_eq_right h]

theorem kernel_E0 (D : B p → Tensor p (B p) (B p))
    (ker : ∀ k, ¬ E k → project₂ E (D k) = 0)
    (prim : ∀ j, project₂ E (D (t p j)) = b p (t p j,one p) + b p (one p,t p j))
    (compat : ∀ i j, ext D (combine i j) = ttimes combine (D i) (D j))
    (k : B p) (hk : ¬ E0 k) : project₂ E0 (D k) = 0 := by
  by_cases he : E k
  · obtain ⟨j,y,ne,eq⟩ := split_exterior k he hk
    have nt : ¬ E0 (t p j) := by
      intro h
      have nj : slot p j ≠ slot p 0 := by unfold slot; split <;> omega
      have := h.2 (slot p j) nj
      simp [t] at this
    have van : project₂ E0 (D (t p j)) = 0 := by
      rw [← project₂_nested,prim]
      ext z
      simp only [project₂,Finsupp.filter_apply,Finsupp.add_apply,Finsupp.zero_apply]
      split
      next hz =>
        have n1 : (t p j,one p) ≠ z := fun e => nt (by subst z; exact hz.1)
        have n2 : (one p,t p j) ≠ z := fun e => nt (by subst z; exact hz.2)
        simp [b,n1,n2]
      rfl
    let s : ZMod p := (-1)^inversions (t p j).val.2 y.val.2
    have prod : combine (t p j) y = s • b p k := by
      ext z
      simp [combine_apply,← eq,code_injective.eq_iff,s,b,Finsupp.single_apply,eq_comm]
    have e := kernel_times E0 (fun _ _ _ => noCarry0) _ (D y) van
    rw [← compat,prod] at e
    have ss : s * s = 1 := by unfold s; rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
    have hs : project₂ E0 (s • D k) = 0 := by simpa [ext,b] using e
    ext z
    have h := DFunLike.congr_fun hs z
    simp only [project₂,Finsupp.filter_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.zero_apply] at h ⊢
    split at h
    next hz => rw [ite_eq_left hz,← one_mul (D k z),← ss,mul_assoc,h,mul_zero]
    next hz => rw [ite_eq_right hz]
  rw [← project₂_nested,ker k he]
  exact Finsupp.filter_zero _

theorem quotient_from_kernel (D : B p → Tensor p (B p) (B p)) (q : B p → Prop)
    (fac : ∀ x y k : B p, code k = code x + code y → q k → q x ∧ q y)
    (ker : ∀ k, ¬ q k → project₂ q (D k) = 0) : quotientLaw combine D q := by
  refine ⟨project_combine q fac,fun i => ?_⟩
  rw [project_basis]
  split
  · simp [ext,b]
  next hi => simp [ker i hi,ext,show project₂ q 0 = 0 from Finsupp.filter_zero _]

/-- Complete both quotient constructions from the ambient bialgebra laws,
the polynomial subcoalgebra property and the primitive generator tests. -/
def modelOfCoalgebra [Fact p.Prime] (hi : ThomComoduleSpec.milnorIndices)
    (C : MilnorGradedModelSpec.Coalgebra p (B p))
    (hd : ∀ i, C.deg i = deg i) (ha : ∀ i, C.eps i = augment i)
    (comm : ∀ i j : B p, combine i j = sign p (deg i) (deg j) • combine j i)
    (assoc : ∀ i j k : B p, ext (fun z => combine z k) (combine i j) =
      ext (combine i) (combine j k))
    (unit : C.comul (one p) = b p (one p,one p))
    (compat : ∀ i j, ext C.comul (combine i j) = ttimes combine (C.comul i) (C.comul j))
    (poly : ∀ i, P i → project₂ P (C.comul i) = C.comul i)
    (prim : ∀ j, project₂ E (C.comul (t p j)) = b p (t p j,one p) + b p (one p,t p j)) :
    Model p := by
  have left := C.left
  simp only [ha] at left
  have ker := kernel_E C.comul poly left compat
  exact {
    toCoalgebra := C
    degree := hd
    aug := ha
    mul := combine
    mul_deg := by rw [show C.deg = deg from funext hd]; exact combine_degree hi
    unit := combine_left
    comm := fun i j => by rw [hd,hd]; exact comm i j
    mul_assoc := assoc
    unital := unit
    compat := compat
    aug_mul := fun i j => by rw [ha,ha]; exact combine_aug i j
    polynomial := fun _ _ h _ _ e => combine_poly h e
    poly_sub := poly
    factor := fun i j k h hj e => combine_poly h (by unfold E at hj; rw [hj,add_zero,e])
    ideal := combine_ideal
    quotient := quotient_from_kernel _ _ (fun _ _ _ eq he =>
      ⟨(noCarry eq he).1,(noCarry eq he).2.1⟩) ker
    further := quotient_from_kernel _ _ (fun _ _ _ => noCarry0)
      (kernel_E0 C.comul ker prim compat)
    restrict := restrict_project
    exterior := fun _ _ => combine_exterior
    primitive := prim
    dual := fun j i k => by rw [ha,ha]; exact dual_primitive j i k }
end IndexGeometry.TOP05.MilnorGradedModel


namespace IndexGeometry.TOP05.MilnorGradedModel
namespace Straighten

/-- Homogeneous objects with a degree-preserving sign action.
Vanishing is a predicate because the zeros in different degrees are distinct. -/
structure Rules (G : Type*) where
  op : G → G → G
  e : G
  tw : ℕ → G → G
  van : G → Prop
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  left : ∀ x, op e x = x
  right : ∀ x, op x e = x
  zero : ∀ x, tw 0 x = x
  add : ∀ a b x, tw (a+b) x = tw a (tw b x)
  pullL : ∀ a x y, op (tw a x) y = tw a (op x y)
  pullR : ∀ a x y, op x (tw a y) = tw a (op x y)
  vanishL : ∀ x y, van x → van (op x y)
  vanishR : ∀ x y, van y → van (op x y)
  vanishTw : ∀ a x, van x → van (tw a x)

namespace Rules
variable {G : Type*} (R : Rules G)
def eval (g : ℕ → G) : List ℕ → G
  | [] => R.e
  | a :: l => R.op (g a) (eval g l)

lemma append (g : ℕ → G) (l r : List ℕ) :
    R.eval g (l ++ r) = R.op (R.eval g l) (R.eval g r) := by
  induction l with
  | nil => simp [eval,R.left]
  | cons a l ih => simp [eval,ih,R.assoc]

lemma central (g : ℕ → G) (x : G) (h : ∀ i, R.op (g i) x = R.op x (g i)) (l : List ℕ) :
    R.op (R.eval g l) x = R.op x (R.eval g l) := by
  induction l with
  | nil => simp [eval,R.left,R.right]
  | cons a l ih => rw [eval,R.assoc,ih,← R.assoc,h,R.assoc]

lemma perm (g : ℕ → G) (h : ∀ i j, R.op (g i) (g j) = R.op (g j) (g i))
    {l r : List ℕ} (e : l.Perm r) : R.eval g l = R.eval g r := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp [eval,ih]
  | swap a b l => rw [eval,eval,eval,eval,← R.assoc,h b a,R.assoc]
  | trans _ _ i j => exact i.trans j

def below (a : ℕ) (l : List ℕ) := (l.filter (· < a)).length

lemma below_zero {a : ℕ} {l : List ℕ} (h : ∀ b ∈ l, a ≤ b) : below a l = 0 := by
  simpa [below,List.filter_eq_nil_iff] using h

lemma insert (g : ℕ → G) (h : ∀ i j, R.op (g i) (g j) = R.tw 1 (R.op (g j) (g i)))
    (a : ℕ) (l : List ℕ) (hl : l.Pairwise (· ≤ ·)) :
    R.op (g a) (R.eval g l) =
      R.tw (below a l) (R.eval g (List.orderedInsert (· ≤ ·) a l)) := by
  induction l with
  | nil => simp [below,eval,R.zero]
  | cons b l ih =>
    obtain ⟨hb,hs⟩ := List.pairwise_cons.mp hl
    by_cases e : a ≤ b
    · have f := below_zero (a := a) (l := b :: l) (by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact e
        exact e.trans (hb i hi))
      rw [f,R.zero,List.orderedInsert_cons,ite_eq_left e,eval,eval,eval]
    have f : below a (b :: l) = 1 + below a l := by
      simp [below,show b < a by omega,Nat.add_comm]
    rw [f,R.add,List.orderedInsert_cons,ite_eq_right e,eval,eval,← R.assoc,h a b,
      R.pullL,R.assoc,ih hs,R.pullR]

def crosses (x y : List ℕ) := ∑ a ∈ x.toFinset, below a y

lemma sort_product (g : ℕ → G) (h : ∀ i j, R.op (g i) (g j) = R.tw 1 (R.op (g j) (g i)))
    {x y : List ℕ} (hx : x.Pairwise (· < ·)) (hy : y.Pairwise (· < ·)) :
    R.eval g (x ++ y) = R.tw (crosses x y)
      (R.eval g (List.insertionSort (· ≤ ·) (x ++ y))) := by
  induction x with
  | nil =>
    have hs := hy.imp (fun {i j} h => Nat.le_of_lt h)
    have e := (List.perm_insertionSort (· ≤ ·) y).eq_of_pairwise'
      (List.pairwise_insertionSort ..) hs
    simp [crosses,e,R.zero]
  | cons a l ih =>
    obtain ⟨ha,hs⟩ := List.pairwise_cons.mp hx
    have an : a ∉ l := fun e => lt_irrefl a (ha _ e)
    have co : crosses (a :: l) y = crosses l y + below a y := by
      simp [crosses,Finset.sum_insert,an,add_comm]
    have bl : below a (List.insertionSort (· ≤ ·) (l ++ y)) = below a y := by
      have f := ((List.perm_insertionSort (· ≤ ·) (l ++ y)).filter (fun i => decide (i < a))).length_eq
      have z := below_zero (a := a) (l := l) (fun i hi => (ha i hi).le)
      unfold below at *
      rw [f,List.filter_append,List.length_append,z,zero_add]
    rw [List.cons_append,eval,ih hs,R.pullR,R.insert g h _ _ (List.pairwise_insertionSort ..),
      bl,co,R.add,List.insertionSort_cons]

lemma duplicate (g : ℕ → G) (square : ∀ i, R.van (R.op (g i) (g i)))
    {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) (hn : ¬l.Nodup) : R.van (R.eval g l) := by
  induction l with
  | nil => simp at hn
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hs
    by_cases hd : l.Nodup
    · have hm : a ∈ l := by simpa [List.nodup_cons,hd] using hn
      cases l with
      | nil => simp at hm
      | cons b l =>
        have e : a = b := le_antisymm (ha b (by simp)) (by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact le_rfl
          exact (List.pairwise_cons.mp ht).1 _ hm)
        subst b
        rw [eval,eval,← R.assoc]
        exact R.vanishL _ _ (square a)
    rw [eval]
    exact R.vanishR _ _ (ih ht hd)
end Rules
end Straighten
end IndexGeometry.TOP05.MilnorGradedModel


namespace IndexGeometry.TOP05.MilnorGradedModel.Straighten
open MilnorGradedModelSpec MilnorSpec
open ThomComoduleSpec (powersOf encodePowers SplitIndex)
variable {p : ℕ} {G : Type*}

structure Tables (p : ℕ) where
  e : ∀ d, SplitIndex p d ≃ Index p d
  key : ∀ d x, (powersOf (e d x).val.1,powersOf (e d x).val.2) = encodePowers p x.val

namespace Tables
variable (L : Tables p)
def lists (x : B p) := L.e (deg x) (idx x)
lemma keys (x : B p) :
    (powersOf (L.lists x).val.1,powersOf (L.lists x).val.2) = code x :=
  L.key _ _

lemma powers_append (l r : List ℕ) : powersOf (l ++ r) = powersOf l + powersOf r := by
  simp only [powersOf,← Multiset.coe_add,Multiset.toFinsupp_add]

lemma perm_powers {l r : List ℕ} (h : powersOf l = powersOf r) : l.Perm r := by
  rw [← Multiset.coe_eq_coe]
  simpa [powersOf] using congrArg Finsupp.toMultiset h

lemma add_lists {x y z : B p} (h : code z = code x + code y) :
    ((L.lists x).val.1 ++ (L.lists y).val.1).Perm (L.lists z).val.1 ∧
    ((L.lists x).val.2 ++ (L.lists y).val.2).Perm (L.lists z).val.2 := by
  rw [← L.keys,← L.keys,← L.keys] at h
  constructor
  · apply perm_powers
    rw [powers_append]; exact congrArg Prod.fst h.symm
  apply perm_powers
  rw [powers_append]; exact congrArg Prod.snd h.symm

lemma invalid {x y : B p} (h : ¬ ∃ z : B p, code z = code x + code y) :
    ¬ ((L.lists x).val.2 ++ (L.lists y).val.2).Nodup := by
  intro nd
  let a := (L.lists x).val.1 ++ (L.lists y).val.1
  let c := (L.lists x).val.2 ++ (L.lists y).val.2
  let l := List.insertionSort (· ≤ ·) a
  let r := List.insertionSort (· ≤ ·) c
  have pl : l.Perm a := List.perm_insertionSort ..
  have pr : r.Perm c := List.perm_insertionSort ..
  have pos (i : ℕ) (hi : i ∈ l) : 0 < i := by
    rcases List.mem_append.mp (pl.mem_iff.mp hi) with e|e
    · exact (L.lists x).property.1 _ e
    exact (L.lists y).property.1 _ e
  have sorted : r.Pairwise (· < ·) :=
    ((List.pairwise_insertionSort (· ≤ ·) c).and
      (show r.Pairwise (· ≠ ·) from pr.nodup_iff.mpr nd)).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have at2 (hp : p = 2) : r = [] := by
    simp [r,c,(L.lists x).property.2.2.2.1 hp,(L.lists y).property.2.2.2.1 hp]
  let d := (l.map (xiDeg p)).sum + (r.map (tauDeg p)).sum
  let v : Index p d := ⟨(l,r),pos,List.pairwise_insertionSort ..,sorted,at2,rfl⟩
  let u := (L.e d).symm v
  let z : B p := ⟨u.val,u.property.1,u.property.2.1,u.property.2.2.1⟩
  apply h
  refine ⟨z,?_⟩
  have hz : (powersOf l,powersOf r) = code z := by
    have f := L.key d u
    unfold u at f
    rw [Equiv.apply_symm_apply] at f
    exact f
  rw [← hz,← L.keys x,← L.keys y]
  have kl : powersOf l = powersOf a := congrArg Multiset.toFinsupp (Multiset.coe_eq_coe.mpr pl)
  have kr : powersOf r = powersOf c := congrArg Multiset.toFinsupp (Multiset.coe_eq_coe.mpr pr)
  rw [kl,kr]
  simp only [a,c,powers_append]
  rfl

lemma crosses_eq (hp : p ≠ 2) (x y : B p) :
    Rules.crosses (L.lists x).val.2 (L.lists y).val.2 = inversions x.val.2 y.val.2 := by
  have e (z : B p) : powersOf (L.lists z).val.2 = z.val.2 := by
    simpa [code,encodePowers,hp] using congrArg Prod.snd (L.keys z)
  unfold inversions
  rw [← e x,← e y]
  simp only [powersOf,Multiset.toFinsupp_support,Rules.crosses]
  apply Finset.sum_congr rfl
  intro i _
  change _ = ((L.lists y).val.2.toFinset.filter (· < i)).card
  rw [(L.lists y).property.2.2.1.nodup.card_eq_countP,List.countP_eq_length_filter]
  rfl
end Tables

structure Generators (p : ℕ) (R : Rules G) where
  even : ℕ → G
  odd : ℕ → G
  commute : ∀ i j, R.op (even i) (even j) = R.op (even j) (even i)
  mixed : ∀ i j, R.op (odd i) (even j) = R.op (even j) (odd i)
  anti : p ≠ 2 → ∀ i j, R.op (odd i) (odd j) = R.tw 1 (R.op (odd j) (odd i))
  sq : p ≠ 2 → ∀ i, R.van (R.op (odd i) (odd i))
  trivial : p = 2 → ∀ n x, R.tw n x = x

namespace Generators
variable {R : Rules G} (g : Generators p R) (L : Tables p)

def rep (x : B p) := R.op (R.eval g.even (L.lists x).val.1) (R.eval g.odd (L.lists x).val.2)

lemma shuffle (x y : B p) :
    R.op (g.rep L x) (g.rep L y) =
      R.op (R.eval g.even ((L.lists x).val.1 ++ (L.lists y).val.1))
        (R.eval g.odd ((L.lists x).val.2 ++ (L.lists y).val.2)) := by
  have f (i : ℕ) := (R.central g.even (g.odd i) (fun j => (g.mixed i j).symm)
    (L.lists y).val.1).symm
  unfold rep
  rw [R.append,R.append,R.assoc,← R.assoc (R.eval g.odd _),R.central _ _ f,
    R.assoc,R.assoc]

lemma valid {x y z : B p} (h : code z = code x + code y) :
    R.op (g.rep L x) (g.rep L y) = R.tw (inversions x.val.2 y.val.2) (g.rep L z) := by
  obtain ⟨e,o⟩ := L.add_lists h
  rw [g.shuffle,R.perm g.even g.commute e]
  by_cases hp : p = 2
  · simp only [g.trivial hp,rep,(L.lists x).property.2.2.2.1 hp,
      (L.lists y).property.2.2.2.1 hp,(L.lists z).property.2.2.2.1 hp,List.nil_append]
  have so := ((List.perm_insertionSort (· ≤ ·) _).trans o).eq_of_pairwise'
    (List.pairwise_insertionSort ..) ((L.lists z).property.2.2.1.imp (fun {a b} h => h.le))
  rw [R.sort_product g.odd (g.anti hp) (L.lists x).property.2.2.1 (L.lists y).property.2.2.1,
    so,L.crosses_eq hp,R.pullR]
  rfl

lemma invalid {x y : B p} (h : ¬ ∃ z : B p, code z = code x + code y) :
    R.van (R.op (g.rep L x) (g.rep L y)) := by
  have nd := L.invalid h
  have hp : p ≠ 2 := fun hp => nd (by
    simp [(L.lists x).property.2.2.2.1 hp,(L.lists y).property.2.2.2.1 hp])
  rw [g.shuffle,R.sort_product g.odd (g.anti hp) (L.lists x).property.2.2.1 (L.lists y).property.2.2.1]
  apply R.vanishR
  apply R.vanishTw
  apply R.duplicate _ (g.sq hp) (List.pairwise_insertionSort ..)
  exact fun e => nd ((List.perm_insertionSort _ _).nodup_iff.mp e)
end Generators
end IndexGeometry.TOP05.MilnorGradedModel.Straighten

open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.MilnorGradedModel.Straighten
open MilnorGradedModelSpec MilnorSpec Milnor ModOperationsSpec
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]
  {F : C} [MonObj F] [IsCommMonObj F] {S : ℤ → C}
  (u : S 0 ≅ 𝟙_ C) (j : Join S) (hs : (β_ (S 1) (S 1)).hom ▷ F = -𝟙 _)

abbrev Gr (F : C) (S : ℤ → C) := Σ n, HH F S n
def pack {n : ℕ} (x : HH F S n) : Gr F S := ⟨n,x⟩
lemma pack_cast {n k : ℕ} (e : n = k) (x : HH F S n) :
    pack (castGrade S e x) = pack x := by subst k; rfl

lemma pack_inj {n : ℕ} {x y : HH F S n} (e : pack x = pack y) : x = y :=
  eq_of_heq (Sigma.mk.inj e).2

lemma mul_scale_left (m : Join S) {n k : ℕ} (x : HH F S n) (y : HH F S k) (r : ℤ) :
    mul F S m (r • x) y = r • mul F S m x y := by
  have h : (r • x) ▷ S k = r • x ▷ S k := (tensorRight _).map_zsmul
  simp only [mul_tensor,MonoidalCategory.tensorHom_def,h,Preadditive.zsmul_comp,
    Preadditive.comp_zsmul]

lemma mul_scale_right (m : Join S) {n k : ℕ} (x : HH F S n) (y : HH F S k) (r : ℤ) :
    mul F S m x (r • y) = r • mul F S m x y := by
  have h : (F ⊗ F) ◁ (r • y) = r • (F ⊗ F) ◁ y := (tensorLeft _).map_zsmul
  simp only [mul_tensor,MonoidalCategory.tensorHom_def,h,Preadditive.zsmul_comp,
    Preadditive.comp_zsmul]

def algebra (hs : (β_ (S 1) (S 1)).hom ▷ F = -𝟙 _) : Rules (Gr F S) where
  op x y := pack (mul F S (coherentJoin u j) x.2 y.2)
  e := pack (unit F S u)
  tw n x := pack (((-1 : ℤ)^n) • x.2)
  van x := x.2 = 0
  assoc := by
    rintro ⟨i,x⟩ ⟨l,y⟩ ⟨k,z⟩
    exact (pack_cast (Nat.add_assoc i l k) _).symm.trans
      (congrArg pack (Milnor.mul_assoc u j i l k x y z))
  left := by
    rintro ⟨i,x⟩
    change pack (mul F S (coherentJoin u j) (unit F S u) x) = pack x
    rw [mul_graded u j hs,zero_mul,pow_zero,one_smul,pack_cast,Milnor.mul_unit]
  right := by
    rintro ⟨i,x⟩
    exact congrArg pack (Milnor.mul_unit u j i x)
  zero := by rintro ⟨i,x⟩; simp [pack]
  add := by rintro a b ⟨i,x⟩; simp [pack,pow_add,mul_smul]
  pullL := fun _ _ _ => congrArg pack (mul_scale_left ..)
  pullR := fun _ _ _ => congrArg pack (mul_scale_right ..)
  vanishL := by
    rintro ⟨i,x⟩ ⟨k,y⟩ (h : x = 0)
    simpa [pack,h] using mul_scale_left (coherentJoin u j) x y 0
  vanishR := by
    rintro ⟨i,x⟩ ⟨k,y⟩ (h : y = 0)
    simpa [pack,h] using mul_scale_right (coherentJoin u j) x y 0
  vanishTw := by rintro n ⟨i,x⟩ (h : x = 0); simp [pack,h]

variable {p : ℕ} [Fact p.Prime] (hd : Duality F S (field.{0} p))

include hd in
lemma scale_val {n : ℕ} (x : HH F S n) (a : ℕ) :
    ((-1 : ZMod p)^a).val • x = (-1 : ℤ)^a • x := by
  let : Module (ZMod p) (HH F S n) := AddCommGroup.zmodModule (annihilated hd _)
  rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val,
    ← Int.cast_smul_eq_zsmul (ZMod p),Int.cast_pow,Int.cast_neg,Int.cast_one]

include hd in
lemma trivial_two (h : p = 2) (n : ℕ) (x : Gr F S) :
    (algebra u j hs).tw n x = x := by
  subst p
  rcases x with ⟨d,v⟩
  change pack ((-1 : ℤ)^n • v) = pack v
  rw [← scale_val hd,Pair.two_neg,one_pow,ZMod.val_one,one_smul]

include hs in
lemma swap {i k : ℕ} (x : HH F S i) (y : HH F S k) :
    (algebra u j hs).op (pack x) (pack y) =
      (algebra u j hs).tw (i*k) ((algebra u j hs).op (pack y) (pack x)) := by
  change pack (mul F S (coherentJoin u j) x y) =
    pack (((-1 : ℤ)^(i*k)) • mul F S (coherentJoin u j) y x)
  rw [mul_graded u j hs]
  generalize mul F S (coherentJoin u j) y x = v
  exact (show ∀ {a b : ℕ} (e : a = b) (v : HH F S a) (r : ℤ),
    pack (r • castGrade S e v) = pack (r • v) from by
      intro a b e v r; subst b; rfl) _ _ _

variable (ξ : ∀ k, HH F S (xiDeg p k)) (τ : ∀ k, HH F S (tauDeg p k))

include hd in
lemma even_right {i : ℕ} (x : HH F S i) (k : ℕ) :
    (algebra u j hs).op (pack x) (pack (ξ k)) =
      (algebra u j hs).op (pack (ξ k)) (pack x) := by
  rw [swap u j hs]
  by_cases h : p = 2
  · exact trivial_two u j hs hd h _ _
  have ev : Even (i * xiDeg p k) := by
    rw [xiDeg,ite_eq_right h]
    exact (even_two.mul_right _).mul_left _
  simp only [algebra,ev.neg_one_pow,one_smul,pack]

def spectrumGenerators (hs : (β_ (S 1) (S 1)).hom ▷ F = -𝟙 _)
    (hd : Duality F S (field.{0} p)) : Generators p (algebra u j hs) where
  even i := pack (ξ i)
  odd i := pack (τ i)
  commute i k := even_right u j hs hd ξ (ξ i) k
  mixed i k := even_right u j hs hd ξ (τ i) k
  anti _ i k := by
    rw [swap u j hs]
    have h := (odd_tau (Fact.out : p.Prime) i).mul (odd_tau (Fact.out : p.Prime) k)
    simp only [algebra,h.neg_one_pow,pow_one]
  sq h i := by
    have hp : p.Prime := Fact.out
    apply odd_square_zero (hp.odd_of_ne_two h) (odd_tau hp i) _ (annihilated hd _ _)
    exact mul_graded u j hs _ _ (τ i) (τ i)
  trivial := trivial_two u j hs hd

lemma eval_pack {d : ℕ → ℕ} (v : ∀ k, HH F S (d k)) (l : List ℕ) :
    (algebra u j hs).eval (fun k => pack (v k)) l =
      pack (MilnorSpec.prod F S u (coherentJoin u j) v l) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Rules.eval,ih]; rfl

lemma rep_eq (L : Tables p) (x : B p) :
    (spectrumGenerators u j ξ τ hs hd).rep L x =
      pack (mon u (coherentJoin u j) ξ τ (deg x) (L.lists x)) := by
  unfold Generators.rep mon
  rw [pack_cast]
  change (algebra u j hs).op ((algebra u j hs).eval (fun k => pack (ξ k)) _)
    ((algebra u j hs).eval (fun k => pack (τ k)) _) = _
  rw [eval_pack,eval_pack]
  rfl
end IndexGeometry.TOP05.MilnorGradedModel.Straighten

open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.MilnorGradedModel.Straighten
open MilnorGradedModelSpec MilnorSpec Milnor ModOperationsSpec
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]
  {F : C} [MonObj F] [IsCommMonObj F] {S : ℤ → C}
  (u : S 0 ≅ 𝟙_ C) (j : Join S) (hs : (β_ (S 1) (S 1)).hom ▷ F = -𝟙 _)
  {p : ℕ} [Fact p.Prime] (hd : Duality F S (field.{0} p))
  (ξ : ∀ k, HH F S (xiDeg p k)) (τ : ∀ k, HH F S (tauDeg p k))

def table (hi : ThomComoduleSpec.milnorIndices) (p : ℕ) : Tables p :=
  ⟨fun d => (hi p d).choose,fun d => (hi p d).choose_spec⟩

theorem valid_deg (hi : ThomComoduleSpec.milnorIndices) {x y z : B p}
    (h : code z = code x + code y) : deg z = deg x + deg y := by
  apply combine_degree hi x y z
  rw [Finsupp.mem_support_iff,combine_apply,ite_eq_left h]
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

lemma shift_sign {n k : ℕ} (v : HH F S n) (e : n = k) (a : ℕ) :
    pack ((-1 : ℤ)^a • castGrade S e v) = pack ((-1 : ℤ)^a • v) := by
  subst k; rfl

include hd hs in
theorem transport_mul (hi : ThomComoduleSpec.milnorIndices) (L : Tables p) (x y : B p) :
    let r := fun z : B p => mon u (coherentJoin u j) ξ τ (deg z) (L.lists z)
    mul F S (coherentJoin u j) (r x) (r y) =
      (combine x y).sum fun k s => if h : deg k = deg x + deg y then
        s.val • castGrade S h (r k) else 0 := by
  intro r
  let g := spectrumGenerators u j ξ τ hs hd
  have rep (z : B p) : g.rep L z = pack (r z) := rep_eq u j hs hd ξ τ L z
  unfold combine
  split
  next h =>
    have e := valid_deg hi h.choose_spec
    have v := g.valid L h.choose_spec
    rw [rep,rep,rep] at v
    rw [b,Finsupp.smul_single,smul_eq_mul,mul_one,
      Finsupp.sum_single_index (by simp),dite_eq_left e,scale_val hd]
    apply pack_inj
    rw [shift_sign]
    exact v
  next h =>
    have v := g.invalid L h
    rw [rep,rep] at v
    rw [Finsupp.sum_zero_index]
    exact v

theorem transport_of_comul (hi : ThomComoduleSpec.milnorIndices)
    (N : Model p) (hm : N.mul = combine)
    (bij : ∀ d, Function.Bijective (fun v : Index p d →₀ ZMod p =>
      v.sum fun l r => r.val • mon u (coherentJoin u j) ξ τ d l))
    (hD : let r := fun z : B p => mon u (coherentJoin u j) ξ τ (deg z) ((table hi p).lists z)
          ∀ i, r i ≫ coact F F =
            (N.comul i).sum fun z s => if h : deg z.1 + deg z.2 = deg i then
              s.val • pureTensor F S (coherentJoin u j) (r z.1) (r z.2) h else 0)
    (hs : (β_ (S 1) (S 1)).hom ▷ F = -𝟙 _) (hd : Duality F S (field.{0} p)) :
    Transport u (coherentJoin u j) ξ τ N := by
  refine ⟨(table hi p).e,(table hi p).key,bij,?_,hD⟩
  rw [hm]
  exact transport_mul u j hs hd ξ τ hi (table hi p)

end IndexGeometry.TOP05.MilnorGradedModel.Straighten

namespace IndexGeometry.TOP05.MilnorGradedModel
open MilnorGradedModelSpec MilnorSpec Straighten
open ThomComoduleSpec (encodePowers powersOf milnorIndices)
open scoped Classical
variable {p : ℕ}

lemma code_odd (h : p ≠ 2) (x : B p) : code x = x.val := by
  simp [code,encodePowers,h]

lemma disjoint_of_code (h : p ≠ 2) {x y z : B p} (e : code z = code x + code y) :
    z.val.2 = x.val.2 + y.val.2 ∧ Disjoint x.val.2.support y.val.2.support := by
  simp only [code_odd h] at e
  have a : z.val.2 = x.val.2 + y.val.2 := congrArg Prod.snd e
  refine ⟨a,Finset.disjoint_left.mpr ?_⟩
  intro i hx hy
  have hz := z.property.2.1 i
  rw [a,Finsupp.add_apply] at hz
  rw [Finsupp.mem_support_iff] at hx hy
  omega

lemma inv_sum (x y : Exp) (h : Disjoint x.support y.support) :
    inversions x y + inversions y x = x.support.card * y.support.card := by
  have rev : inversions y x = ∑ a ∈ x.support, (y.support.filter (a < ·)).card := by
    unfold inversions
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [rev,inversions,← Finset.sum_add_distrib]
  have e (a) (ha : a ∈ x.support) :
      (y.support.filter (· < a)).card + (y.support.filter (a < ·)).card = y.support.card := by
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    have ne : a ≠ b := by rintro rfl; exact Finset.disjoint_left.mp h ha hb
    split <;> split <;> omega
  rw [Finset.sum_congr rfl e,Finset.sum_const,smul_eq_mul]

lemma sign_degree (L : Tables p) [Fact p.Prime] (h : p ≠ 2) (x : B p) :
    (-1 : ZMod p)^deg x = (-1 : ZMod p)^x.val.2.support.card := by
  have e : powersOf (L.lists x).val.2 = x.val.2 :=
    congrArg Prod.snd ((L.keys x).trans (code_odd h x))
  have card : x.val.2.support.card = (L.lists x).val.2.length := by
    rw [← e,ThomComoduleSpec.powersOf,Multiset.toFinsupp_support]
    exact List.toFinset_card_of_nodup (L.lists x).property.2.2.1.nodup
  have ev (l : List ℕ) : (-1 : ZMod p)^(l.map (xiDeg p)).sum = 1 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have he : Even (xiDeg p i) := by rw [xiDeg,ite_eq_right h]; exact even_two.mul_right _
      rw [List.map_cons,List.sum_cons,pow_add,ih,he.neg_one_pow,one_mul]
  have od (l : List ℕ) : (-1 : ZMod p)^(l.map (tauDeg p)).sum = (-1 : ZMod p)^l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,pow_add,ih,(Milnor.odd_tau (Fact.out : p.Prime) i).neg_one_pow,
        List.length_cons,pow_succ,mul_comm]
  rw [card]
  exact (congrArg (fun n => (-1 : ZMod p)^n) (L.lists x).property.2.2.2.2.symm).trans
    (by rw [pow_add,ev,one_mul,od])

theorem combine_comm [Fact p.Prime] (hi : milnorIndices) (x y : B p) :
    combine x y = sign p (deg x) (deg y) • combine y x := by
  ext z
  rw [Finsupp.smul_apply,smul_eq_mul,combine_apply,combine_apply,add_comm (code y)]
  split
  next e =>
    unfold sign
    by_cases h : p = 2
    · subst p; simp
    have d := (disjoint_of_code h e).2
    rw [pow_mul,sign_degree (table hi p) h x,← pow_mul,mul_comm _ (deg y),pow_mul,
      sign_degree (table hi p) h y,← pow_mul,mul_comm y.val.2.support.card,
      ← inv_sum _ _ d,pow_add,mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]
  simp

lemma partial_code (L : Tables p) {x y z w : B p}
    (e : code w = code x + code y + code z) : ∃ a : B p, code a = code x + code y := by
  by_cases hp : p = 2
  · by_contra h
    exact L.invalid h (by simp [(L.lists x).property.2.2.2.1 hp,(L.lists y).property.2.2.2.1 hp])
  simp only [code_odd hp] at e ⊢
  refine ⟨⟨x.val+y.val,?_,?_,fun he => (hp he).elim⟩,rfl⟩
  · simp [x.property.1,y.property.1]
  intro i
  have m := w.property.2.1 i
  rw [e,Prod.snd_add,Finsupp.add_apply] at m
  omega

lemma cocycle {x y z a b : B p} (ha : code a = code x + code y)
    (hb : code b = code y + code z) :
    (-1 : ZMod p)^inversions x.val.2 y.val.2 * (-1 : ZMod p)^inversions a.val.2 z.val.2 =
    (-1 : ZMod p)^inversions y.val.2 z.val.2 * (-1 : ZMod p)^inversions x.val.2 b.val.2 := by
  by_cases h : p = 2
  · subst p; simp
  obtain ⟨ea,da⟩ := disjoint_of_code h ha
  obtain ⟨eb,db⟩ := disjoint_of_code h hb
  have la : inversions a.val.2 z.val.2 = inversions x.val.2 z.val.2 + inversions y.val.2 z.val.2 := by
    simp only [inversions,ea,Finsupp.support_add_eq da,Finset.sum_union da]
  have rb : inversions x.val.2 b.val.2 = inversions x.val.2 y.val.2 + inversions x.val.2 z.val.2 := by
    simp only [inversions,eb,Finsupp.support_add_eq db,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.filter_union,Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) db)]
  rw [← pow_add,← pow_add,la,rb]
  congr 1
  omega

lemma combine_exact {x y z : B p} (h : code z = code x + code y) :
    combine x y = ((-1 : ZMod p)^inversions x.val.2 y.val.2) • b p z := by
  ext k
  simp [combine_apply,← h,code_injective.eq_iff,b,Finsupp.single_apply,eq_comm]

theorem combine_assoc (hi : milnorIndices) (x y z : B p) :
    ext (fun a => combine a z) (combine x y) = ext (combine x) (combine y z) := by
  ext w
  by_cases valid : code w = code x + code y + code z
  · obtain ⟨a,ha⟩ := partial_code (table hi p) valid
    obtain ⟨c,hc⟩ := partial_code (table hi p)
      (show code w = code y + code z + code x by rw [valid]; ac_rfl)
    rw [combine_exact ha,combine_exact hc]
    simp only [ext,b,map_smul,Finsupp.linearCombination_single,one_smul,Finsupp.smul_apply,
      smul_eq_mul,combine_apply,ha,hc,← add_assoc,ite_eq_left valid]
    exact cocycle ha hc
  have left : ext (fun a => combine a z) (combine x y) w = 0 := by
    rw [combine.eq_def x y]
    split
    next h =>
      have hn : code w ≠ code h.choose + code z := by rwa [h.choose_spec]
      simp only [ext,b,map_smul,Finsupp.linearCombination_single,one_smul,Finsupp.smul_apply,combine_apply,ite_eq_right hn,smul_zero]
    simp [ext]
  rw [left]
  rw [combine.eq_def y z]
  split
  next h =>
    have hn : code w ≠ code x + code h.choose := by rwa [h.choose_spec,← add_assoc]
    simp only [ext,b,map_smul,Finsupp.linearCombination_single,one_smul,Finsupp.smul_apply,combine_apply,ite_eq_right hn,smul_zero]
  simp [ext]
end IndexGeometry.TOP05.MilnorGradedModel

namespace IndexGeometry.TOP05.MilnorGradedModel
open MilnorGradedModelSpec
open scoped Classical
variable {p : ℕ} {I J : Type}

def SupportedOn (q : I → Prop) (x : Vec p I) := ∀ i ∈ x.support, q i

namespace SupportedOn
variable {q : I → Prop}
theorem basis {i : I} (h : q i) : SupportedOn q (b p i) := by
  intro k hk
  have := Finsupp.support_single_subset hk
  rw [Finset.mem_singleton] at this
  exact this.symm ▸ h

theorem scale {x : Vec p I} (s : ZMod p) (h : SupportedOn q x) : SupportedOn q (s • x) :=
  fun i hi => h i (Finsupp.support_smul hi)

theorem total {ι : Type} {f : ι → Vec p I} (s : Finset ι) (h : ∀ a ∈ s, SupportedOn q (f a)) :
    SupportedOn q (∑ a ∈ s, f a) := by
  intro i hi
  rw [Finsupp.mem_support_iff,Finsupp.finsetSum_apply] at hi
  by_contra hn
  exact hi (Finset.sum_eq_zero fun a ha =>
    Finsupp.notMem_support_iff.mp (fun hm => hn (h a ha i hm)))

theorem extend {x : Vec p J} {f : J → Vec p I} (h : ∀ a ∈ x.support, SupportedOn q (f a)) :
    SupportedOn q (ext f x) :=
  total x.support (f := fun a => x a • f a) fun a ha => scale _ (h a ha)

theorem tensor {r : J → Prop} {x : Vec p I} {y : Vec p J}
    (hx : SupportedOn q x) (hy : SupportedOn r y) :
    SupportedOn (fun z : I × J => q z.1 ∧ r z.2) (ten x y) :=
  extend fun i hi => extend fun j hj => basis ⟨hx i hi,hy j hj⟩

theorem fixed {q : B p → Prop} {x : Tensor p (B p) (B p)}
    (h : SupportedOn (fun z => q z.1 ∧ q z.2) x) : project₂ q x = x := by
  ext z
  simp only [project₂,Finsupp.filter_apply]
  split
  · rfl
  next he => exact (Finsupp.notMem_support_iff.mp (fun hz => he (h z hz))).symm
end SupportedOn

abbrev PolyT (p : ℕ) (z : B p × B p) := P z.1 ∧ P z.2

lemma combine_on_poly {x y : B p} (hx : P x) (hy : P y) :
    SupportedOn P (combine x y) := by
  let z : B p := ⟨(x.val.1 + y.val.1,y.val.2),by simp [x.property.1,y.property.1],y.property.2⟩
  rw [combine_poly (k := z) hx rfl]
  exact SupportedOn.basis (show P z from hy)

lemma tensor_on_poly {x y : Tensor p (B p) (B p)}
    (hx : SupportedOn (PolyT p) x) (hy : SupportedOn (PolyT p) y) :
    SupportedOn (PolyT p) (ttimes combine x y) := by
  apply SupportedOn.extend
  intro a ha
  apply SupportedOn.extend
  intro c hc
  exact SupportedOn.scale _ (SupportedOn.tensor
    (combine_on_poly (hx a ha).1 (hy c hc).1) (combine_on_poly (hx a ha).2 (hy c hc).2))

lemma poly_generator (p k : ℕ) : P (polyGen p k) := by
  unfold polyGen; split <;> rfl

def polyPower (p k n : ℕ) : B p :=
  ⟨(n • (polyGen p k).val.1,0),by simp [(polyGen p k).property.1]⟩

lemma pow_poly (p k n : ℕ) : pow combine (polyGen p k) n = b p (polyPower p k n) := by
  induction n with
  | zero =>
    rw [pow]; congr 1
    exact Subtype.ext (by simp [polyPower,one])
  | succ n ih =>
    rw [pow,ih]
    simp only [times,ext,b,Finsupp.linearCombination_single,one_smul]
    apply combine_poly (show P (polyPower p k n) from rfl)
    exact Prod.ext (succ_nsmul _ _) (poly_generator p k).symm

lemma polyPower_aug (k n : ℕ) (hn : 0 < n) : E (polyPower p k n) ↔ k = 0 := by
  by_cases h : k = 0
  · simp [E,polyPower,polyGen,h,one]
  refine ⟨fun e => ?_,fun e => (h e).elim⟩
  have m := DFunLike.congr_fun e k
  simp [polyPower,polyGen,h,hn.ne'] at m

abbrev Diag (p : ℕ) := B p → Tensor p (B p) (B p)

def polyFormula (D : Diag p) : Prop :=
  ∀ k, D (polyGen p k) = ∑ i : Fin (k+1),
    ten (pow combine (polyGen p (k-i.val)) (p^i.val)) (b p (polyGen p i.val))

def oddFormula (D : Diag p) : Prop :=
  ∀ k, D (t p k) = b p (t p k,one p) + ∑ i : Fin (k+1),
    ten (pow combine (polyGen p (k-i.val)) (p^i.val)) (b p (t p i.val))

lemma poly_induction (q : B p → Prop) (he : q (one p))
    (step : ∀ i (x y : B p), P x → q x → combine (polyGen p i) x = b p y → q y)
    (z : B p) (hz : P z) : q z := by
  suffices aux : ∀ m : Multiset ℕ, ∀ x : B p, x.val.1 = m.toFinsupp → P x → q x by
    exact aux z.val.1.toMultiset z (Finsupp.toMultiset_toFinsupp _).symm hz
  intro m
  induction m using Multiset.induction_on with
  | empty =>
    intro x hx hp
    rw [Multiset.toFinsupp_zero] at hx
    rwa [show x = one p from Subtype.ext (Prod.ext hx hp)]
  | cons i m ih =>
    intro y hy hp
    rw [← Multiset.singleton_add,Multiset.toFinsupp_add,Multiset.toFinsupp_singleton] at hy
    have h0 := y.property.1
    rw [hy,Finsupp.add_apply,Finsupp.single_apply] at h0
    have h : i ≠ 0 := by split at h0 <;> omega
    let x : B p := ⟨(m.toFinsupp,0),by simp [show m.toFinsupp 0 = 0 by split at h0 <;> omega]⟩
    apply step i x y rfl (ih x rfl rfl)
    apply combine_poly (poly_generator ..)
    exact Prod.ext (by simpa [polyGen,h,x] using hy) hp

lemma poly_closed (D : Diag p) (hD : polyFormula D)
    (unit : D (one p) = b p (one p,one p))
    (mult : ∀ i j, ext D (combine i j) = ttimes combine (D i) (D j))
    (x : B p) (hx : P x) : project₂ P (D x) = D x := by
  apply SupportedOn.fixed
  refine poly_induction (fun i => SupportedOn (PolyT p) (D i)) ?_ ?_ x hx
  · rw [unit]
    exact SupportedOn.basis ⟨rfl,rfl⟩
  intro i a c _ ih h
  have e := mult (polyGen p i) a
  rw [h] at e
  simp only [ext,b,Finsupp.linearCombination_single,one_smul] at e
  rw [e,hD]
  refine tensor_on_poly (SupportedOn.total _ ?_) ih
  intro k _
  rw [pow_poly]
  exact SupportedOn.tensor (SupportedOn.basis rfl) (SupportedOn.basis (poly_generator ..))

lemma project₂_basis (q : B p → Prop) (x y : B p) :
    project₂ q (b p (x,y)) = if q x ∧ q y then b p (x,y) else 0 := by
  ext z
  by_cases e : (x,y) = z
  · subst z; by_cases h : q x ∧ q y <;> simp [project₂,h]
  by_cases h : q x ∧ q y <;> simp [project₂,b,h,e]

lemma ten_basis (x : I) (y : J) : ten (b p x) (b p y) = b p (x,y) := by
  simp [ten,b,ext]

lemma primitive_odd [Fact p.Prime] (D : Diag p) (hD : oddFormula D) (k : ℕ) :
    project₂ E (D (t p k)) = b p (t p k,one p) + b p (one p,t p k) := by
  rw [hD,project₂,Finsupp.filter_add,Finsupp.filter_sum]
  simp only [pow_poly,ten_basis]
  change project₂ E (b p (t p k,one p)) +
    ∑ i : Fin (k+1), project₂ E (b p (polyPower p (k-i.val) (p^i.val),t p i.val)) = _
  rw [project₂_basis,ite_eq_left (show E (t p k) ∧ E (one p) from ⟨rfl,rfl⟩),
    Finset.sum_eq_single (Fin.last k)]
  · have he : polyPower p 0 (p^k) = one p := Subtype.ext (by simp [polyPower,polyGen,one])
    rw [Fin.val_last,Nat.sub_self,he,project₂_basis,ite_eq_left (show E (one p) ∧ E (t p k) from ⟨rfl,rfl⟩)]
  · intro i _ hi
    rw [project₂_basis]
    apply ite_eq_right
    intro h
    have h0 := (polyPower_aug _ _ (pow_pos (Fact.out : p.Prime).pos _)).mp h.1
    exact hi (Fin.ext (by rw [Fin.val_last]; omega))
  simp

end IndexGeometry.TOP05.MilnorGradedModel

namespace IndexGeometry.TOP05.MilnorGradedModel
open MilnorGradedModelSpec
variable {p : ℕ} {I J K L : Type}

namespace Linear

@[elab_as_elim] theorem vector_induction {motive : Vec p I → Prop} (x : Vec p I)
    (zero : motive 0) (add : ∀ a c, motive a → motive c → motive (a+c))
    (smul : ∀ (s : ZMod p) a, motive a → motive (s • a))
    (basis : ∀ i ∈ x.support, motive (b p i)) : motive x := by
  have h (s : Finset I) (hs : s ⊆ x.support) :
      motive (∑ i ∈ s, Finsupp.single i (x i)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact add _ _ (by simpa [b] using smul (x i) _ (basis i (hs (by simp))))
        (ih (Finset.Subset.trans (Finset.subset_insert i s) hs))
  have e : motive (x.sum Finsupp.single) := h x.support (Finset.Subset.refl _)
  rwa [Finsupp.sum_single] at e

lemma ext_b (f : I → Vec p J) (i : I) : ext f (b p i) = f i := by simp [ext,b]
lemma ext_zero (f : I → Vec p J) : ext f 0 = 0 := map_zero _
lemma ext_add (f : I → Vec p J) (x y : Vec p I) : ext f (x+y) = ext f x + ext f y :=
  map_add _ _ _
lemma ext_smul (f : I → Vec p J) (s : ZMod p) (x : Vec p I) : ext f (s • x) = s • ext f x :=
  map_smul _ _ _
attribute [local simp] ext_b ext_zero ext_add ext_smul

def bil (f : I → J → Vec p K) (x : Vec p I) (y : Vec p J) :=
  ext (fun i => ext (f i) y) x

lemma bil_swap (f : I → J → Vec p K) (x : Vec p I) (y : Vec p J) :
    bil f x y = ext (fun j => ext (fun i => f i j) x) y := by
  simp only [bil,ext,Finsupp.linearCombination_apply,Finsupp.sum,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma bil_b (f : I → J → Vec p K) (i : I) (j : J) : bil f (b p i) (b p j) = f i j := by
  simp [bil]
lemma bil_zeroL (f : I → J → Vec p K) (y : Vec p J) : bil f 0 y = 0 := by simp [bil]
lemma bil_zeroR (f : I → J → Vec p K) (x : Vec p I) : bil f x 0 = 0 := by rw [bil_swap,ext_zero]
lemma bil_addL (f : I → J → Vec p K) (x x' : Vec p I) (y : Vec p J) :
    bil f (x+x') y = bil f x y + bil f x' y := by simp [bil]
lemma bil_addR (f : I → J → Vec p K) (x : Vec p I) (y y' : Vec p J) :
    bil f x (y+y') = bil f x y + bil f x y' := by simp only [bil_swap,ext_add]
lemma bil_smulL (f : I → J → Vec p K) (s : ZMod p) (x : Vec p I) (y : Vec p J) :
    bil f (s • x) y = s • bil f x y := by simp [bil]
lemma bil_smulR (f : I → J → Vec p K) (s : ZMod p) (x : Vec p I) (y : Vec p J) :
    bil f x (s • y) = s • bil f x y := by simp only [bil_swap,ext_smul]
lemma ten_bil (x : Vec p I) (y : Vec p J) : ten x y = bil (fun i j => b p (i,j)) x y := rfl

end Linear

/-- Structure constants in a homogeneous basis, including the degree of each basis vector. -/
structure AlgebraTable (p : ℕ) (I : Type) where
  d : I → ℕ
  e : I
  m : I → I → Vec p I
  de : d e = 0
  graded : ∀ i j, homogeneous d (d i + d j) (m i j)
  unitL : ∀ i, m e i = b p i
  unitR : ∀ i, m i e = b p i
  assoc : ∀ i j k, ext (fun z => m z k) (m i j) = ext (m i) (m j k)
  comm : ∀ i j, m i j = sign p (d i) (d j) • m j i

open Linear
attribute [local simp] ext_b ext_zero ext_add ext_smul bil_b bil_zeroL bil_zeroR bil_addL bil_addR
  bil_smulL bil_smulR
namespace AlgebraTable
variable (A : AlgebraTable p I) (T : AlgebraTable p J)

lemma law (x y z : Vec p I) :
    bil A.m (bil A.m x y) z = bil A.m x (bil A.m y z) := by
  refine vector_induction x (by simp) (by intros; simp_all only [bil_addL])
    (by intros; simp_all only [bil_smulL]) ?_
  intro i _
  refine vector_induction y (by simp) (by intros; simp_all only [bil_addL,bil_addR])
    (by intros; simp_all only [bil_smulL,bil_smulR]) ?_
  intro j _
  refine vector_induction z (by simp) (by intros; simp_all only [bil_addR])
    (by intros; simp_all only [bil_smulR]) ?_
  intro k _
  simpa only [bil,ext_b] using A.assoc i j k

lemma left (x : Vec p I) : bil A.m (b p A.e) x = x := by
  refine vector_induction x (by simp) (by intros; simp_all only [bil_addR])
    (by intros; simp_all only [bil_smulR]) ?_
  intro i _
  rw [bil_b,A.unitL]

lemma right (x : Vec p I) : bil A.m x (b p A.e) = x := by
  refine vector_induction x (by simp) (by intros; simp_all only [bil_addL])
    (by intros; simp_all only [bil_smulL]) ?_
  intro i _
  rw [bil_b,A.unitR]

lemma swap {x y : Vec p I} {i j : ℕ} (hx : homogeneous A.d i x) (hy : homogeneous A.d j y) :
    bil A.m x y = sign p i j • bil A.m y x := by
  refine vector_induction x (by simp) ?_ ?_ ?_
  · intro a c ha hc; rw [bil_addL,bil_addR,smul_add,ha,hc]
  · intro s a ha; rw [bil_smulL,bil_smulR,ha,smul_comm]
  intro a ha
  refine vector_induction y (by simp) ?_ ?_ ?_
  · intro b c hb hc; rw [bil_addR,bil_addL,smul_add,hb,hc]
  · intro s b hb; rw [bil_smulR,bil_smulL,hb,smul_comm]
  intro c hc
  rw [bil_b,bil_b,A.comm a c,hx a ha,hy c hc]

lemma product_deg {x y : Vec p I} {i j : ℕ} (hx : homogeneous A.d i x) (hy : homogeneous A.d j y) :
    homogeneous A.d (i+j) (bil A.m x y) := by
  apply SupportedOn.extend (q := fun z => A.d z = i+j)
  intro a ha
  apply SupportedOn.extend
  intro c hc
  rw [← hx a ha,← hy c hc]
  exact A.graded _ _

def cross (i j : I × J) : Tensor p I J :=
  sign p (T.d i.2) (A.d j.1) • ten (A.m i.1 j.1) (T.m i.2 j.2)

lemma cross_pure (x : Vec p I) {y : Vec p J} {z : Vec p I} (w : Vec p J) {i j : ℕ}
    (hy : homogeneous T.d i y) (hz : homogeneous A.d j z) :
    bil (A.cross T) (ten x y) (ten z w) =
      sign p i j • ten (bil A.m x z) (bil T.m y w) := by
  simp only [ten_bil]
  refine vector_induction x (by simp) ?_ ?_ ?_
  · intro a c ha hc; simp only [bil_addL,smul_add,ha,hc]
  · intro s a ha; simp only [bil_smulL,ha]; rw [smul_comm]
  intro a _
  refine vector_induction y (by simp) ?_ ?_ ?_
  · intro d f hd hf; simp only [bil_addL,bil_addR,smul_add,hd,hf]
  · intro s d hd; simp only [bil_smulL,bil_smulR,hd]; rw [smul_comm]
  intro c hc
  refine vector_induction z (by simp) ?_ ?_ ?_
  · intro d f hd hf; simp only [bil_addL,bil_addR,smul_add,hd,hf]
  · intro s d hd; simp only [bil_smulL,bil_smulR,hd]; rw [smul_comm]
  intro d hd
  refine vector_induction w (by simp) ?_ ?_ ?_
  · intro l r hl hr; simp only [bil_addR,smul_add,hl,hr]
  · intro s l hl; simp only [bil_smulR,hl]; rw [smul_comm]
  intro l _
  simp only [bil_b,cross,hy c hc,hz d hd,ten_bil]
end AlgebraTable
end IndexGeometry.TOP05.MilnorGradedModel

namespace IndexGeometry.TOP05.MilnorGradedModel
open MilnorGradedModelSpec Linear Straighten
open scoped Classical
attribute [local simp] ext_b ext_zero ext_add ext_smul bil_b bil_zeroL bil_zeroR bil_addL bil_addR
  bil_smulL bil_smulR
variable {p : ℕ} {I J K L : Type}


lemma hom_basis (d : I → ℕ) (x : I) : homogeneous d (d x) (b p x) :=
  SupportedOn.basis (q := fun z => d z = d x) rfl

lemma hom_tensor {x : Vec p I} {y : Vec p J} {d : I → ℕ} {e : J → ℕ} {i j : ℕ}
    (h : homogeneous d i x) (k : homogeneous e j y) :
    homogeneous (fun z => d z.1 + e z.2) (i+j) (ten x y) := by
  intro z hz
  have r := SupportedOn.tensor (q := fun a => d a = i) (r := fun a => e a = j) h k z hz
  exact congrArg₂ (· + ·) r.1 r.2

lemma bil_b_left (f : I → J → Vec p K) (i : I) (y : Vec p J) :
    bil f (b p i) y = ext (f i) y := by simp [bil]
lemma bil_b_right (f : I → J → Vec p K) (x : Vec p I) (j : J) :
    bil f x (b p j) = ext (fun i => f i j) x := by simp [bil]

lemma sign_addL (p i j k : ℕ) : sign p (i+j) k = sign p i k * sign p j k := by
  rw [sign,sign,sign,add_mul,pow_add]
lemma sign_addR (p i j k : ℕ) : sign p i (j+k) = sign p i j * sign p i k := by
  rw [sign,sign,sign,mul_add,pow_add]
lemma sign_sq (p i j : ℕ) : sign p i j * sign p i j = 1 := by
  unfold sign; rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
lemma sign_symm (p i j : ℕ) : sign p i j = sign p j i := by unfold sign; rw [mul_comm]

namespace AlgebraTable
variable (A : AlgebraTable p I) (T : AlgebraTable p J)

lemma cross_assoc (i j k : I × J) :
    ext (fun z => A.cross T z k) (A.cross T i j) =
      ext (A.cross T i) (A.cross T j k) := by
  rw [← bil_b_right (A.cross T),← bil_b_left,← ten_basis k.1 k.2,← ten_basis i.1 i.2,
    cross,cross,bil_smulL,bil_smulR,
    cross_pure _ _ _ _ (T.graded _ _) (hom_basis A.d k.1),
    cross_pure _ _ _ _ (hom_basis T.d i.2) (A.graded _ _)]
  rw [bil_b_left,bil_b_left,bil_b_right,bil_b_right,A.assoc,T.assoc,smul_smul,smul_smul,
    sign_addL,sign_addR]
  congr 1
  ac_rfl

lemma cross_comm (i j : I × J) :
    A.cross T i j = sign p (A.d i.1 + T.d i.2) (A.d j.1 + T.d j.2) • A.cross T j i := by
  rw [cross,cross,A.comm j.1 i.1,T.comm j.2 i.2,ten_bil,ten_bil,bil_smulL,bil_smulR]
  simp only [smul_smul,sign_addL,sign_addR]
  congr 1
  rw [sign_symm p (A.d j.1) (A.d i.1),sign_symm p (T.d j.2) (T.d i.2),
    sign_symm p (T.d j.2) (A.d i.1)]
  generalize A.d i.1 = a
  generalize A.d j.1 = c
  generalize T.d i.2 = u
  generalize T.d j.2 = v
  symm
  calc
    _ = (sign p a c * sign p a c) * (sign p a v * sign p a v) *
        (sign p u v * sign p u v) * sign p u c := by ac_rfl
    _ = _ := by rw [sign_sq,sign_sq,sign_sq,one_mul,one_mul,one_mul]

def tensor : AlgebraTable p (I × J) where
  d z := A.d z.1 + T.d z.2
  e := (A.e,T.e)
  m := A.cross T
  de := by simp [A.de,T.de]
  graded i j := by
    unfold cross
    intro z hz
    rw [add_add_add_comm (A.d i.1)]
    exact hom_tensor (A.graded _ _) (T.graded _ _) z (Finsupp.support_smul hz)
  unitL := by rintro ⟨i,j⟩; simp [cross,T.de,sign,A.unitL,T.unitL,ten_basis]
  unitR := by rintro ⟨i,j⟩; simp [cross,A.de,sign,A.unitR,T.unitR,ten_basis]
  assoc := A.cross_assoc T
  comm := A.cross_comm T

def rules : Rules (Vec p I) where
  op := bil A.m
  e := b p A.e
  tw a x := ((-1 : ZMod p)^a) • x
  van x := x = 0
  assoc := A.law
  left := A.left
  right := A.right
  zero := by simp
  add := by simp [pow_add,mul_smul]
  pullL := fun _ _ _ => bil_smulL .. 
  pullR := fun _ _ _ => bil_smulR ..
  vanishL := by rintro x y rfl; simp
  vanishR := by rintro x y rfl; simp
  vanishTw := by rintro a x rfl; simp

def base (hi : ThomComoduleSpec.milnorIndices) (p : ℕ) [Fact p.Prime] : AlgebraTable p (B p) where
  d := deg
  e := one p
  m := combine
  de := by simp [deg,one,ThomComoduleSpec.degreeSum]
  graded := combine_degree hi
  unitL := combine_left
  unitR := combine_right
  assoc := combine_assoc hi
  comm := combine_comm hi
end AlgebraTable
end IndexGeometry.TOP05.MilnorGradedModel

namespace IndexGeometry.TOP05.MilnorGradedModel
open MilnorGradedModelSpec Linear Straighten
open scoped Classical
attribute [local simp] ext_b ext_zero ext_add ext_smul bil_b bil_zeroL bil_zeroR bil_addL bil_addR
  bil_smulL bil_smulR
variable {p : ℕ} {I J K : Type}

open MilnorSpec
open ThomComoduleSpec (powersOf encodePowers)

lemma code_xi {k : ℕ} (h : k ≠ 0) : code (xi p k) = (Finsupp.single k 1,0) := by
  by_cases hp : p = 2
  · subst p
    simp [code,xi,h,t,slot,encodePowers,Nat.sub_add_cancel (show 1 ≤ k by omega)]
  simp [code_odd hp,xi,h,hp]

lemma code_t (hp : p ≠ 2) (k : ℕ) : code (t p k) = (0,Finsupp.single k 1) := by
  simp [code_odd hp,t,slot,hp]

namespace Straighten.Tables
variable (L : Tables p)

lemma list_one : (L.lists (one p)).val = ([],[]) := by
  have h := L.keys (one p)
  simp [one,code,encodePowers] at h
  exact Prod.ext (List.perm_nil.mp (perm_powers (by simpa [powersOf,one] using h.1)))
    (List.perm_nil.mp (perm_powers (by simpa [powersOf,one] using h.2)))

lemma list_xi {k : ℕ} (hk : k ≠ 0) : (L.lists (xi p k)).val = ([k],[]) := by
  have h := (L.keys (xi p k)).trans (code_xi hk)
  exact Prod.ext (List.perm_singleton.mp (perm_powers (by
    simpa [powersOf] using congrArg Prod.fst h)))
    (List.perm_nil.mp (perm_powers (by simpa [powersOf] using congrArg Prod.snd h)))

lemma list_t (hp : p ≠ 2) (k : ℕ) : (L.lists (t p k)).val = ([],[k]) := by
  have h := (L.keys (t p k)).trans (code_t hp k)
  exact Prod.ext (List.perm_nil.mp (perm_powers (by simpa [powersOf] using congrArg Prod.fst h)))
    (List.perm_singleton.mp (perm_powers (by simpa [powersOf] using congrArg Prod.snd h)))

include L in
lemma degree_xi (k : ℕ) : deg (xi p k) = xiDeg p k := by
  by_cases h : k = 0
  · simp [xi,h,one,deg,xiDeg,ThomComoduleSpec.degreeSum]
  have e := (L.lists (xi p k)).property.2.2.2.2
  simpa [L.list_xi h] using e.symm

include L in
lemma degree_t (hp : p ≠ 2) (k : ℕ) : deg (t p k) = tauDeg p k := by
  have e := (L.lists (t p k)).property.2.2.2.2
  simpa [L.list_t hp k] using e.symm
end Straighten.Tables

namespace AlgebraTable
variable (A : AlgebraTable p I)
variable [Fact p.Prime] (f g : ℕ → Vec p I)
def extendGenerators (hf : ∀ k, homogeneous A.d (xiDeg p k) (f k))
    (hg : p ≠ 2 → ∀ k, homogeneous A.d (tauDeg p k) (g k)) : Generators p A.rules where
  even := f
  odd := g
  commute i k := by
    change bil A.m (f i) (f k) = bil A.m (f k) (f i)
    rw [A.swap (hf i) (hf k)]
    by_cases h : p = 2
    · subst p; simp [sign]
    have ev : Even (xiDeg p i) := by rw [xiDeg,ite_eq_right h]; exact even_two.mul_right _
    rw [sign,(ev.mul_right _).neg_one_pow,one_smul]
  mixed i k := by
    change bil A.m (g i) (f k) = bil A.m (f k) (g i)
    by_cases h : p = 2
    · subst p
      have hc : ∀ a c, A.m a c = A.m c a := fun a c => by
        simpa [sign] using A.comm a c
      rw [bil_swap]
      exact congrArg (fun z => ext z (f k)) (funext fun j => congrArg (fun r => ext r (g i)) (funext fun l => hc l j))
    have ev : Even (xiDeg p k) := by rw [xiDeg,ite_eq_right h]; exact even_two.mul_right _
    rw [A.swap (hg h i) (hf k),sign,(ev.mul_left _).neg_one_pow,one_smul]
  anti h i k := by
    change bil A.m (g i) (g k) = (-1 : ZMod p)^1 • bil A.m (g k) (g i)
    have hp : p.Prime := Fact.out
    rw [A.swap (hg h i) (hg h k),sign,((Milnor.odd_tau hp i).mul (Milnor.odd_tau hp k)).neg_one_pow,
      pow_one]
  sq h i := by
    have hp : p.Prime := Fact.out
    change bil A.m (g i) (g i) = 0
    apply Milnor.odd_square_zero (hp.odd_of_ne_two h) (Milnor.odd_tau hp i)
    · rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]
    rw [← Int.cast_smul_eq_zsmul (ZMod p),Int.cast_pow,Int.cast_neg,Int.cast_one]
    exact A.swap (hg h i) (hg h i)
  trivial h n x := by subst p; simp [rules]

omit [Fact p.Prime] in
lemma eval_degree (l : List ℕ) (d : ℕ → ℕ) (h : ∀ i ∈ l, homogeneous A.d (d i) (f i)) :
    homogeneous A.d (l.map d).sum (A.rules.eval f l) := by
  induction l with
  | nil =>
    simpa only [A.de,List.map_nil,List.sum_nil,rules,Rules.eval] using
      (hom_basis (p := p) A.d A.e)
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,Rules.eval]
    exact A.product_deg (h _ (by simp)) (ih fun i hi => h i (by simp [hi]))

variable (L : Tables p)
variable (hf : ∀ k, homogeneous A.d (xiDeg p k) (f k)) (hg : p ≠ 2 → ∀ k, homogeneous A.d (tauDeg p k) (g k))

lemma extension_degree (x : B p) :
    homogeneous A.d (deg x) ((A.extendGenerators f g hf hg).rep L x) := by
  have h : ∀ i ∈ (L.lists x).val.2, homogeneous A.d (tauDeg p i) (g i) := by
    intro i hi
    refine hg ?_ i
    intro e
    simp [(L.lists x).property.2.2.2.1 e] at hi
  exact (L.lists x).property.2.2.2.2 ▸
    A.product_deg (A.eval_degree f _ (xiDeg p) (fun i _ => hf i)) (A.eval_degree g _ _ h)

lemma extension_mul (x y : B p) :
    let r := (A.extendGenerators f g hf hg).rep L
    ext r (combine x y) = bil A.m (r x) (r y) := by
  intro r
  unfold combine
  split
  next h =>
    rw [ext_smul,ext_b]
    exact ((A.extendGenerators f g hf hg).valid L h.choose_spec).symm
  next h =>
    rw [ext_zero]
    exact ((A.extendGenerators f g hf hg).invalid L h).symm

lemma extension_unit :
    (A.extendGenerators f g hf hg).rep L (one p) = b p A.e := by
  rw [Generators.rep,L.list_one]
  exact A.left _

lemma extension_xi (h0 : f 0 = b p A.e) (k : ℕ) :
    (A.extendGenerators f g hf hg).rep L (xi p k) = f k := by
  by_cases hk : k = 0
  · rw [hk,h0,show xi p 0 = one p by simp [xi],extension_unit]
  rw [Generators.rep,L.list_xi hk]
  change bil A.m (bil A.m (f k) (b p A.e)) (b p A.e) = f k
  rw [A.right,A.right]

lemma extension_t (hp : p ≠ 2) (k : ℕ) :
    (A.extendGenerators f g hf hg).rep L (t p k) = g k := by
  rw [Generators.rep,L.list_t hp]
  change bil A.m (b p A.e) (bil A.m (g k) (b p A.e)) = g k
  rw [A.left,A.right]

end AlgebraTable
end IndexGeometry.TOP05.MilnorGradedModel

namespace IndexGeometry.TOP05.MilnorGradedModel
open MilnorGradedModelSpec Linear Straighten
open scoped Classical
attribute [local simp] ext_b ext_zero ext_add ext_smul bil_b bil_zeroL bil_zeroR bil_addL bil_addR
  bil_smulL bil_smulR
variable {p : ℕ} {I J K : Type}

open MilnorSpec AlgebraTable
open ThomComoduleSpec (milnorIndices)

lemma pow_degree [Fact p.Prime] (hi : milnorIndices) (x : B p) (n : ℕ) :
    homogeneous deg (n*deg x) (pow combine x n) := by
  let A := base hi p
  induction n with
  | zero =>
    rw [zero_mul,pow]
    exact A.de ▸ hom_basis A.d A.e
  | succ n ih =>
    rw [pow,Nat.succ_mul]
    exact A.product_deg ih (hom_basis deg x)

abbrev DeltaSpace (p : ℕ) := Tensor p (B p) (B p)
abbrev double (hi : milnorIndices) (p : ℕ) [Fact p.Prime] := (base hi p).tensor (base hi p)
def dx (p k : ℕ) : DeltaSpace p :=
  ∑ i : Fin (k+1), ten (pow combine (xi p (k-i.val)) (p^i.val)) (b p (xi p i.val))
def dt (p k : ℕ) : DeltaSpace p :=
  b p (t p k,one p) + ∑ i : Fin (k+1),
    ten (pow combine (polyGen p (k-i.val)) (p^i.val)) (b p (t p i.val))

lemma xi_zero (p : ℕ) : xi p 0 = one p := by simp [xi]
lemma poly_zero (p : ℕ) : polyGen p 0 = one p := by simp [polyGen]
lemma poly_odd (hp : p ≠ 2) (k : ℕ) : polyGen p k = xi p k := by simp [xi,hp,polyGen]

lemma dx_zero (p : ℕ) : dx p 0 = b p (one p,one p) := by
  simp [dx,xi_zero,pow,times,ext,b,ten]

variable [Fact p.Prime] (hi : milnorIndices)
lemma dx_degree (k : ℕ) : homogeneous (double hi p).d (xiDeg p k) (dx p k) := by
  apply SupportedOn.total (q := fun z : B p × B p => (double hi p).d z = xiDeg p k)
  intro i _
  have e := hom_tensor (pow_degree hi (xi p (k-i.val)) (p^i.val))
    (hom_basis (p := p) deg (xi p i.val))
  rw [(table hi p).degree_xi,(table hi p).degree_xi,Milnor.xi_split Fact.out] at e
  exact e

lemma dt_degree (h : p ≠ 2) (k : ℕ) : homogeneous (double hi p).d (tauDeg p k) (dt p k) := by
  unfold dt
  intro z hz
  rcases Finset.mem_union.mp (Finsupp.support_add hz) with m | m
  · have e := hom_tensor (hom_basis (p := p) deg (t p k)) (hom_basis (p := p) deg (one p))
    rw [ten_basis,(table hi p).degree_t h,show deg (one p) = 0 from (base hi p).de,add_zero] at e
    exact e z m
  · refine SupportedOn.total (q := fun z : B p × B p => (double hi p).d z = tauDeg p k)
      _ (f := fun i : Fin (k+1) =>
        ten (pow combine (polyGen p (k-i.val)) (p^i.val)) (b p (t p i.val))) ?_ z m
    intro i _
    rw [poly_odd h]
    have e := hom_tensor (pow_degree hi (xi p (k-i.val)) (p^i.val))
      (hom_basis (p := p) deg (t p i.val))
    rw [(table hi p).degree_xi,(table hi p).degree_t h,Milnor.tau_split Fact.out h] at e
    exact e

/-- Extend the Milnor coproducts multiplicatively in the graded tensor product. -/
def diagonal (hi : milnorIndices) (p : ℕ) [Fact p.Prime] : Diag p :=
  ((double hi p).extendGenerators (dx p) (dt p) (dx_degree hi) (dt_degree hi)).rep (table hi p)

lemma diagonal_degree (x : B p) : homogeneous (double hi p).d (deg x) (diagonal hi p x) :=
  (double hi p).extension_degree (dx p) (dt p) (table hi p) (dx_degree hi) (dt_degree hi) x

lemma diagonal_mul (x y : B p) :
    ext (diagonal hi p) (combine x y) =
      ttimes combine (diagonal hi p x) (diagonal hi p y) :=
  (double hi p).extension_mul (dx p) (dt p) (table hi p) (dx_degree hi) (dt_degree hi) x y

lemma diagonal_unit : diagonal hi p (one p) = b p (one p,one p) :=
  (double hi p).extension_unit (dx p) (dt p) (table hi p) (dx_degree hi) (dt_degree hi)

lemma diagonal_xi (k : ℕ) : diagonal hi p (xi p k) = dx p k :=
  (double hi p).extension_xi (dx p) (dt p) (table hi p) (dx_degree hi) (dt_degree hi) (dx_zero p) k

lemma diagonal_odd (hp : p ≠ 2) (k : ℕ) : diagonal hi p (t p k) = dt p k :=
  (double hi p).extension_t (dx p) (dt p) (table hi p) (dx_degree hi) (dt_degree hi) hp k

lemma poly_odd_formula (hp : p ≠ 2) : polyFormula (diagonal hi p) := by
  intro k
  simp only [poly_odd hp,diagonal_xi,dx]

end IndexGeometry.TOP05.MilnorGradedModel

namespace IndexGeometry.TOP05.MilnorGradedModel
open MilnorGradedModelSpec Linear Straighten
open scoped Classical
attribute [local simp] ext_b ext_zero ext_add ext_smul bil_b bil_zeroL bil_zeroR bil_addL bil_addR
  bil_smulL bil_smulR
variable {p : ℕ} {I J K : Type}

open AlgebraTable
open ThomComoduleSpec (milnorIndices)
variable (hi : milnorIndices)

include hi in
lemma power_add [Fact p.Prime] (x : B p) (n m : ℕ) :
    pow combine x (n+m) = bil combine (pow combine x n) (pow combine x m) := by
  let A := base hi p
  induction m with
  | zero => exact (A.right _).symm
  | succ m ih =>
    rw [← Nat.add_assoc,pow,ih]
    exact A.law _ _ _

include hi in
lemma poly_power_two (k n : ℕ) :
    pow combine (xi 2 k) (n+n) = pow combine (polyGen 2 k) n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+(n+1) = n+n+2 by omega,power_add hi _ (n+n) 2,ih,
      show pow combine (xi 2 k) 2 = b 2 (polyGen 2 k) from generator_power k]
    rfl

lemma bil_comm_two (A : AlgebraTable 2 I) (x y : Vec 2 I) :
    bil A.m x y = bil A.m y x := by
  have hc : ∀ a c, A.m a c = A.m c a := fun a c => by simpa [sign] using A.comm a c
  rw [bil_swap]
  exact congrArg (fun z => ext z y) (funext fun j =>
    congrArg (fun r => ext r x) (funext fun l => hc l j))

lemma square_sum_two (A : AlgebraTable 2 I) {ι : Type} (f : ι → Vec 2 I) (s : Finset ι) :
    bil A.m (∑ i ∈ s, f i) (∑ i ∈ s, f i) = ∑ i ∈ s, bil A.m (f i) (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    have hz (x : Vec 2 I) : x+x = 0 := by
      rw [← two_smul (ZMod 2),show (2 : ZMod 2) = 0 by decide,zero_smul]
    rw [Finset.sum_insert h,Finset.sum_insert h,bil_addL,bil_addR,bil_addR,ih,
      bil_comm_two A (∑ j ∈ s, f j) (f i),add_assoc,← add_assoc (bil A.m (f i) (∑ j ∈ s, f j)),
      hz,zero_add]

include hi in
lemma square_dx_term (a k n : ℕ) :
    let x := ten (pow combine (xi 2 k) n) (b 2 (xi 2 a))
    ttimes combine x x =
      ten (pow combine (polyGen 2 k) n) (b 2 (polyGen 2 a)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro x
  let A := base hi 2
  have h := A.cross_pure A (pow combine (xi 2 k) n) (b 2 (xi 2 a))
    (hom_basis (p := 2) deg (xi 2 a)) (pow_degree hi (xi 2 k) n)
  change ttimes combine x x = sign 2 _ _ •
    ten (bil combine _ _) (bil combine _ _) at h
  rw [h,← power_add hi,poly_power_two hi,bil_b,square_two]
  simp [sign]

theorem poly_formula [Fact p.Prime] : polyFormula (diagonal hi p) := by
  by_cases h : p = 2
  · subst p
    intro k
    have e := diagonal_mul hi (xi 2 k) (xi 2 k)
    rw [square_two,ext_b,diagonal_xi] at e
    rw [e]
    let f := fun i : Fin (k+1) =>
      ten (pow combine (xi 2 (k-i.val)) (2^i.val)) (b 2 (xi 2 i.val))
    change bil (double hi 2).m (∑ i, f i) (∑ i, f i) = _
    rw [square_sum_two]
    exact Finset.sum_congr rfl fun i _ => square_dx_term hi _ _ _
  exact poly_odd_formula hi h

include hi in
lemma shift_power_two (k i : ℕ) :
    pow combine (xi 2 k) (2^(i+1)) = pow combine (polyGen 2 k) (2^i) := by
  rw [pow_succ,mul_two,poly_power_two hi]

theorem odd_formula [Fact p.Prime] : oddFormula (diagonal hi p) := by
  by_cases h : p = 2
  · subst p
    intro k
    have e (a : ℕ) : t 2 a = xi 2 (a+1) := by simp [xi]
    rw [e,diagonal_xi,dx,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,Nat.sub_zero,pow_zero,xi_zero,Nat.succ_sub_succ_eq_sub,
      shift_power_two hi,← e]
    have h1 (x : B 2) : pow combine x 1 = b 2 x := by simp [pow,times,ext,b]
    rw [h1,ten_basis]
  intro k
  exact diagonal_odd hi h k

end IndexGeometry.TOP05.MilnorGradedModel

namespace IndexGeometry.TOP05.MilnorGradedModel
open MilnorGradedModelSpec Linear Straighten
open scoped Classical
attribute [local simp] ext_b ext_zero ext_add ext_smul bil_b bil_zeroL bil_zeroR bil_addL bil_addR
  bil_smulL bil_smulR
variable {p : ℕ} {I J K : Type}

open MilnorSpec AlgebraTable
open ThomComoduleSpec (milnorIndices powersOf)

lemma generated (hi : milnorIndices) (q : B p → Prop)
    (unit : q (one p)) (hx : ∀ k, q (xi p k)) (ht : p ≠ 2 → ∀ k, q (t p k))
    (hm : ∀ x y z, code z = code x + code y → q x → q y → q z) (z : B p) : q z := by
  let L := table hi p
  have build (l r : List ℕ) (pos : ∀ i ∈ l, 0 < i) (sl : l.Pairwise (· ≤ ·))
      (sr : r.Pairwise (· < ·)) (two : p = 2 → r = []) :
      ∃ x : B p, code x = (powersOf l,powersOf r) := by
    let d := (l.map (xiDeg p)).sum + (r.map (tauDeg p)).sum
    let a : Index p d := ⟨(l,r),pos,sl,sr,two,rfl⟩
    let u := (L.e d).symm a
    refine ⟨⟨u.val,u.property.1,u.property.2.1,u.property.2.2.1⟩,?_⟩
    have e := L.key d u
    unfold u at e
    rw [Equiv.apply_symm_apply] at e
    exact e.symm
  have cz : code (one p) = (powersOf [],powersOf []) := by simp [code,one,ThomComoduleSpec.encodePowers,powersOf]
  have cons (i : ℕ) (l : List ℕ) : powersOf (i :: l) = Finsupp.single i 1 + powersOf l := by
    simpa [powersOf] using Tables.powers_append [i] l
  have tail (r : List ℕ) (sr : r.Pairwise (· < ·)) (two : p = 2 → r = [])
      (x : B p) (e : code x = (powersOf [],powersOf r)) : q x := by
    induction r generalizing x with
    | nil => rwa [code_injective (e.trans cz.symm)]
    | cons i r ih =>
      have h : p ≠ 2 := fun a => List.cons_ne_nil _ _ (two a)
      have st := (List.pairwise_cons.mp sr).2
      obtain ⟨y,ey⟩ := build [] r (by simp) .nil st (fun a => (h a).elim)
      refine hm _ _ _ ?_ (ht h i) (ih st (fun a => (h a).elim) y ey)
      rw [e,code_t h,ey,cons]
      apply Prod.ext <;> simp
  have full (l r : List ℕ) (pos : ∀ i ∈ l, 0 < i) (sl : l.Pairwise (· ≤ ·))
      (sr : r.Pairwise (· < ·)) (two : p = 2 → r = []) (x : B p)
      (e : code x = (powersOf l,powersOf r)) : q x := by
    induction l generalizing x with
    | nil => exact tail r sr two x e
    | cons i l ih =>
      have st := (List.pairwise_cons.mp sl).2
      have pp : ∀ j ∈ l, 0 < j := fun j hj => pos _ (by simp [hj])
      obtain ⟨y,ey⟩ := build l r pp st sr two
      refine hm _ _ _ ?_ (hx i) (ih pp st y ey)
      rw [e,code_xi (pos i (by simp)).ne',ey,cons]
      apply Prod.ext <;> simp
  exact full _ _ (L.lists z).property.1 (L.lists z).property.2.1
    (L.lists z).property.2.2.1 (L.lists z).property.2.2.2.1 z (L.keys z).symm

lemma ext_sum {ι : Type} (f : I → Vec p J) (s : Finset ι) (x : ι → Vec p I) :
    ext f (∑ i ∈ s, x i) = ∑ i ∈ s, ext f (x i) :=
  map_sum (Finsupp.linearCombination (ZMod p) f) x s

lemma ext_identity (x : Vec p I) : ext (b p) x = x := by
  refine vector_induction x (by simp) (by intros; simp_all only [ext_add])
    (by intros; simp_all only [ext_smul]) ?_
  intro i _; simp

lemma ext_comp (g : J → Vec p K) (f : I → Vec p J) (x : Vec p I) :
    ext (fun i => ext g (f i)) x = ext g (ext f x) := by
  refine vector_induction x (by simp) (by intros; simp_all only [ext_add])
    (by intros; simp_all only [ext_smul]) ?_
  intro i _; simp

lemma ext_tensor {N : Type} (f : I → Vec p K) (g : J → Vec p N) (x : Vec p I) (y : Vec p J) :
    ext (fun z : I × J => ten (f z.1) (g z.2)) (ten x y) = ten (ext f x) (ext g y) := by
  simp only [ten_bil]
  refine vector_induction x (by simp) (by intros; simp_all only [ext_add,bil_addL])
    (by intros; simp_all only [ext_smul,bil_smulL]) ?_
  intro i _
  refine vector_induction y (by simp) (by intros; simp_all only [ext_add,bil_addR])
    (by intros; simp_all only [ext_smul,bil_smulR]) ?_
  intro j _; simp

def Preserves (A : AlgebraTable p I) (T : AlgebraTable p J) (f : I → Vec p J) :=
  ∀ i j, ext f (A.m i j) = bil T.m (f i) (f j)

namespace Preserves
variable {A : AlgebraTable p I} {T : AlgebraTable p J} {U : AlgebraTable p K}

lemma apply_mul {f : I → Vec p J} (h : Preserves A T f) (x y : Vec p I) :
    ext f (bil A.m x y) = bil T.m (ext f x) (ext f y) := by
  refine vector_induction x (by simp) (by intros; simp_all only [ext_add,bil_addL])
    (by intros; simp_all only [ext_smul,bil_smulL]) ?_
  intro i _
  refine vector_induction y (by simp) (by intros; simp_all only [ext_add,bil_addR])
    (by intros; simp_all only [ext_smul,bil_smulR]) ?_
  intro j _; simpa only [bil_b,ext_b] using h i j

lemma comp {f : I → Vec p J} {g : J → Vec p K} (hg : Preserves T U g) (hf : Preserves A T f) :
    Preserves A U (fun i => ext g (f i)) := by
  intro i j; rw [ext_comp,hf i j,hg.apply_mul]

lemma identity (A : AlgebraTable p I) : Preserves A A (b p) := by
  intro i j; rw [ext_identity,bil_b]

lemma tensor {N : Type} {V : AlgebraTable p N} {f : I → Vec p J} {g : K → Vec p N}
    (hf : Preserves A T f) (hg : Preserves U V g)
    (df : ∀ i, homogeneous T.d (A.d i) (f i)) (dg : ∀ i, homogeneous V.d (U.d i) (g i)) :
    Preserves (A.tensor U) (T.tensor V) (fun z => ten (f z.1) (g z.2)) := by
  intro i j
  change ext _ (A.cross U i j) = bil (T.cross V) _ _
  rw [cross,ext_smul,ext_tensor,hf _ _,hg _ _,cross_pure _ _ _ _ (dg _) (df _)]

lemma determined [Fact p.Prime] (hi : milnorIndices) {f g : B p → Vec p J}
    (hf : Preserves (base hi p) T f) (hg : Preserves (base hi p) T g)
    (unit : f (one p) = g (one p)) (hx : ∀ k, f (xi p k) = g (xi p k))
    (ht : p ≠ 2 → ∀ k, f (t p k) = g (t p k)) : f = g := by
  funext z
  refine generated hi (fun a => f a = g a) unit hx ht ?_ z
  intro i j k he h1 h2
  have e : ext f (combine i j) = ext g (combine i j) :=
    (hf i j).trans (by rw [h1,h2]; exact (hg i j).symm)
  rw [combine_exact he,ext_smul,ext_smul,ext_b,ext_b] at e
  exact (smul_right_injective _ (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)))) e
end Preserves

lemma diagonal_preserves [Fact p.Prime] (hi : milnorIndices) :
    Preserves (base hi p) (double hi p) (diagonal hi p) := diagonal_mul hi

end IndexGeometry.TOP05.MilnorGradedModel

namespace IndexGeometry.TOP05.MilnorGradedModel
open MilnorGradedModelSpec Linear Straighten
open scoped Classical
attribute [local simp] ext_b ext_zero ext_add ext_smul bil_b bil_zeroL bil_zeroR bil_addL bil_addR
  bil_smulL bil_smulR
variable {p : ℕ} {I J K : Type}

open AlgebraTable
open ThomComoduleSpec (milnorIndices)

def rebracket (z : (I × J) × K) := b p (z.1.1,z.1.2,z.2)

lemma rebracket_pure (x : Vec p I) (y : Vec p J) (z : Vec p K) :
    ext rebracket (ten (ten x y) z) = ten x (ten y z) := by
  simp only [ten_bil]
  refine vector_induction x (by simp) (by intros; simp_all only [ext_add,bil_addL])
    (by intros; simp_all only [ext_smul,bil_smulL]) ?_
  intro i _
  refine vector_induction y (by simp) (by intros; simp_all only [ext_add,bil_addR,bil_addL])
    (by intros; simp_all only [ext_smul,bil_smulR,bil_smulL]) ?_
  intro j _
  refine vector_induction z (by simp) (by intros; simp_all only [ext_add,bil_addR])
    (by intros; simp_all only [ext_smul,bil_smulR]) ?_
  intro k _; simp [rebracket]

lemma rebracket_mul (A : AlgebraTable p I) (T : AlgebraTable p J) (U : AlgebraTable p K) :
    Preserves ((A.tensor T).tensor U) (A.tensor (T.tensor U)) rebracket := by
  rintro ⟨⟨i,j⟩,k⟩ ⟨⟨a,c⟩,d⟩
  simp only [rebracket,bil_b,AlgebraTable.tensor,cross]
  simp only [ext_smul,ten_bil,bil_smulL,bil_smulR]
  rw [← ten_bil,← ten_bil,rebracket_pure,smul_smul,smul_smul,sign_addL,sign_addR]
  simp only [ten_bil]
  congr 1
  ac_rfl

def dropL (z : B p × B p) := augment z.1 • b p z.2
def dropR (z : B p × B p) := augment z.2 • b p z.1

lemma dropL_pure (x y : Vec p (B p)) : ext dropL (ten x y) = x (one p) • y := by
  simp only [ten_bil]
  refine vector_induction x (by simp) ?_ ?_ ?_
  · intro a c ha hc; simp only [ext_add,bil_addL,ha,hc,Finsupp.add_apply,add_smul]
  · intro s a ha; simp only [ext_smul,bil_smulL,ha,Finsupp.smul_apply,smul_eq_mul,mul_smul]
  intro i _
  refine vector_induction y (by simp) ?_ ?_ ?_
  · intro a c ha hc; simp only [ext_add,bil_addR,ha,hc,smul_add]
  · intro s a ha; simp only [ext_smul,bil_smulR,ha]; rw [smul_comm]
  intro j _
  rw [bil_b,ext_b,dropL,show b p i (one p) = augment i by simp [b,augment,Finsupp.single_apply]]

lemma dropR_pure (x y : Vec p (B p)) : ext dropR (ten x y) = y (one p) • x := by
  simp only [ten_bil]
  refine vector_induction y (by simp) ?_ ?_ ?_
  · intro a c ha hc; simp only [ext_add,bil_addR,ha,hc,Finsupp.add_apply,add_smul]
  · intro s a ha; simp only [ext_smul,bil_smulR,ha,Finsupp.smul_apply,smul_eq_mul,mul_smul]
  intro i _
  refine vector_induction x (by simp) ?_ ?_ ?_
  · intro a c ha hc; simp only [ext_add,bil_addL,ha,hc,smul_add]
  · intro s a ha; simp only [ext_smul,bil_smulL,ha]; rw [smul_comm]
  intro j _
  rw [bil_b,ext_b,dropR,show b p i (one p) = augment i by simp [b,augment,Finsupp.single_apply]]

lemma deg_one (p : ℕ) : deg (one p) = 0 := by simp [deg,one,ThomComoduleSpec.degreeSum]
variable [Fact p.Prime] (hi : milnorIndices)
lemma dropL_mul : Preserves (double hi p) (base hi p) dropL := by
  rintro ⟨a,c⟩ ⟨d,e⟩
  change ext dropL (sign p (deg c) (deg d) • ten (combine a d) (combine c e)) =
    bil combine (augment a • b p c) (augment d • b p e)
  rw [ext_smul,dropL_pure,combine_aug,bil_smulL,bil_smulR,bil_b,mul_smul]
  by_cases h : d = one p
  · simp [h,sign,deg_one]
  simp [augment,h]

lemma dropR_mul : Preserves (double hi p) (base hi p) dropR := by
  rintro ⟨a,c⟩ ⟨d,e⟩
  change ext dropR (sign p (deg c) (deg d) • ten (combine a d) (combine c e)) =
    bil combine (augment c • b p a) (augment e • b p d)
  rw [ext_smul,dropR_pure,combine_aug,bil_smulL,bil_smulR,bil_b,mul_smul]
  by_cases h : c = one p
  · simp [h,sign,deg_one]
  simp [augment,h]

lemma aug_mul (x y : Vec p (B p)) :
    bil combine x y (one p) = x (one p) * y (one p) := by
  refine vector_induction x (by simp) ?_ ?_ ?_
  · intro a c ha hc; simp [ha,hc,add_mul]
  · intro s a ha; simp [ha,mul_assoc]
  intro i _
  refine vector_induction y (by simp) ?_ ?_ ?_
  · intro a c ha hc; simp [ha,hc,mul_add]
  · intro s a ha; simp [ha,mul_left_comm]
  intro j _
  rw [bil_b,combine_aug]; simp [augment,b,Finsupp.single_apply]

lemma pow_aug (x : B p) (n : ℕ) : pow combine x n (one p) = (augment x)^n := by
  induction n with
  | zero => simp [pow,b]
  | succ n ih =>
    change bil combine (pow combine x n) (b p x) (one p) = _
    rw [aug_mul,ih,pow_succ,show b p x (one p) = augment x by simp [b,augment,Finsupp.single_apply]]

lemma pow_one_basis (x : B p) : pow combine x 1 = b p x := by simp [pow,times,ext,b]

lemma pow_unit (p n : ℕ) : pow combine (one p) n = b p (one p) := by
  induction n with
  | zero => rfl
  | succ n ih => change bil combine _ _ = _; rw [ih,bil_b,combine_left]

omit [Fact p.Prime] in
lemma xi_eq_one (k : ℕ) : xi p k = one p ↔ k = 0 := by
  refine ⟨fun e => ?_,fun h => h ▸ xi_zero _⟩
  by_contra h
  have eq := code_xi (p := p) h
  rw [e] at eq
  have m := DFunLike.congr_fun (congrArg Prod.fst eq) k
  simp [code,ThomComoduleSpec.encodePowers,one] at m

lemma t_ne_one (p k : ℕ) : t p k ≠ one p := by
  intro h
  have m := DFunLike.congr_fun (congrArg (fun x : B p => x.val.2) h) (slot p k)
  simp [t,one] at m

lemma dx_left (k : ℕ) : ext dropL (dx p k) = b p (xi p k) := by
  rw [dx,ext_sum,Finset.sum_eq_single (Fin.last k)]
  · simp [dropL_pure,pow_aug,augment,xi_eq_one]
  · intro i _ ne
    have h : k - i.val ≠ 0 := by intro e; apply ne; ext; simp; omega
    simp [dropL_pure,pow_aug,augment,xi_eq_one,h]
  simp

lemma dx_right (k : ℕ) : ext dropR (dx p k) = b p (xi p k) := by
  rw [dx,ext_sum,Finset.sum_eq_single (0 : Fin (k+1))]
  · simp [dropR_pure,xi_zero,b,pow_one_basis]
  · intro i _ h
    have hn : i.val ≠ 0 := fun e => h (Fin.ext e)
    simp [dropR_pure,b,xi_eq_one,hn]
  simp

lemma dt_left (hp : p ≠ 2) (k : ℕ) : ext dropL (dt p k) = b p (t p k) := by
  rw [dt,ext_add,ext_b,dropL,ext_sum,Finset.sum_eq_single (Fin.last k)]
  · simp [dropL_pure,poly_odd hp,pow_aug,augment,xi_eq_one,t_ne_one]
  · intro i _ ne
    have h : k - i.val ≠ 0 := by intro e; apply ne; ext; simp; omega
    simp [dropL_pure,poly_odd hp,pow_aug,augment,xi_eq_one,h]
  simp

lemma dt_right (k : ℕ) : ext dropR (dt p k) = b p (t p k) := by
  rw [dt,ext_add,ext_b,dropR,ext_sum]
  simp [dropR_pure,b,augment,t_ne_one]

lemma diagonal_left (x : B p) : ext dropL (diagonal hi p x) = b p x := by
  have e := Preserves.determined hi ((dropL_mul hi).comp (diagonal_preserves hi (p := p)))
    (Preserves.identity _) (by simp [diagonal_unit,dropL,augment])
    (fun k => by rw [diagonal_xi,dx_left])
    (fun h k => by rw [diagonal_odd hi h,dt_left h])
  exact congrFun e x

lemma diagonal_right (x : B p) : ext dropR (diagonal hi p x) = b p x := by
  have e := Preserves.determined hi ((dropR_mul hi).comp (diagonal_preserves hi (p := p)))
    (Preserves.identity _) (by simp [diagonal_unit,dropR,augment])
    (fun k => by rw [diagonal_xi,dx_right])
    (fun h k => by rw [diagonal_odd hi h,dt_right])
  exact congrFun e x
end IndexGeometry.TOP05.MilnorGradedModel

namespace IndexGeometry.TOP05.MilnorGradedModel
open MilnorGradedModelSpec Linear Straighten
open scoped Classical
attribute [local simp] ext_b ext_zero ext_add ext_smul bil_b bil_zeroL bil_zeroR bil_addL bil_addR
  bil_smulL bil_smulR
variable {p : ℕ} {I J K : Type}

open MilnorSpec AlgebraTable
open ThomComoduleSpec (milnorIndices)

namespace AlgebraTable
variable (A : AlgebraTable p I)

def vp (x : Vec p I) : ℕ → Vec p I
  | 0 => b p A.e
  | n+1 => bil A.m (vp x n) x

lemma vp_degree {i : ℕ} {x : Vec p I} (h : homogeneous A.d i x) (n : ℕ) :
    homogeneous A.d (n*i) (A.vp x n) := by
  induction n with
  | zero => rw [zero_mul,vp]; exact A.de ▸ hom_basis A.d A.e
  | succ n ih => rw [vp,Nat.succ_mul]; exact A.product_deg ih h

set_option maxHeartbeats 700000 in
lemma frob_add [Fact p.Prime] (x y : Vec p I) (h : bil A.m x y = bil A.m y x) (n : ℕ) :
    A.vp (x+y) (p^n) = A.vp x (p^n) + A.vp y (p^n) := by
  let : Semiring (Vec p I) :=
    { (inferInstance : AddCommMonoid (Vec p I)) with
      one := b p A.e
      mul := bil A.m
      one_mul := A.left
      mul_one := A.right
      mul_assoc := A.law
      mul_zero := bil_zeroR _
      zero_mul := bil_zeroL _
      left_distrib := bil_addR _
      right_distrib := bil_addL A.m
      natCast := fun k => k • b p A.e
      natCast_zero := zero_smul _ _
      natCast_succ := fun k => succ_nsmul _ _ }
  let : CharP (Vec p I) p := by
    constructor
    intro k
    change k • b p A.e = 0 ↔ p ∣ k
    rw [← Nat.cast_smul_eq_nsmul (ZMod p),← CharP.cast_eq_zero_iff (ZMod p) p]
    simp [b,Finsupp.smul_single]
  have e (v : Vec p I) (k : ℕ) : A.vp v k = v^k := by
    induction k with
    | zero => rw [pow_zero]; rfl
    | succ k ih => rw [vp,ih,pow_succ]; rfl
  rw [e,e,e]
  exact add_pow_char_pow_of_commute (x := x) (y := y) p n h

lemma frob_sum [Fact p.Prime] {ι : Type} (f : ι → Vec p I) (s : Finset ι) (d : ℕ)
    (hf : ∀ a, homogeneous A.d d (f a)) (he : p = 2 ∨ Even d) (n : ℕ) :
    A.vp (∑ a ∈ s, f a) (p^n) = ∑ a ∈ s, A.vp (f a) (p^n) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
    rw [hm,vp,bil_zeroR]
  | @insert a s ha ih =>
    have hs : homogeneous A.d d (∑ i ∈ s, f i) :=
      SupportedOn.total (q := fun z => A.d z = d) s (fun i _ => hf i)
    have sg : sign p d d = 1 := by
      rcases he with h|h
      · subst p; simp [sign]
      rw [sign,(h.mul_right d).neg_one_pow]
    have h := A.swap (hf a) hs
    rw [sg,one_smul] at h
    rw [Finset.sum_insert ha,Finset.sum_insert ha,A.frob_add _ _ h,ih]

lemma vp_ten (T : AlgebraTable p J) {x : Vec p I} {y : Vec p J} {i j : ℕ}
    (hx : homogeneous A.d i x) (hy : homogeneous T.d j y)
    (he : p = 2 ∨ Even i) (n : ℕ) :
    (A.tensor T).vp (ten x y) n = ten (A.vp x n) (T.vp y n) := by
  induction n with
  | zero => rw [vp,vp,vp,ten_basis]; rfl
  | succ n ih =>
    have sg : sign p (n*j) i = 1 := by
      rcases he with h|h
      · subst p; simp [sign]
      rw [sign,(h.mul_left _).neg_one_pow]
    rw [vp,ih,vp,vp]
    exact (cross_pure A T _ _ (T.vp_degree hy n) hx).trans (by rw [sg,one_smul])

end AlgebraTable
variable [Fact p.Prime] (hi : milnorIndices)

lemma vp_pow (x : B p) (a n : ℕ) :
    (base hi p).vp (pow combine x a) n = pow combine x (a*n) := by
  induction n with
  | zero => rw [mul_zero]; rfl
  | succ n ih => rw [vp,ih,Nat.mul_succ,power_add hi x (a*n) a]; rfl

lemma vp_basis (x : B p) (n : ℕ) :
    (base hi p).vp (b p x) n = pow combine x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [vp,ih]; rfl

lemma diagonal_power (x : B p) (n : ℕ) :
    ext (diagonal hi p) (pow combine x n) = (double hi p).vp (diagonal hi p x) n := by
  induction n with
  | zero => rw [pow,ext_b,diagonal_unit]; rfl
  | succ n ih =>
    change ext _ (bil (base hi p).m _ (b p x)) = _
    rw [(diagonal_preserves hi).apply_mul,ih,ext_b,vp]

lemma xi_even (p k : ℕ) : p = 2 ∨ Even (xiDeg p k) := by
  by_cases h : p = 2
  · exact .inl h
  rw [xiDeg,ite_eq_right h]; exact .inr (even_two.mul_right _)

lemma diagonal_frob (k n : ℕ) :
    ext (diagonal hi p) (pow combine (xi p k) (p^n)) =
      ∑ i : Fin (k+1), ten (pow combine (xi p (k-i.val)) (p^i.val * p^n))
        (pow combine (xi p i.val) (p^n)) := by
  let A := base hi p
  let f := fun i : Fin (k+1) =>
    ten (pow combine (xi p (k-i.val)) (p^i.val)) (b p (xi p i.val))
  have h (i) : homogeneous (double hi p).d (xiDeg p k) (f i) := by
    have e := hom_tensor (pow_degree hi (xi p (k-i.val)) (p^i.val))
      (hom_basis (p := p) deg (xi p i.val))
    rw [(table hi p).degree_xi,(table hi p).degree_xi,Milnor.xi_split Fact.out] at e
    exact e
  rw [diagonal_power,diagonal_xi,dx,(double hi p).frob_sum f _ _ h (xi_even p k)]
  apply Finset.sum_congr rfl
  intro i _
  have he : p = 2 ∨ Even (p^i.val * deg (xi p (k-i.val))) := by
    rw [(table hi p).degree_xi]
    exact (xi_even p _).imp_right (fun h => h.mul_left _)
  exact (A.vp_ten A (pow_degree hi _ _) (hom_basis deg _) he _).trans (by
    rw [vp_pow,vp_basis])
end IndexGeometry.TOP05.MilnorGradedModel

namespace IndexGeometry.TOP05.MilnorGradedModel
open MilnorGradedModelSpec Linear Straighten
open scoped Classical
attribute [local simp] ext_b ext_zero ext_add ext_smul bil_b bil_zeroL bil_zeroR bil_addL bil_addR
  bil_smulL bil_smulR
variable {p : ℕ} {I J K : Type}

open AlgebraTable
open ThomComoduleSpec (milnorIndices)

/-- The two ways of successively splitting a tower have the same indexing set. -/
def triangle (k : ℕ) :
    (Σ i : Fin (k+1), Fin (k-i.val+1)) ≃ (Σ i : Fin (k+1), Fin (i.val+1)) where
  toFun
    | ⟨i,j⟩ => ⟨⟨j.val+i.val,by omega⟩,⟨i.val,by simp⟩⟩
  invFun
    | ⟨i,j⟩ => ⟨⟨j.val,by omega⟩,⟨i.val-j.val,by simp; omega⟩⟩
  left_inv := by rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩; simp
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    have e : i-j+j = i := by simp at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl

lemma ten_sumL {ι : Type} (x : ι → Vec p I) (s : Finset ι) (y : Vec p J) :
    ten (∑ i ∈ s, x i) y = ∑ i ∈ s, ten (x i) y :=
  ext_sum _ _ _
lemma ten_sumR {ι : Type} (x : Vec p I) (s : Finset ι) (y : ι → Vec p J) :
    ten x (∑ i ∈ s, y i) = ∑ i ∈ s, ten x (y i) := by
  simp only [ten_bil,bil_swap,ext_sum]
lemma ten_addL (x y : Vec p I) (z : Vec p J) : ten (x+y) z = ten x z + ten y z :=
  bil_addL (fun i j => b p (i,j)) _ _ _
lemma ten_addR (x : Vec p I) (y z : Vec p J) : ten x (y+z) = ten x y + ten x z :=
  bil_addR (fun i j => b p (i,j)) _ _ _

variable [Fact p.Prime] (hi : milnorIndices)
def splitL (z : B p × B p) := ten (diagonal hi p z.1) (b p z.2)
def splitR (z : B p × B p) := ten (b p z.1) (diagonal hi p z.2)

lemma splitL_pure (x y : Vec p (B p)) :
    ext (splitL hi) (ten x y) = ten (ext (diagonal hi p) x) y := by
  unfold splitL
  rw [ext_tensor,ext_identity]
lemma splitR_pure (x y : Vec p (B p)) :
    ext (splitR hi) (ten x y) = ten x (ext (diagonal hi p) y) := by
  unfold splitR
  rw [ext_tensor,ext_identity]

def chunk (v : ℕ → B p) (k : ℕ) :=
  ∑ i : Fin (k+1), ten (pow combine (xi p (k-i.val)) (p^i.val)) (b p (v i.val))

lemma split_chunk (v : ℕ → B p) (k : ℕ) :
    ext rebracket (ext (splitL hi) (chunk v k)) =
      ∑ i : Fin (k+1), ten (pow combine (xi p (k-i.val)) (p^i.val)) (chunk v i.val) := by
  simp only [chunk,ext_sum,splitL_pure,diagonal_frob,ten_sumL,ten_sumR,rebracket_pure]
  rw [← Fintype.sum_sigma',← Fintype.sum_sigma']
  apply Fintype.sum_equiv (triangle k)
  rintro ⟨i,j⟩
  simp only [triangle,Equiv.coe_fn_mk]
  rw [Nat.add_sub_cancel,Nat.sub_sub,add_comm i.val j.val,pow_add]

lemma assoc_xi (k : ℕ) :
    ext rebracket (ext (splitL hi) (diagonal hi p (xi p k))) =
      ext (splitR hi) (diagonal hi p (xi p k)) := by
  rw [diagonal_xi]
  change ext rebracket (ext (splitL hi) (chunk (xi p) k)) = _
  rw [split_chunk]
  simp only [chunk,dx,ext_sum,splitR_pure,ext_b,diagonal_xi]

lemma delta_t_odd (h : p ≠ 2) (k : ℕ) :
    diagonal hi p (t p k) = b p (t p k,one p) + chunk (t p) k := by
  rw [diagonal_odd hi h]
  simp only [dt,poly_odd h,chunk]

lemma assoc_t (h : p ≠ 2) (k : ℕ) :
    ext rebracket (ext (splitL hi) (diagonal hi p (t p k))) =
      ext (splitR hi) (diagonal hi p (t p k)) := by
  rw [delta_t_odd hi h,ext_add,ext_add,ext_add,split_chunk,ext_b,ext_b]
  change ext rebracket (ten (diagonal hi p (t p k)) (b p (one p))) + _ =
    ten (b p (t p k)) (diagonal hi p (one p)) + _
  rw [diagonal_unit,delta_t_odd hi h,ten_addL,ext_add,← ten_basis,rebracket_pure,add_assoc]
  simp only [chunk,ext_sum,ten_sumL,rebracket_pure,splitR_pure,ext_b,delta_t_odd hi h,
    ten_addR,Finset.sum_add_distrib,ten_basis]

lemma assoc_map :
    (fun x => ext rebracket (ext (splitL hi) (diagonal hi p x))) =
      (fun x => ext (splitR hi) (diagonal hi p x)) := by
  let A := base hi p
  have dl : Preserves (double hi p) ((double hi p).tensor A) (splitL hi) :=
    (diagonal_preserves hi).tensor (.identity A) (diagonal_degree hi) (hom_basis A.d)
  have dr : Preserves (double hi p) (A.tensor (double hi p)) (splitR hi) :=
    (Preserves.identity A).tensor (diagonal_preserves hi) (hom_basis A.d) (diagonal_degree hi)
  refine Preserves.determined hi ((rebracket_mul A A A).comp (dl.comp (diagonal_preserves hi)))
    (dr.comp (diagonal_preserves hi)) ?_ (assoc_xi hi) (assoc_t hi)
  simp [diagonal_unit,splitL,splitR,ten_basis,rebracket]

lemma diagonal_assoc (x : B p) :
    ext (fun z => ext (fun w => b p (w.1,w.2,z.2)) (diagonal hi p z.1)) (diagonal hi p x) =
    ext (fun z => ten (b p z.1) (diagonal hi p z.2)) (diagonal hi p x) := by
  have e := congrFun (assoc_map hi (p := p)) x
  rw [← ext_comp] at e
  refine Eq.trans ?_ e
  apply congrArg (fun f => ext f (diagonal hi p x))
  funext z
  unfold splitL
  rw [ten_bil,bil_b_right,← ext_comp]
  simp only [ext_b,rebracket]

end IndexGeometry.TOP05.MilnorGradedModel

namespace IndexGeometry.TOP05.MilnorGradedModel
open MilnorGradedModelSpec Linear Straighten
open scoped Classical
attribute [local simp] ext_b ext_zero ext_add ext_smul bil_b bil_zeroL bil_zeroR bil_addL bil_addR
  bil_smulL bil_smulR
variable {p : ℕ} {I J K : Type}

open ThomComoduleSpec (milnorIndices)
variable (hi : milnorIndices) (p : ℕ) [Fact p.Prime]

def coalgebra : MilnorGradedModelSpec.Coalgebra p (B p) where
  deg := deg
  eps := augment
  comul := diagonal hi p
  graded := diagonal_degree hi
  eps_deg i h := ite_eq_right (fun e => h (by rw [e,deg_one]))
  left := diagonal_left hi
  right := diagonal_right hi
  assoc := diagonal_assoc hi

def model : Model p :=
  modelOfCoalgebra hi (coalgebra hi p) (fun _ => rfl) (fun _ => rfl)
    (combine_comm hi) (combine_assoc hi) (diagonal_unit hi) (diagonal_mul hi)
    (poly_closed _ (poly_formula hi) (diagonal_unit hi) (diagonal_mul hi))
    (primitive_odd _ (odd_formula hi))

theorem generator_laws : GeneratorLaws (model hi p) :=
  ⟨generator_power,diagonal_xi hi,poly_formula hi,odd_formula hi⟩

end IndexGeometry.TOP05.MilnorGradedModel

open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.MilnorGradedModel.Spectrum
open MilnorSpec Milnor ModOperationsSpec
open scoped MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]
  {F : C} [MonObj F] [IsCommMonObj F] {S : ℤ → C}
  (u : S 0 ≅ 𝟙_ C) (j : Join S) (hs : (β_ (S 1) (S 1)).hom ▷ F = -𝟙 _)


def bridge (F : C) [MonObj F] : (F ⊗ F) ⊗ F ⊗ F ⟶ F ⊗ F ⊗ F :=
  (α_ (F ⊗ F) F F).inv ≫ RightBasisSpec.extend F (𝟙 (F ⊗ F)) ▷ F ≫ (α_ F F F).hom

lemma bridge_hom : IsMonHom (bridge F) := by
  let : IsMonHom μ[F] := {
    one_hom := by rw [MonObj.tensorObj.one_def,Category.assoc,MonObj.one_mul_hom]; simp
    mul_hom := by rw [MonObj.tensorObj.mul_def,Category.assoc,MonObj.mul_mul_mul_comm] }
  unfold bridge RightBasisSpec.extend
  infer_instance

lemma coact_hom : IsMonHom (coact F F) := by
  let : IsMonHom η[F] := {
    one_hom := by change 𝟙 _ ≫ _ = _; rw [Category.id_comp]
    mul_hom := by rw [MonObj.one_mul_hom]; rfl }
  unfold coact
  infer_instance

def mult {Y : C} [MonObj Y] (m : Join S) {i k : ℕ}
    (x : S (i : ℕ) ⟶ Y) (y : S (k : ℕ) ⟶ Y) :=
  (m i k).hom ≫ (x ⊗ₘ y) ≫ μ[Y]

lemma natural {Y Z : C} [MonObj Y] [MonObj Z] (m : Join S) {i k : ℕ}
    (x : S (i : ℕ) ⟶ Y) (y : S (k : ℕ) ⟶ Y) (f : Y ⟶ Z) [IsMonHom f] :
    mult m x y ≫ f = mult m (x ≫ f) (y ≫ f) := by
  simp only [mult,Category.assoc,IsMonHom.mul_hom,← tensorHom_comp_tensorHom_assoc]

lemma coact_mul (m : Join S) {i k : ℕ} (x : HH F S i) (y : HH F S k) :
    mul F S m x y ≫ coact F F = mult m (x ≫ coact F F) (y ≫ coact F F) := by
  let := coact_hom (F := F)
  rw [mul_tensor]
  exact natural m x y _

def pair (m : Join S) {i k : ℕ} (x : HH F S i) (y : HH F S k) :
    S (↑(i+k : ℕ)) ⟶ F ⊗ F ⊗ F :=
  (m i k).hom ≫ (x ⊗ₘ y) ≫ bridge F

lemma pure_pair (m : Join S) {i k n : ℕ} (x : HH F S i) (y : HH F S k) (h : i+k = n) :
    pureTensor F S m x y h = castGrade S h (pair m x y) := rfl

def grid (m : Join S) (a b c d n : ℕ) (h : n = a+b+(c+d)) :
    S n ≅ (S a ⊗ S b) ⊗ S c ⊗ S d :=
  Pair.slice m (a+b) (c+d) n h ≪≫ ((m a b) ⊗ᵢ (m c d))

include hs in
/-- Interchanging the middle sphere factors before testing against a triple smash. -/
lemma grid_flip (a b c d : ℕ) (h : a+b+(c+d) = a+c+(b+d))
    (f : (S a ⊗ S c) ⊗ S b ⊗ S d ⟶ F ⊗ F ⊗ F) :
    let m := coherentJoin u j
    (grid m a b c d _ rfl).hom ≫ tensorμ _ _ _ _ ≫ f =
      (-1 : ℤ)^(b*c) • ((grid m a c b d _ h).hom ≫ f) := by
  intro m
  let X := grid m a b c d _ rfl
  let Y := grid m a c b d _ h
  have e : Split.Related F ((-1 : ℤ)^(b*c))
      (tensorμ (S a) (S b) (S c) (S d) ≫ Y.inv) X.inv := by
    simpa only [X,Y,grid,Iso.trans_inv,tensorIso_inv,Category.assoc] using!
      Split.cross_fuse (T := fun n : ℕ => S n) u (fun n => j n 1) hs a c b d _ h rfl
  have g := test_related (e.pre X.hom) (Y.hom ≫ f ≫ (α_ F F F).inv)
  rw [← cancel_mono (α_ F F F).inv,Preadditive.zsmul_comp,Category.assoc,Category.assoc,Category.assoc]
  simpa only [Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id_assoc] using g


lemma pair_mult_expand (m : Join S) {a b c d : ℕ} (x : HH F S a) (y : HH F S b)
    (z : HH F S c) (w : HH F S d) :
    mult m (pair m x y) (pair m z w) =
      (grid m a b c d _ rfl).hom ≫ tensorμ _ _ _ _ ≫
        ((x ⊗ₘ z) ⊗ₘ (y ⊗ₘ w)) ≫ (μ[F ⊗ F] ⊗ₘ μ[F ⊗ F]) ≫ bridge F := by
  let := bridge_hom (F := F)
  unfold pair
  rw [← Category.assoc (m a b).hom,← Category.assoc (m c d).hom,← natural]
  simp only [mult,← tensorHom_comp_tensorHom,MonObj.tensorObj.mul_def (M := F ⊗ F) (N := F ⊗ F),
    Category.assoc,tensorμ_natural_assoc,grid,Pair.slice,Iso.trans_hom,tensorIso_hom,
    eqToIso.hom,eqToHom_refl,Category.id_comp]

include hs in
lemma pair_mult {a b c d : ℕ} (x : HH F S a) (y : HH F S b)
    (z : HH F S c) (w : HH F S d) (h : a+c+(b+d) = a+b+(c+d)) :
    let m := coherentJoin u j
    mult m (pair m x y) (pair m z w) =
      ((-1 : ℤ)^(b*c)) • pureTensor F S m (mul F S m x z) (mul F S m y w) h := by
  intro m
  rw [pair_mult_expand,grid_flip u j hs a b c d h.symm,pure_pair,cast_grade]
  simp only [grid,Pair.slice,Iso.trans_hom,tensorIso_hom,eqToIso.hom,mul_tensor,
    pair,← tensorHom_comp_tensorHom,Category.assoc,m]
end IndexGeometry.TOP05.MilnorGradedModel.Spectrum

open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.MilnorGradedModel.Spectrum
open MilnorSpec Milnor ModOperationsSpec
open scoped MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]
  {F : C} [MonObj F] [IsCommMonObj F] {S : ℤ → C}
  (u : S 0 ≅ 𝟙_ C) (j : Join S) (hs : (β_ (S 1) (S 1)).hom ▷ F = -𝟙 _)

open MilnorGradedModelSpec Linear Straighten
open ThomComoduleSpec (milnorIndices)
open scoped Classical
attribute [local simp] ext_b ext_zero ext_add ext_smul bil_b bil_zeroL bil_zeroR bil_addL bil_addR
  bil_smulL bil_smulR
variable {p : ℕ} [Fact p.Prime] {I J K : Type}
  {X Y Z : C} (hd : Duality F S (field.{0} p))


abbrev Reps (S : ℤ → C) (X : C) {I : Type} (d : I → ℕ) := ∀ i, S (d i) ⟶ X

/-- Evaluate a finite coefficient vector in the indicated degree. -/
def evaluate {d : I → ℕ} (r : Reps S X d) (n : ℕ) (x : Vec p I) : S n ⟶ X :=
  x.sum fun i c => if h : d i = n then c.val • castGrade S h (r i) else 0

variable {d : I → ℕ} {e : J → ℕ} {g : K → ℕ}

lemma evaluate_b (r : Reps S X d) (i : I) :
    evaluate r (d i) (b p i) = r i := by
  simp [evaluate,b,Finsupp.sum_single_index,castGrade,ZMod.val_one]

lemma evaluate_cast (r : Reps S X d) (x : Vec p I) {a n : ℕ} (h : a = n) :
    evaluate r n x = castGrade S h (evaluate r a x) := by subst n; rfl

lemma evaluate_zero (r : Reps S X d) (n : ℕ) : evaluate r n (0 : Vec p I) = 0 := by
  simp [evaluate]

lemma evaluate_linear (r : Reps S X d) (n : ℕ) [Module (ZMod p) (S (n : ℕ) ⟶ X)] (x : Vec p I) :
    evaluate r n x = Finsupp.linearCombination (ZMod p)
      (fun i => if h : d i = n then castGrade S h (r i) else 0) x := by
  simp only [evaluate,Finsupp.linearCombination_apply,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val]
  simp

def Torsion (p : ℕ) (S : ℤ → C) (X : C) := ∀ n : ℕ, ∀ x : S n ⟶ X, p • x = 0

include hd in
lemma torsion_hh : Torsion p S (F ⊗ F) := fun _ _ => annihilated hd _ _

include hd in
lemma torsion_three : Torsion p S (F ⊗ F ⊗ F) := by
  intro n x
  rw [← cancel_mono (α_ F F F).inv,Preadditive.nsmul_comp,Limits.zero_comp]
  obtain ⟨c,_⟩ := hd.2 n
  have h : p • ((ρ_ (S n)).inv ≫ S n ◁ η[F]) = 0 :=
    (c.trans AddEquiv.ulift).injective (by
      rw [map_nsmul,map_zero,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul])
  rw [← RightBasis.onGenerator (x ≫ (α_ F F F).inv),← Category.assoc,← Preadditive.nsmul_comp,h,
    Limits.zero_comp]

lemma eval_add (h : Torsion p S X) (r : Reps S X d) (n : ℕ) (x y : Vec p I) :
    evaluate r n (x+y) = evaluate r n x + evaluate r n y := by
  let : Module (ZMod p) (S n ⟶ X) := AddCommGroup.zmodModule (h n)
  rw [evaluate_linear,evaluate_linear,evaluate_linear,LinearMap.map_add]

lemma eval_smul (h : Torsion p S X) (r : Reps S X d) (n : ℕ) (s : ZMod p) (x : Vec p I) :
    evaluate r n (s • x) = s.val • evaluate r n x := by
  let : Module (ZMod p) (S n ⟶ X) := AddCommGroup.zmodModule (h n)
  rw [evaluate_linear,evaluate_linear,LinearMap.map_smul,← Nat.cast_smul_eq_nsmul (ZMod p),
    ZMod.natCast_zmod_val]

lemma eval_sum (h : Torsion p S X) (r : Reps S X d) (n : ℕ) (s : Finset J) (f : J → Vec p I) :
    evaluate r n (∑ i ∈ s, f i) = ∑ i ∈ s, evaluate r n (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [evaluate_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha,eval_add h,ih,Finset.sum_insert ha]

lemma eval_sign (h : Torsion p S X) (r : Reps S X d) (n : ℕ) (a : ℕ) (x : Vec p I) :
    evaluate r n (((-1 : ZMod p)^a) • x) = (-1 : ℤ)^a • evaluate r n x := by
  let : Module (ZMod p) (S n ⟶ X) := AddCommGroup.zmodModule (h n)
  rw [evaluate_linear,evaluate_linear,LinearMap.map_smul,← Int.cast_smul_eq_zsmul (ZMod p),
    Int.cast_pow,Int.cast_neg,Int.cast_one]

def box (m : Join S) (q : X ⊗ Y ⟶ Z) {a c : ℕ} (x : S (a : ℕ) ⟶ X) (y : S (c : ℕ) ⟶ Y) :
    S (↑(a+c : ℕ)) ⟶ Z := (m a c).hom ≫ (x ⊗ₘ y) ≫ q

lemma box_addL (m : Join S) (q : X ⊗ Y ⟶ Z) {a c : ℕ} (x x' : S (a : ℕ) ⟶ X) (y : S (c : ℕ) ⟶ Y) :
    box m q (x+x') y = box m q x y + box m q x' y := by
  have h : (x+x') ▷ S c = x ▷ S c + x' ▷ S c := (tensorRight _).map_add
  simp only [box,MonoidalCategory.tensorHom_def,h,Preadditive.add_comp,Preadditive.comp_add]

lemma box_addR (m : Join S) (q : X ⊗ Y ⟶ Z) {a c : ℕ} (x : S (a : ℕ) ⟶ X) (y y' : S (c : ℕ) ⟶ Y) :
    box m q x (y+y') = box m q x y + box m q x y' := by
  have h : X ◁ (y+y') = X ◁ y + X ◁ y' := (tensorLeft _).map_add
  simp only [box,MonoidalCategory.tensorHom_def,h,Preadditive.add_comp,Preadditive.comp_add]

lemma box_nsmulL (m : Join S) (q : X ⊗ Y ⟶ Z) {a c : ℕ} (x : S (a : ℕ) ⟶ X) (y : S (c : ℕ) ⟶ Y)
    (s : ℕ) : box m q (s • x) y = s • box m q x y := by
  have h : (s • x) ▷ S c = s • x ▷ S c := (tensorRight _).map_nsmul
  simp only [box,MonoidalCategory.tensorHom_def,h,Preadditive.nsmul_comp,Preadditive.comp_nsmul]

lemma box_nsmulR (m : Join S) (q : X ⊗ Y ⟶ Z) {a c : ℕ} (x : S (a : ℕ) ⟶ X) (y : S (c : ℕ) ⟶ Y)
    (s : ℕ) : box m q x (s • y) = s • box m q x y := by
  have h : X ◁ (s • y) = s • X ◁ y := (tensorLeft _).map_nsmul
  simp only [box,MonoidalCategory.tensorHom_def,h,Preadditive.nsmul_comp,Preadditive.comp_nsmul]

lemma eval_bil (m : Join S) (q : X ⊗ Y ⟶ Z)
    (hX : Torsion p S X) (hY : Torsion p S Y) (hZ : Torsion p S Z)
    (r : Reps S X d) (s : Reps S Y e) (t : Reps S Z g) (f : I → J → Vec p K)
    (compat : ∀ i k, evaluate t (d i + e k) (f i k) = box m q (r i) (s k))
    {a c : ℕ} {x : Vec p I} {y : Vec p J} (hx : homogeneous d a x) (hy : homogeneous e c y) :
    evaluate t (a+c) (bil f x y) = box m q (evaluate r a x) (evaluate s c y) := by
  refine vector_induction x ?_ ?_ ?_ ?_
  · rw [bil_zeroL,evaluate_zero,evaluate_zero]
    simpa using (box_nsmulL m q (0 : S (a : ℕ) ⟶ X) (evaluate s c y) 0).symm
  · intro v w hv hw
    rw [bil_addL,eval_add hZ,hv,hw,eval_add hX,box_addL]
  · intro l v hv
    rw [bil_smulL,eval_smul hZ,hv,eval_smul hX,box_nsmulL]
  intro i hi
  refine vector_induction y ?_ ?_ ?_ ?_
  · rw [bil_zeroR,evaluate_zero,evaluate_zero]
    simpa using (box_nsmulR m q (evaluate r a (b p i)) (0 : S (c : ℕ) ⟶ Y) 0).symm
  · intro v w hv hw
    rw [bil_addR,eval_add hZ,hv,hw,eval_add hY,box_addR]
  · intro l v hv
    rw [bil_smulR,eval_smul hZ,hv,eval_smul hY,box_nsmulR]
  intro k hk
  rw [← hx i hi,← hy k hk,bil_b,evaluate_b,evaluate_b,compat]

end IndexGeometry.TOP05.MilnorGradedModel.Spectrum

open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.MilnorGradedModel.Spectrum
open MilnorSpec Milnor ModOperationsSpec
open scoped MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]
  {F : C} [MonObj F] [IsCommMonObj F] {S : ℤ → C}
  (u : S 0 ≅ 𝟙_ C) (j : Join S) (hs : (β_ (S 1) (S 1)).hom ▷ F = -𝟙 _)

open MilnorGradedModelSpec Linear Straighten
open ThomComoduleSpec (milnorIndices)
open scoped Classical
attribute [local simp] ext_b ext_zero ext_add ext_smul bil_b bil_zeroL bil_zeroR bil_addL bil_addR
  bil_smulL bil_smulR
variable {p : ℕ} [Fact p.Prime] {I J K : Type}
  {X Y Z : C} (hd : Duality F S (field.{0} p))

def totalDeg (z : B p × B p) := deg z.1 + deg z.2
variable (hi : milnorIndices)
  (ξ : ∀ k, HH F S (xiDeg p k)) (τ : ∀ k, HH F S (tauDeg p k))

def basisRep (x : B p) : HH F S (deg x) :=
  mon u (coherentJoin u j) ξ τ (deg x) ((table hi p).lists x)
def tensorRep (z : B p × B p) : S (totalDeg z) ⟶ F ⊗ F ⊗ F :=
  pair (coherentJoin u j) (basisRep u j hi ξ τ z.1) (basisRep u j hi ξ τ z.2)

local notation "M" => coherentJoin u j
local notation "R" => basisRep u j hi ξ τ
local notation "T" => tensorRep u j hi ξ τ

include hs hd in
lemma eval_product {a c : ℕ} {x y : Vec p (B p)} (hx : homogeneous deg a x) (hy : homogeneous deg c y) :
    evaluate R (a+c) (bil combine x y) =
      mul F S M (evaluate R a x) (evaluate R c y) := by
  rw [mul_tensor]
  have h := torsion_hh hd
  exact eval_bil M μ[F ⊗ F] h h h R R R combine
    (fun i k => (transport_mul u j hs hd ξ τ hi (table hi p) i k).symm.trans (mul_tensor M _ _)) hx hy

include hd in
lemma eval_tensor {a c n : ℕ} {x y : Vec p (B p)} (hx : homogeneous deg a x) (hy : homogeneous deg c y)
    (e : a+c = n) :
    evaluate T n (ten x y) = pureTensor F S M (evaluate R a x) (evaluate R c y) e := by
  subst n
  exact eval_bil M (bridge F) (torsion_hh hd) (torsion_hh hd) (torsion_three hd)
    R R T (fun i k => b p (i,k)) (fun i k => evaluate_b T (i,k)) hx hy

include hs hd in
lemma eval_cross (i k : B p × B p) :
    evaluate T (totalDeg i + totalDeg k)
      ((AlgebraTable.base hi p).cross (AlgebraTable.base hi p) i k) =
      mult M (T i) (T k) := by
  have h : deg i.1 + deg k.1 + (deg i.2 + deg k.2) = deg i.1 + deg i.2 + (deg k.1 + deg k.2) := by
    omega
  change evaluate T _ (((-1 : ZMod p)^(deg i.2 * deg k.1)) •
    ten (combine i.1 k.1) (combine i.2 k.2)) = mult M (pair M _ _) (pair M _ _)
  rw [eval_sign (torsion_three hd),eval_tensor u j hd hi ξ τ
    (combine_degree hi _ _) (combine_degree hi _ _) h,pair_mult u j hs _ _ _ _ h]
  have e (x y : B p) :
      evaluate R (deg x+deg y) (combine x y) = mul F S M (R x) (R y) :=
    (transport_mul u j hs hd ξ τ hi (table hi p) x y).symm
  rw [e,e]

include hs hd in
lemma eval_ttimes {a c : ℕ} {x y : DeltaSpace p}
    (hx : homogeneous totalDeg a x) (hy : homogeneous totalDeg c y) :
    evaluate T (a+c) (ttimes combine x y) =
      mult M (evaluate T a x) (evaluate T c y) := by
  have h := torsion_three hd
  exact eval_bil M μ[F ⊗ F ⊗ F] h h h T T T _ (eval_cross u j hs hd hi ξ τ) hx hy

def Matches (x : B p) := R x ≫ coact F F = evaluate T (deg x) (diagonal hi p x)

include hs hd in
/-- Propagate the coaction identity through a nonzero ordered monomial product. -/
lemma matches_product (x y z : B p) (he : code z = code x + code y)
    (hx : Matches u j hi ξ τ x) (hy : Matches u j hi ξ τ y) :
    Matches u j hi ξ τ z := by
  have h : mul F S M (R x) (R y) ≫ coact F F =
      evaluate T (deg x + deg y) (ext (diagonal hi p) (combine x y)) := by
    unfold Matches at hx hy
    rw [coact_mul,hx,hy,diagonal_mul,eval_ttimes u j hs hd hi ξ τ
      (diagonal_degree hi x) (diagonal_degree hi y)]
  have prod : mul F S M (R x) (R y) = evaluate R (deg x + deg y) (combine x y) :=
    transport_mul u j hs hd ξ τ hi (table hi p) x y
  have eq := valid_deg hi he
  rw [prod,combine_exact he,ext_smul,ext_b,eval_sign (torsion_hh hd),eval_sign (torsion_three hd),
    evaluate_cast R _ eq,evaluate_b,evaluate_cast T _ eq,Preadditive.zsmul_comp] at h
  have cancel {G : Type 1} [AddCommGroup G] (n : ℕ) (a c : G)
      (e : (-1 : ℤ)^n • a = (-1 : ℤ)^n • c) : a = c := by
    have t := congrArg (fun x : G => (-1 : ℤ)^n • x) e
    simpa only [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul] using t
  have f := cancel _ _ _ h
  have lift {i k : ℕ} (e : i = k) (a : HH F S i) (c : S i ⟶ F ⊗ F ⊗ F)
      (eq : castGrade S e a ≫ coact F F = castGrade S e c) : a ≫ coact F F = c := by
    subst k; exact eq
  exact lift eq _ _ f
end IndexGeometry.TOP05.MilnorGradedModel.Spectrum

open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.MilnorGradedModel.Spectrum
open MilnorSpec Milnor ModOperationsSpec
open scoped MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [∀ Z : C, (tensorRight Z).Additive] [∀ Z : C, (tensorLeft Z).Additive]
  {F : C} [MonObj F] [IsCommMonObj F] {S : ℤ → C}
  (u : S 0 ≅ 𝟙_ C) (j : Join S) (hs : (β_ (S 1) (S 1)).hom ▷ F = -𝟙 _)

open MilnorGradedModelSpec Linear Straighten
open ThomComoduleSpec (milnorIndices)
open scoped Classical
attribute [local simp] ext_b ext_zero ext_add ext_smul bil_b bil_zeroL bil_zeroR bil_addL bil_addR
  bil_smulL bil_smulR
variable {p : ℕ} [Fact p.Prime] {I J K : Type}
  {X Y Z : C} (hd : Duality F S (field.{0} p))

variable (hi : milnorIndices)
  (ξ : ∀ k, HH F S (xiDeg p k)) (τ : ∀ k, HH F S (tauDeg p k))
local notation "M" => coherentJoin u j
local notation "R" => basisRep u j hi ξ τ
local notation "T" => tensorRep u j hi ξ τ

lemma eval_rep_at {z : B p} {d : ℕ} (h : deg z = d) :
    evaluate R d (b p z) = castGrade S h (R z) := by
  rw [evaluate_cast R _ h,evaluate_b]

include hs hd in
lemma eval_unit : evaluate R 0 (b p (one p)) = unit F S u := by
  apply pack_inj
  rw [eval_rep_at u j hi ξ τ (deg_one p),pack_cast]
  have e := rep_eq u j hs hd ξ τ (table hi p) (one p)
  change _ = pack (R (one p)) at e
  rw [← e,Generators.rep,Tables.list_one]
  exact (algebra u j hs).left _

variable (h0 : castGrade S (show xiDeg p 0 = 0 by simp [xiDeg]) (ξ 0) = unit F S u)

include hs hd h0 in
lemma eval_xi (k : ℕ) : evaluate R (xiDeg p k) (b p (xi p k)) = ξ k := by
  apply pack_inj
  by_cases h : k = 0
  · subst k
    rw [xi_zero,evaluate_cast R _ (show 0 = xiDeg p 0 by simp [xiDeg]),pack_cast,
      eval_unit u j hs hd hi ξ τ,← h0,pack_cast]
  rw [eval_rep_at u j hi ξ τ ((table hi p).degree_xi k),pack_cast]
  have e := rep_eq u j hs hd ξ τ (table hi p) (xi p k)
  change _ = pack (R (xi p k)) at e
  rw [← e,Generators.rep,Tables.list_xi _ h]
  let A := algebra u j hs
  change A.op (A.op (pack (ξ k)) A.e) A.e = pack (ξ k)
  rw [A.right,A.right]

include hs hd in
lemma eval_tau (h : p ≠ 2) (k : ℕ) : evaluate R (tauDeg p k) (b p (t p k)) = τ k := by
  apply pack_inj
  rw [eval_rep_at u j hi ξ τ ((table hi p).degree_t h k),pack_cast]
  have e := rep_eq u j hs hd ξ τ (table hi p) (t p k)
  change _ = pack (R (t p k)) at e
  rw [← e,Generators.rep,Tables.list_t _ h]
  let A := algebra u j hs
  change A.op A.e (A.op (pack (τ k)) A.e) = pack (τ k)
  rw [A.left,A.right]

include hi in
lemma xi_hom (k : ℕ) : homogeneous deg (xiDeg p k) (b p (xi p k)) := by
  rw [← (table hi p).degree_xi k]
  exact hom_basis deg _

include hi in
lemma power_hom (k n : ℕ) : homogeneous deg (n * xiDeg p k) (pow combine (xi p k) n) := by
  rw [← (table hi p).degree_xi k]
  exact pow_degree hi _ _

include hs hd h0 in
lemma eval_power (k n : ℕ) :
    evaluate R (n * xiDeg p k) (pow combine (xi p k) n) = power F S u M (ξ k) n := by
  induction n with
  | zero =>
    rw [pow,power,evaluate_cast R _ (Nat.zero_mul (xiDeg p k)).symm,eval_unit u j hs hd hi ξ τ]
  | succ n ih =>
    rw [power,evaluate_cast R _ (Nat.succ_mul n (xiDeg p k)).symm]
    change castGrade S _ (evaluate R _ (bil combine (pow combine (xi p k) n) (b p (xi p k)))) = _
    rw [eval_product u j hs hd hi ξ τ (power_hom hi k n) (xi_hom hi k),ih,eval_xi u j hs hd hi ξ τ h0]

lemma matches_at (z : B p) (n : ℕ) (e : deg z = n)
    (h : evaluate R n (b p z) ≫ coact F F = evaluate T n (diagonal hi p z)) :
    Matches u j hi ξ τ z := by
  subst n
  rw [evaluate_b] at h
  exact h

include hs hd h0 in
lemma matches_xi (k : ℕ)
    (h : ξ k ≫ coact F F = ∑ i : Fin (k+1),
        pureTensor F S M (power F S u M (ξ (k-i.val)) (p^i.val)) (ξ i.val)
          (xi_split Fact.out k i)) :
    Matches u j hi ξ τ (xi p k) := by
  apply matches_at _ _ _ _ _ _ _ ((table hi p).degree_xi k)
  rw [eval_xi u j hs hd hi ξ τ h0,h,diagonal_xi,dx,eval_sum (torsion_three hd)]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_tensor u j hd hi ξ τ (power_hom hi _ _) (xi_hom hi _) (xi_split Fact.out k i),
    eval_power u j hs hd hi ξ τ h0,eval_xi u j hs hd hi ξ τ h0]

include hi in
lemma tau_hom (hp : p ≠ 2) (k : ℕ) : homogeneous deg (tauDeg p k) (b p (t p k)) := by
  rw [← (table hi p).degree_t hp k]
  exact hom_basis deg _

include hs hd h0 in
lemma matches_tau (hp : p ≠ 2) (k : ℕ)
    (h : τ k ≫ coact F F = pureTensor F S M (τ k) (unit F S u) rfl +
        ∑ i : Fin (k+1),
          pureTensor F S M (power F S u M (ξ (k-i.val)) (p^i.val)) (τ i.val)
            (tau_split Fact.out hp k i)) :
    Matches u j hi ξ τ (t p k) := by
  apply matches_at _ _ _ _ _ _ _ ((table hi p).degree_t hp k)
  rw [eval_tau u j hs hd hi ξ τ hp,h,diagonal_odd hi hp,dt,eval_add (torsion_three hd),
    eval_sum (torsion_three hd)]
  congr 1
  · have he : homogeneous deg 0 (b p (one p)) := by
      simpa only [deg_one] using hom_basis (p := p) deg (one p)
    rw [← ten_basis,eval_tensor (n := tauDeg p k) u j hd hi ξ τ (tau_hom hi hp k) he rfl,
      eval_tau u j hs hd hi ξ τ hp,eval_unit u j hs hd hi ξ τ]
  · apply Finset.sum_congr rfl
    intro i _
    rw [poly_odd hp,eval_tensor u j hd hi ξ τ (power_hom hi _ _) (tau_hom hi hp _)
      (tau_split Fact.out hp k i),eval_power u j hs hd hi ξ τ h0,eval_tau u j hs hd hi ξ τ hp]

end IndexGeometry.TOP05.MilnorGradedModel.Spectrum

namespace IndexGeometry.TOP05.MilnorGradedModel
open MilnorGradedModelSpec MilnorSpec Milnor Straighten Spectrum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem buildModel (hi : ThomComoduleSpec.milnorIndices) : Build := by
  intro p hp C cat tensor sym pre right left F monF comm S ι A a ex coord u j ξ τ m hd ms neg fin hs h0 hn bij
  obtain ⟨hu,hx,ht,even,_,comp⟩ := hn
  obtain ⟨dx,dt⟩ := Pair.coproducts ex coord u j hd hs ms neg fin Fact.out comp
    (ξ := ξ) (τ := τ) hu hx ht even
  have x (k) := matches_xi u j hs hd hi ξ τ h0 k (dx k)
  have t' (h : p ≠ 2) (k) := matches_tau u j hs hd hi ξ τ h0 h k (dt h k)
  have unit : Matches u j hi ξ τ (one p) := by simpa only [xi_zero] using x 0
  have all := generated hi (Matches u j hi ξ τ) unit x t'
    (matches_product u j hs hd hi ξ τ)
  exact ⟨model hi p,generator_laws hi p,
    transport_of_comul u j ξ τ hi (model hi p) rfl bij all hs hd⟩

/-- Milnor coordinates, with the same representatives in the spectrum and
the normalized word pairings, at two and at every odd prime. -/
theorem realization : MilnorGradedModelSpec.realization :=
  reduction (fun hi _ => buildModel hi)

end IndexGeometry.TOP05.MilnorGradedModel
