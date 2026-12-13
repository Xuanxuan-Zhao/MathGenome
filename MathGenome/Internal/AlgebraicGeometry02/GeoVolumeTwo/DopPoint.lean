import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.SelfDuality
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.PolynomialExample
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopPoint
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopSpencer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopDelta
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopPointScalars
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopPointAction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopPointLocalKoszul
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopPointSolStalk

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace GeoVolumeTwo.DopPoint
open Analytification GeoVolumeTwo.Differential AnalyticD Spencer Spencer.Coordinates
set_option backward.isDefEq.respectTransparency false
variable {T : TopCat.{0}} {O : Functions T} {U : Opens T} {n : ℕ}

lemma actSub (E : DModule O) {P Q : Operator O U}
    (a : DifferentialOperator P) (b : DifferentialOperator Q) :
    E.act (P-Q) = E.act P - E.act Q := by
  have h : DifferentialOperator (P-Q) := (Hol.ringD O U).sub_mem a b
  have e := E.add _ _ h b
  rw [sub_add_cancel] at e
  exact eq_sub_iff_add_eq.mpr e.symm

lemma actComm (E : DModule O) {P : Operator O U} (a : DifferentialOperator P)
    (f : Sec O.F U) : E.act (commutator P f) =
      E.act P * E.mul f - E.mul f * E.act P := by
  unfold Coordinates.commutator
  rw [actSub E (diffMul a (timesD f)) (diffMul (timesD f) a),
    E.comp _ _ a (timesD f), E.comp _ _ (timesD f) a, E.functions]

lemma vacuumJets {p : T} {E : DModule O} {v : Sec E.F ⊤}
    (hv : Vacuum p E v) : FiniteJets p E v := by
  intro U h m P t a f hf
  suffices ∀ k (Q : Operator O U), Natural Q → orderTest k Q →
      ∀ g : Fin k → Sec O.F U, (∀ i, O.ev U (g i) ⟨p,h⟩ = 0) →
      (List.ofFn fun i => E.mul (g i)).prod (E.act Q (restrict E.F le_top v)) = 0 from
    this _ P t a f hf
  intro k
  induction k with
  | zero =>
    intro Q _ b g _
    rw [orderTest] at b
    rw [b, Hol.actionZero, map_zero]
  | succ k ih =>
    intro Q u b g hg
    have e := ih _ (commNat u (g (Fin.last k))) (commTest b _)
      (fun i => g i.castSucc) (fun i => hg i.castSucc)
    rw [actComm E (boundedD u b), LinearMap.sub_apply, Module.End.mul_apply,
      hv U h _ (hg _), map_zero, zero_sub, map_neg, neg_eq_zero] at e
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    exact e

lemma localFrames {X : Space} [Fact (good X)] {B : AnalyticFunctor}
    {H : Functions (An X)} (hs : SmoothOfRelativeDimension n X.hom)
    (ho : Holomorphic X B H) (p : An X) :
    ∃ U : Opens (An X), p ∈ U ∧ ∃ x : Fin n → Sec H.F U, ∃ b, Frame x b := by
  obtain ⟨U,h,x,b,a⟩ := holCover hs ho p
  exact ⟨U,h,x,b,a.field,a.dual,a.detect⟩

namespace Orbit
open DopDelta
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Weyl n →ₐ[ℂ] Module.End ℂ V) (v : V)

def evaluate : Weyl n →ₗ[ℂ] V := (LinearMap.applyₗ v).comp ρ.toLinearMap

variable (h : ∀ i, ρ (coord i) v = 0)
include h in
lemma kernel : (deltaIdeal n).restrictScalars ℂ ≤ LinearMap.ker (evaluate ρ v) := by
  intro P hp
  change P ∈ Submodule.span (Weyl n) (Set.range coord) at hp
  change ρ P v = 0
  induction hp using Submodule.span_induction with
  | mem _ hP => obtain ⟨i,rfl⟩ := hP; exact h i
  | zero => simp
  | add _ _ _ _ a b => simp [a,b]
  | smul c x _ hx => rw [smul_eq_mul,map_mul,Module.End.mul_apply,hx,map_zero]

def lift (hv : ∀ i, ρ (coord i) v = 0) : Delta n →ₗ[ℂ] V :=
  ((deltaIdeal n).restrictScalars ℂ).liftQ (evaluate ρ v) (kernel ρ v hv)

include h
lemma liftVac : lift ρ v h (vacuum n) = v := by
  change ρ 1 v = v
  rw [map_one]; rfl

lemma liftAct (P : Weyl n) (s : Delta n) :
    lift ρ v h (P • s) = ρ P (lift ρ v h s) := by
  obtain ⟨Q,rfl⟩ := (deltaIdeal n).mkQ_surjective s
  rw [← map_smul]
  change ρ (P * Q) v = ρ P (ρ Q v)
  rw [map_mul]; rfl

lemma injective (hv : v ≠ 0) : Function.Injective (lift ρ v h) := by
  let K : Submodule (Weyl n) (Delta n) :=
    { (LinearMap.ker (lift ρ v h)).toAddSubmonoid with
      smul_mem' := by
        intro a b hb
        change lift ρ v h b = 0 at hb
        change lift ρ v h (a • b) = 0
        rw [liftAct,hb,map_zero] }
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  by_contra ne
  have e := simpleD K s hs ne
  have z : vacuum n ∈ K := e.symm ▸ Submodule.mem_top
  exact hv ((liftVac ρ v h).symm.trans z)

end Orbit

namespace Frame
variable {x : Fin n → Sec O.F U} {b : Fin n → Operator O U}
    (a : Frame x b) (E : DModule O) (z : U)

def center (z : U) (u : Sec O.F U) := u - O.ev U u z • O.one U

lemma centerValue (u : Sec O.F U) : O.ev U (center z u) z = 0 := by
  simp [center,O.unit]

lemma mulCenter (u : Sec O.F U) :
    E.mul (center z u) = E.mul u - O.ev U u z • 1 := by
  rw [center,map_sub,map_smul,E.unit]

include a in
lemma dx (i j : Fin n) :
    E.act (b i) * E.mul (center z (x j)) - E.mul (center z (x j)) * E.act (b i) =
      if i = j then 1 else 0 := by
  rw [mulCenter,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,
    sub_sub_sub_cancel_right,← actComm E (vectorD (a.field i))]
  unfold Coordinates.commutator
  rw [a.dual]
  split
  · rw [← timesUnit O U,E.functions,E.unit]
  · exact Hol.actZero E

def words (x : Fin n → Sec O.F U) (b : Fin n → Operator O U) :
    Words n →ₐ[ℂ] Module.End ℂ (Sec E.F U) :=
  FreeAlgebra.lift ℂ (Sum.elim (fun i => E.mul (center z (x i))) (fun i => E.act (b i)))

include a
lemma rel {P Q : Words n} (h : WeylRel n P Q) : words E z x b P = words E z x b Q := by
  cases h with
  | xx i j =>
    simp only [map_mul,Xgen,words,FreeAlgebra.lift_ι_apply,Sum.elim_inl]
    rw [← E.product,← E.product,mulComm]
  | dd i j =>
    simp only [map_mul,Dgen,words,FreeAlgebra.lift_ι_apply,Sum.elim_inr]
    have c : Chart x b := ⟨a.field,a.dual,a.detect⟩
    rw [← E.comp _ _ (vectorD (a.field i)) (vectorD (a.field j)),
      ← E.comp _ _ (vectorD (a.field j)) (vectorD (a.field i)),
      (HolExtension.commuteFrame c i j).eq]
  | dx i j =>
    rw [map_sub,map_mul,map_mul,apply_ite (words E z x b),map_one,map_zero]
    simp only [Dgen,Xgen,words,FreeAlgebra.lift_ι_apply,Sum.elim_inr,Sum.elim_inl]
    exact a.dx E z i j

def rep (a : Frame x b) : Weyl n →ₐ[ℂ] Module.End ℂ (Sec E.F U) :=
  RingQuot.liftAlgHom ℂ ⟨words E z x b,fun _ _ => a.rel E z⟩

lemma repX (i : Fin n) : rep E z a (coord i) = E.mul (center z (x i)) := by
  rw [rep,coord,letter,RingQuot.liftAlgHom_mkAlgHom_apply,words,FreeAlgebra.lift_ι_apply]
  rfl

lemma repD (i : Fin n) : rep E z a (deriv i) = E.act (b i) := by
  rw [rep,GeoVolumeTwo.Differential.deriv,letter,RingQuot.liftAlgHom_mkAlgHom_apply,words,FreeAlgebra.lift_ι_apply]
  rfl

variable {v : Sec E.F U} (hv : ∀ f : Sec O.F U, O.ev U f z = 0 → E.mul f v = 0)
include hv in
lemma kills (i : Fin n) : rep E z a (coord i) v = 0 := by
  rw [a.repX]
  exact hv _ (centerValue _ _)

open DopDelta MvPolynomial

def polynomial (a : Frame x b) {v : Sec E.F U}
    (hv : ∀ f : Sec O.F U, O.ev U f z = 0 → E.mul f v = 0) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] Sec E.F U :=
  (Orbit.lift _ v (a.kills E z hv)).comp (back n)

include hv
lemma polynomialOne : polynomial E z a hv 1 = v := by
  rw [polynomial, LinearMap.comp_apply,backOne,Orbit.liftVac]

lemma polynomialX (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    polynomial E z a hv (MvPolynomial.X i * p) = E.act (b i) (polynomial E z a hv p) := by
  change Orbit.lift _ v (a.kills E z hv) (back n (DOP01.Xp i * p)) = _
  rw [backD,Orbit.liftAct,a.repD]
  rfl

lemma polynomialInjective (hne : v ≠ 0) : Function.Injective (polynomial E z a hv) :=
  (Orbit.injective _ v (a.kills E z hv) hne).comp (Function.LeftInverse.injective (sectionEv (n := n)))

lemma rangeD (i : Fin n) (s : Sec E.F U)
    (hs : s ∈ LinearMap.range (polynomial E z a hv)) :
    E.act (b i) s ∈ LinearMap.range (polynomial E z a hv) := by
  obtain ⟨p,rfl⟩ := hs
  exact ⟨_,a.polynomialX E z hv i p⟩

lemma rangeMul (f : Sec O.F U) (s : Sec E.F U)
    (hs : s ∈ LinearMap.range (polynomial E z a hv)) :
    E.mul f s ∈ LinearMap.range (polynomial E z a hv) := by
  obtain ⟨p,rfl⟩ := hs
  let S := LinearMap.range (polynomial E z a hv)
  have vac : v ∈ S := ⟨1,a.polynomialOne E z hv⟩
  induction p using MvPolynomial.induction_on generalizing f with
  | C c =>
    have h := hv (center z f) (centerValue z f)
    rw [mulCenter,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,sub_eq_zero] at h
    rw [show C c = c • (1 : MvPolynomial (Fin n) ℂ) by rw [← C_mul',mul_one],
      map_smul,a.polynomialOne,map_smul,h]
    exact S.smul_mem _ (S.smul_mem _ vac)
  | add p q hp hq =>
    rw [map_add,map_add]
    exact S.add_mem (hp _) (hq _)
  | mul_X p i ih =>
    rw [mul_comm,a.polynomialX]
    have comm := actComm E (vectorD (a.field i)) f
    have e : commutator (b i) f = times O (b i ⟨U,show U ≤ U from le_rfl⟩ f) :=
      vectorComm (a.field i) le_rfl f
    rw [e,E.functions] at comm
    rw [← Module.End.mul_apply,eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq'.mp comm),LinearMap.sub_apply,
      Module.End.mul_apply]
    exact S.sub_mem (a.rangeD E z hv i _ (ih f)) (ih _)

omit a hv in
def preserves (S : Submodule ℂ (Sec E.F U))
    (hf : ∀ f : Sec O.F U, ∀ s ∈ S, E.mul f s ∈ S) :
    Subalgebra ℂ (Operator O U) where
  carrier := {P | DifferentialOperator P ∧ ∀ s ∈ S, E.act P s ∈ S}
  algebraMap_mem' c := by
    rw [constantTimes]
    exact ⟨timesD _,fun s hs => by rw [E.functions]; exact hf _ s hs⟩
  zero_mem' := ⟨(Hol.ringD O U).zero_mem,fun s _ => by rw [Hol.actionZero]; exact S.zero_mem⟩
  one_mem' := by
    rw [← timesUnit]
    exact ⟨timesD _,fun s hs => by rw [E.functions]; exact hf _ s hs⟩
  add_mem' := by
    intro P Q p q
    refine ⟨diffAdd p.1 q.1,fun s hs => ?_⟩
    rw [E.add _ _ p.1 q.1,LinearMap.add_apply]
    exact S.add_mem (p.2 s hs) (q.2 s hs)
  mul_mem' := by
    intro P Q p q
    refine ⟨diffMul p.1 q.1,fun s hs => ?_⟩
    rw [E.comp _ _ p.1 q.1,Module.End.mul_apply]
    exact p.2 _ (q.2 s hs)

lemma rangeOp {P : Operator O U} (t : Natural P) {m : ℕ} (d : orderTest m P) :
    E.act P v ∈ LinearMap.range (polynomial E z a hv) := by
  have c : Chart x b := ⟨a.field,a.dual,a.detect⟩
  have l := generates c t d (preserves E _ (a.rangeMul E z hv))
    (fun f => ⟨timesD _, by rw [E.functions]; exact a.rangeMul E z hv f⟩)
    (fun i => ⟨vectorD (a.field i),a.rangeD E z hv i⟩)
  exact l.2 _ ⟨1,a.polynomialOne E z hv⟩

end Frame

variable {p : T} {E : DModule O} {v : Sec E.F ⊤}

lemma supportedInj [T1Space T]
    (hoff : ∀ W : Opens T, p ∉ W → Subsingleton (Sec E.F W))
    {V : Opens T} (j : V ≤ U) (h : p ∈ V) : Function.Injective (restrict E.F j) := by
  intro s t e
  apply TopCat.Presheaf.IsSheaf.section_ext E.F.property
  intro y hy
  by_cases he : y = p
  · subst y
    exact ⟨V,j,h,e⟩
  let W : Opens T := ⟨{p}ᶜ,isClosed_singleton.isOpen_compl⟩
  have := hoff (U ⊓ W) (fun hp => hp.2 rfl)
  exact ⟨U ⊓ W,inf_le_left,⟨hy,he⟩,Subsingleton.elim _ _⟩

lemma Frame.smaller {x : Fin n → Sec O.F U} {b : Fin n → Operator O U}
    (a : Frame x b) {V : Opens T} (j : V ≤ U) :
    Frame (fun i => restrict O.F j (x i)) (fun i => cut j (b i)) := by
  have c : Chart x b := ⟨a.field,a.dual,a.detect⟩
  exact ⟨(c.sub j).field,(c.sub j).dual,(c.sub j).detect⟩

lemma polynomialRes {x : Fin n → Sec O.F U} {b : Fin n → Operator O U}
    (a : Frame x b) {V : Opens T} (j : V ≤ U) (h : p ∈ V) (hv : Vacuum p E v)
    (q : MvPolynomial (Fin n) ℂ) :
    restrict E.F j (Frame.polynomial E ⟨p,j h⟩ a (hv U (j h)) q) =
      Frame.polynomial E ⟨p,h⟩ (a.smaller j) (hv V h) q := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [show MvPolynomial.C c = c • (1 : MvPolynomial (Fin n) ℂ) by
          rw [← MvPolynomial.C_mul',mul_one],
      map_smul,map_smul,map_smul,Frame.polynomialOne,Frame.polynomialOne,Internal.res_res]
  | add u w hu hw => rw [map_add,map_add,map_add,hu,hw]
  | mul_X q i ih =>
    rw [mul_comm,Frame.polynomialX,Frame.polynomialX,E.localAction j _ (vectorD (a.field i)),ih]

/-- A supported cyclic module with nonzero vacuum has the polynomial
description simultaneously for every frame. Generation is only local. -/
theorem polynomialModelOfCyclic [T1Space T]
    (hoff : ∀ W : Opens T, p ∉ W → Subsingleton (Sec E.F W))
    (charts : ∃ W : Opens T, p ∈ W ∧ ∃ x : Fin n → Sec O.F W, ∃ b, Frame x b)
    (hv : Vacuum p E v) (hne : v ≠ 0)
    (gen : ∀ W : Opens T, p ∈ W → ∀ s : Sec E.F W,
      ∃ V, ∃ j : V ≤ W, p ∈ V ∧ ∃ P : Operator O V, DifferentialOperator P ∧
        restrict E.F j s = E.act P (restrict E.F le_top v)) :
    PolynomialModel n p E := by
  refine ⟨hoff,charts,v,hv,vacuumJets hv,?_⟩
  intro U h x b a
  let L := Frame.polynomial E ⟨p,h⟩ a (hv U h)
  have nz : restrict E.F (show U ≤ ⊤ from le_top) v ≠ 0 :=
    fun e => hne (supportedInj hoff le_top h (e.trans (map_zero _).symm))
  have sur : Function.Surjective L := by
    intro s
    obtain ⟨V,j,hv',P,hP,he⟩ := gen U h s
    obtain ⟨W,k,hw,m,t⟩ := hP.2 p hv'
    have u := (Internal.cutDiff k hP).1
    obtain ⟨q,eq⟩ := (a.smaller (k.trans j)).rangeOp E ⟨p,hw⟩ (hv W hw) u t
    refine ⟨q,supportedInj hoff (k.trans j) hw ?_⟩
    change restrict E.F (k.trans j) (Frame.polynomial _ _ _ _ q) = _
    rw [polynomialRes a (k.trans j) hw hv,eq,← Internal.res_res E.F j k s,
      he,E.localAction k P hP,Internal.res_res]
  let e := LinearEquiv.ofBijective L ⟨a.polynomialInjective E ⟨p,h⟩ (hv U h) nz,sur⟩
  refine ⟨e.symm,e.symm_apply_eq.mpr (a.polynomialOne E ⟨p,h⟩ (hv U h)).symm,?_⟩
  intro i s
  obtain ⟨q,rfl⟩ := e.surjective s
  rw [e.symm_apply_apply,e.symm_apply_eq]
  exact (a.polynomialX E ⟨p,h⟩ (hv U h) i q).symm

end GeoVolumeTwo.DopPoint

namespace GeoVolumeTwo.DopPoint
open Analytification GeoVolumeTwo.Differential AnalyticD Spencer DOP01
set_option backward.isDefEq.respectTransparency false
variable {X : Space} {U : X.left.Opens} {M : LeftModule X}

lemma algebraicJets (I : Ideal Γ(X.left,U)) (v : Sections M U)
    (kill : ∀ f ∈ I, f • v = 0) (k : ℕ) (P : Op X U) (hp : F k P) :
    ∀ g ∈ I ^ k, g • M.act P v = 0 := by
  induction k generalizing P with
  | zero =>
    intro g _
    rw [f0 hp,Alg.actionZero,smul_zero]
  | succ m ih =>
    intro g hg
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg ?_ ?_
    · intro r hr f hf
      have p : P ∈ operators X U := ⟨m,fNat.mpr hp⟩
      have q := multD (X := X) f
      have b := prodD p q
      have c := prodD q p
      have e := M.add _ _ (sumD b c).2 c
      rw [sub_add_cancel] at e
      have z := eq_sub_iff_add_eq.mpr e.symm
      have l := ih _ (fComm hp le_rfl f) r hr
      change r • M.act (P * mult f - mult f * P) v = 0 at l
      rw [z,M.comp _ _ p q,M.comp _ _ q p,AddMonoidHom.sub_apply,endMul,endMul,
        M.functions,M.functions,kill f hf,map_zero,zero_sub,smul_neg,neg_eq_zero] at l
      rw [mul_smul]
      exact l
    · intro x y hx hy
      rw [add_smul,hx,hy,add_zero]

lemma deltaGenerator {p : Points X} (h : IsDelta p M) :
    ∃ v : Sections M ⊤, ∀ W : X.left.Opens, ∀ hw : underlying p ∈ W,
      (∀ f : Γ(X.left,W), ¬ IsUnit (X.left.presheaf.germ W _ hw f) →
        f • rest M (show W ≤ ⊤ from le_top) v = 0) ∧
      (∀ s : Sections M W, ∃ V, ∃ j : V ≤ W, underlying p ∈ V ∧ ∃ P : Op X V,
        P ∈ operators X V ∧ rest M j s = M.act P (rest M le_top v)) := by
  obtain ⟨v,hv⟩ := h.2
  refine ⟨v,fun W hw => ⟨?_,(hv W hw).1⟩⟩
  intro f hf
  rw [← M.functions]
  apply ((hv W hw).2 _ (multD f)).mpr
  refine ⟨W,le_rfl,hw,AddSubgroup.subset_closure ⟨1,?_,f,hf,?_⟩⟩
  · rw [← oneMult]
    exact multD _
  · rw [one_mul]; rfl

end GeoVolumeTwo.DopPoint

namespace GeoVolumeTwo.DopPoint
open Analytification GeoVolumeTwo.Differential AnalyticD Spencer Opposite
set_option backward.isDefEq.respectTransparency false
variable {T : TopCat.{0}} {O : Functions T} {U V : Opens T} {E : DModule O}

namespace Cyclic
variable (v : Sec E.F ⊤)

def localOrbit (U : Opens T) (s : Sec E.F U) : Prop :=
  ∀ y ∈ U, ∃ V, ∃ j : V ≤ U, y ∈ V ∧ ∃ P : Operator O V, DifferentialOperator P ∧
    restrict E.F j s = E.act P (restrict E.F le_top v)

lemma shrink {s : Sec E.F U} (hs : localOrbit v U s) (j : V ≤ U) :
    localOrbit v V (restrict E.F j s) := by
  intro y hy
  obtain ⟨W,k,hw,P,hp,e⟩ := hs y (j hy)
  have l : V ⊓ W ≤ W := inf_le_right
  refine ⟨V ⊓ W,inf_le_left,⟨hy,hw⟩,cut l P,Internal.cutDiff l hp,?_⟩
  rw [Internal.res_res,← show l.trans k = (show V ⊓ W ≤ V from inf_le_left).trans j from rfl,
    ← Internal.res_res E.F k l,e,E.localAction l P hp,Internal.res_res]

lemma orbitOf {s : Sec E.F U} {P : Operator O U} (hp : DifferentialOperator P)
    (e : s = E.act P (restrict E.F le_top v)) : localOrbit v U s :=
  fun _ hy => ⟨U,le_rfl,hy,P,hp,(Internal.res_id _ _).trans e⟩

lemma stable {s : Sec E.F U} (hs : localOrbit v U s) {Q : Operator O U}
    (hq : DifferentialOperator Q) : localOrbit v U (E.act Q s) := by
  intro y hy
  obtain ⟨W,k,hw,P,hp,e⟩ := hs y hy
  have h := Internal.cutDiff k hq
  refine ⟨W,k,hw,cut k Q * P,diffMul h hp,?_⟩
  rw [E.localAction k Q hq,e,E.comp _ _ h hp]; rfl

lemma stableMul {s : Sec E.F U} (hs : localOrbit v U s) (g : Sec O.F U) :
    localOrbit v U (E.mul g s) := by
  rw [← E.functions]
  exact stable v hs (timesD _)

def part (U : Opens T) : Submodule ℂ (Sec E.F U) where
  carrier := {s | localOrbit v U s}
  zero_mem' := orbitOf v (P := 0) (Hol.ringD O U).zero_mem (Hol.actionZero E _).symm
  add_mem' := by
    intro s t hs ht y hy
    obtain ⟨W,k,hw,P,hp,e⟩ := hs y hy
    obtain ⟨Y,j,hz,Q,hq,d⟩ := ht y hy
    have l : W ⊓ Y ≤ W := inf_le_left
    have r : W ⊓ Y ≤ Y := inf_le_right
    have a := Internal.cutDiff l hp
    have b := Internal.cutDiff r hq
    refine ⟨W ⊓ Y,l.trans k,⟨hw,hz⟩,_,diffAdd a b,?_⟩
    rw [map_add,← Internal.res_res E.F k l s,← Internal.res_res E.F j r t,
      e,d,E.localAction l P hp,E.localAction r Q hq,Internal.res_res,Internal.res_res,
      E.add _ _ a b,LinearMap.add_apply]
  smul_mem' := by
    intro c s hs
    rw [← Internal.linearScalar E]
    exact stable v hs (timesD _)

def pre : TopCat.Presheaf Vec T where
  obj U := ModuleCat.of ℂ (part v U.unop)
  map f := ModuleCat.ofHom (((restrict E.F (leOfHom f.unop)).hom.comp
    (part v _).subtype).codRestrict (part v _) (fun s => shrink v s.property _))
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact Subtype.ext (Internal.res_id E.F _)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact Subtype.ext (Internal.res_res E.F _ _ _).symm

def sheaf : Sh T := by
  refine ⟨pre v,?_⟩
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι D f hf
  let g : ∀ i, Sec E.F (D i) := fun i => (show part v (D i) from f i).val
  have hg : TopCat.Presheaf.IsCompatible E.F.obj D g :=
    fun i j => congrArg (fun u : part v (D i ⊓ D j) => u.val) (hf i j)
  obtain ⟨s,hs,uniq⟩ := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mp
    E.F.property D g hg
  have mem : s ∈ part v (iSup D) := by
    intro y hy
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hy
    obtain ⟨W,k,hw,P,hp,e⟩ := (show part v (D i) from f i).property y hi
    refine ⟨W,k.trans (le_iSup D i),hw,P,hp,?_⟩
    rw [← Internal.res_res E.F (le_iSup D i) k]
    exact (congrArg (restrict E.F k) (hs i)).trans e
  refine ⟨⟨s,mem⟩,fun i => Subtype.ext (hs i),?_⟩
  intro t ht
  exact Subtype.ext (uniq (show part v (iSup D) from t).val fun i =>
    congrArg (fun u : part v (D i) => u.val) (ht i))

def scalar (U : Opens T) : Sec O.F U →ₗ[ℂ] Module.End ℂ (part v U) where
  toFun g := ((E.mul g).comp (part v U).subtype).codRestrict _ (fun s => stableMul v s.property g)
  map_add' f g := LinearMap.ext fun s => Subtype.ext (by
    change E.mul (f+g) s.val = E.mul f s.val + E.mul g s.val
    rw [map_add]; rfl)
  map_smul' c g := LinearMap.ext fun s => Subtype.ext (by
    change E.mul (c • g) s.val = c • E.mul g s.val
    rw [map_smul]; rfl)

def sub : OModule O where
  F := sheaf v
  mul := scalar v _
  unit U := LinearMap.ext fun s => Subtype.ext (LinearMap.congr_fun (E.unit U)
    (show part v U from s).val)
  product {U} f g := LinearMap.ext fun s => Subtype.ext (LinearMap.congr_fun (E.product f g)
    (show part v U from s).val)
  natural {U _V} j f s := Subtype.ext (E.natural j f (show part v U from s).val)

def incl : (sub v).F ⟶ E.F where
  hom := {
    app U := ModuleCat.ofHom (part v U.unop).subtype
    naturality := by intros; rfl }


variable {X : Space} [Fact (good X)] {B : AnalyticFunctor} {H : Functions (An X)}
  {M : LeftModule X} {r : RegularMap X B H} {N : DModule H}
  (a : AnalyticD.Comparison r M N.toOModule) (w : Sec N.F ⊤)

def factors (h : ∀ U V (j : Above X V U) s, localOrbit w V (a.pull j s)) :
    AnalyticD.Comparison r M (sub w) where
  pull {U V} j := {
    toFun s := (⟨a.pull j s,h U V j s⟩ : part w V)
    map_zero' := Subtype.ext (map_zero _)
    map_add' s t := Subtype.ext (map_add _ s t) }
  scalar j f s := Subtype.ext (a.scalar j f s)
  natural j k i l s := Subtype.ext (a.natural j k i l s)

lemma allSections (ha : ScalarExtension a)
    (h : ∀ U V (j : Above X V U) s, localOrbit w V (a.pull j s))
    (V : Opens (An X)) (s : Sec N.F V) : localOrbit w V s := by
  obtain ⟨f,hf,_⟩ := ha _ (factors a w h)
  have eq : f ≫ incl w = 𝟙 N.F := by
    apply (ha N.toOModule a).unique
    · constructor
      · intro W g t
        exact congrArg (fun u : part w W => u.val) (hf.1 W g t)
      · intro U W j t
        exact congrArg (fun u : part w W => u.val) (hf.2 U W j t)
    · exact ⟨fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  have e : (show part w V from f.hom.app (op V) s).val = s :=
    congrArg (fun g : N.F ⟶ N.F => g.hom.app (op V) s) eq
  exact e ▸ (show part w V from f.hom.app (op V) s).property

def compatible : Prop :=
  ∀ U V (j : Above X V U) (P : Op X U), AlgebraicField P →
    ∃ Q : Operator H V, VectorField Q ∧ ∀ s, a.pull j (M.act P s) = N.act Q (a.pull j s)

lemma pullOp {U : X.left.Opens} {V : Opens (An X)} (j : Above X V U)
    (hc : compatible a) {m : ℕ} {b : Fin m → Op X U}
    (hn : DOP01.normal b) (hb : ∀ i, AlgebraicField (b i))
    (P : Op X U) (hp : P ∈ operators X U) (s : Sections M U)
    (hs : localOrbit w V (a.pull j s)) : localOrbit w V (a.pull j (M.act P s)) := by
  let goodOp := fun A : Op X U => A ∈ operators X U ∧
    ∀ t, localOrbit w V (a.pull j t) → localOrbit w V (a.pull j (M.act A t))
  have f (g : Γ(X.left,U)) : goodOp (mult g) := by
    refine ⟨multD _,fun t ht => ?_⟩
    rw [M.functions,a.scalar]
    exact stableMul w ht _
  let S : Subsemiring (Op X U) := {
    carrier := {A | goodOp A}
    zero_mem' := by rw [← zeroMult]; exact f _
    one_mem' := by rw [← oneMult]; exact f _
    add_mem' := by
      intro A B p q
      refine ⟨(sumD p.1 q.1).1,fun t ht => ?_⟩
      rw [M.add _ _ p.1 q.1,endAdd,map_add]
      exact (part w V).add_mem (p.2 _ ht) (q.2 _ ht)
    mul_mem' := by
      intro A B p q
      refine ⟨prodD p.1 q.1,fun t ht => ?_⟩
      rw [M.comp _ _ p.1 q.1,endMul]
      exact p.2 _ (q.2 _ ht) }
  have d (i : Fin m) : b i ∈ S := by
    obtain ⟨Q,q,e⟩ := hc U V j _ (hb i)
    refine ⟨fieldD (hb i),fun t ht => ?_⟩
    rw [e]
    exact stable w ht (vectorD q)
  exact (genAlg hn S f d P hp).2 s hs

lemma aboveTop (X : Space) : Above X ⊤ ⊤ := fun _ => trivial

def preimage (X : Space) (U : X.left.Opens) : Opens (An X) :=
  ⟨underlying (X := X) ⁻¹' (U : Set X.left),
   U.isOpen.preimage (ComplexPoints.Holomorphic.underlying_continuous X)⟩

lemma cyclicPull {n : ℕ} (hs : SmoothVariety X) (hd : SmoothOfRelativeDimension n X.hom)
    (hc : compatible a) (u : Sections M ⊤)
    (gen : ∀ W : X.left.Opens, ∀ z ∈ W, ∀ s : Sections M W,
      ∃ Y, ∃ l : Y ≤ W, z ∈ Y ∧ ∃ P : Op X Y, P ∈ operators X Y ∧
        rest M l s = M.act P (rest M le_top u))
    (U : X.left.Opens) (V : Opens (An X)) (j : Above X V U) (s : Sections M U) :
    localOrbit (a.pull (aboveTop X) u) V (a.pull j s) := by
  let w := a.pull (aboveTop X) u
  intro y hy
  obtain ⟨W,hw,g,b,_,hb⟩ := SpencerAlgTerms.partial_neighborhood hs hd (underlying (X := X) y)
  have i : U ⊓ W ≤ U := inf_le_left
  obtain ⟨Y,l,hy',P,hp,e⟩ := gen (U ⊓ W) _ ⟨j ⟨y,hy⟩,hw⟩ (rest M i s)
  let Z := V ⊓ preimage X Y
  have yz : y ∈ Z := ⟨hy,hy'⟩
  have k : Z ≤ V := inf_le_left
  have t : Above X Z Y := fun x => x.property.2
  have base : localOrbit w Z (a.pull t (rest M le_top u)) := by
    rw [← a.natural (aboveTop X) t le_top le_top]
    apply orbitOf w (P := times H (H.one Z)) (timesD _)
    rw [N.functions,N.unit]; rfl
  have q := hb Y (l.trans inf_le_right)
  have d := pullOp a w t hc q.1 (fun i => Extension.algOfTan (q.2.1.1 i)) P hp _ base
  have r : rest M (l.trans i) s = rest M l (rest M i s) := by
    unfold rest
    rw [← ConcreteCategory.comp_apply,← M.M.presheaf.map_comp]
    rfl
  rw [← e,← r,← a.natural j t (l.trans i) k] at d
  obtain ⟨L,o,hL,R,hR,hr⟩ := d y yz
  exact ⟨L,o.trans k,hL,R,hR,(Internal.res_res _ k o _).symm.trans hr⟩

lemma originId : origin.hom = 𝟙 (Spec (CommRingCat.of ℂ)) := by
  change Spec.map (𝟙 (CommRingCat.of ℂ)) = _
  exact Spec.map_id _

lemma closedPointMap (p : Points X) : IsClosedImmersion (p : origin ⟶ X).left := by
  have : IsSeparated X.hom := (Fact.out : good X).2.2
  have : IsClosedImmersion ((p : origin ⟶ X).left ≫ X.hom) := by
    rw [Over.w,originId]
    exact inferInstanceAs (IsClosedImmersion (𝟙 (Spec (CommRingCat.of ℂ))))
  exact IsClosedImmersion.of_comp _ X.hom

lemma pointClosed (p : Points X) : IsClosed ({underlying p} : Set X.left) := by
  have := closedPointMap p
  have e : Set.range (p : origin ⟶ X).left = {underlying p} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      have h : x = IsLocalRing.closedPoint ℂ := @Subsingleton.elim (PrimeSpectrum ℂ) _ _ _
      rw [h]; rfl
    · rintro rfl
      exact ⟨_,rfl⟩
  rw [← e]
  exact (p : origin ⟶ X).left.isClosedEmbedding.isClosed_range


open Scheme.IdealSheafData in
lemma pointInj : Function.Injective (underlying (X := X)) := by
  intro p q e
  let f := (p : origin ⟶ X).left
  let g := (q : origin ⟶ X).left
  have : IsClosedImmersion f := closedPointMap p
  have : IsClosedImmersion g := closedPointMap q
  have sub : g.ker.support ≤ f.ker.support := by
    change (g.ker.support : Set X.left) ⊆ (f.ker.support : Set X.left)
    rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker]
    apply closure_mono
    rintro _ ⟨x,rfl⟩
    have h : x = IsLocalRing.closedPoint ℂ := @Subsingleton.elim (PrimeSpectrum ℂ) _ _ _
    rw [h]
    exact ⟨_,e⟩
  have le : f.ker ≤ g.ker := by
    have h := le_support_iff_le_vanishingIdeal.mp sub
    rw [vanishingIdeal_support] at h
    intro U
    have l := h U
    rw [radical_ideal,Scheme.Hom.ker_apply g] at l
    rw [Scheme.Hom.ker_apply g]
    intro t ht
    obtain ⟨m,hm⟩ := l ht
    rw [RingHom.mem_ker,map_pow] at hm
    have : AlgebraicGeometry.IsReduced origin.left :=
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of ℂ)))
    exact IsNilpotent.eq_zero ⟨m,hm⟩
  let i := IsClosedImmersion.lift f g le
  have r : i ≫ f = g := IsClosedImmersion.lift_fac _ _ _
  have fp : f ≫ X.hom = 𝟙 (Spec (CommRingCat.of ℂ)) := (Over.w _).trans originId
  have gq : g ≫ X.hom = 𝟙 (Spec (CommRingCat.of ℂ)) := (Over.w _).trans originId
  have ii : i = 𝟙 origin.left := by
    have h := congrArg (fun k => k ≫ X.hom) r
    rw [Category.assoc,fp,gq] at h
    exact (Category.comp_id i).symm.trans h
  rw [ii,Category.id_comp] at r
  exact Over.OverMorphism.ext r

lemma genAll {p : Points X} (h : IsDelta p M) (u : Sections M ⊤)
    (gen : ∀ W : X.left.Opens, underlying p ∈ W → ∀ s : Sections M W,
      ∃ Y, ∃ l : Y ≤ W, underlying p ∈ Y ∧ ∃ P ∈ operators X Y,
        rest M l s = M.act P (rest M le_top u))
    (W : X.left.Opens) (z : X.left) (hz : z ∈ W) (s : Sections M W) :
    ∃ Y, ∃ l : Y ≤ W, z ∈ Y ∧ ∃ P ∈ operators X Y,
        rest M l s = M.act P (rest M le_top u) := by
  by_cases e : z = underlying p
  · subst z; exact gen W hz s
  let Z : X.left.Opens := ⟨{underlying p}ᶜ,(pointClosed p).isOpen_compl⟩
  have := h.1 (W ⊓ Z) (fun t => t.2 rfl)
  exact ⟨W ⊓ Z,inf_le_left,⟨hz,e⟩,_,multD 0,Subsingleton.elim _ _⟩

lemma supported {p : Points X} (h : IsDelta p M) (u : Sections M ⊤)
    (gen : ∀ V s, localOrbit (a.pull (aboveTop X) u) V s)
    (V : Opens (An X)) (hv : p ∉ V) : Subsingleton (Sec N.F V) := by
  let Z : X.left.Opens := ⟨{underlying p}ᶜ,(pointClosed p).isOpen_compl⟩
  have := h.1 Z (fun t => t rfl)
  have j : Above X V Z := fun y t => hv ((pointInj t : y.val = p) ▸ y.property)
  have zero : restrict N.F (show V ≤ ⊤ from le_top) (a.pull (aboveTop X) u) = 0 := by
    rw [a.natural _ j le_top le_top,Subsingleton.elim (rest M (show Z ≤ ⊤ from le_top) u) 0,
      map_zero]
  have van (s : Sec N.F V) : s = 0 := by
    apply TopCat.Presheaf.IsSheaf.section_ext N.F.property
    intro y hy
    obtain ⟨W,k,hw,P,_,e⟩ := gen V s y hy
    refine ⟨W,k,hw,?_⟩
    change restrict N.F k s = restrict N.F k 0
    rw [e,← Internal.res_res N.F (show V ≤ ⊤ from le_top) k,zero,map_zero,map_zero]
  exact ⟨fun s t => (van s).trans (van t).symm⟩

omit [Fact (good X)] in
lemma fieldUnit {V : Opens (An X)} {Q : Operator H V} (q : VectorField Q) :
    Q ⟨V,show V ≤ V from le_rfl⟩ (H.one V) = 0 := by
  have unit (s : Sec H.F V) : H.mul (H.one V) s = s := by
    apply H.faithful
    rw [H.product,H.unit,one_mul]
  have e := q.2 V le_rfl (H.one V) (H.one V)
  rw [unit,mulComm _ (H.one V),unit] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

lemma analyticCyclic {n : ℕ} {p : Points X} (h : IsDelta p M) (ha : Analytifies n M N) :
    (∀ V : Opens (An X), p ∉ V → Subsingleton (Sec N.F V)) ∧
    ∃ (B : AnalyticFunctor) (_ : Holomorphic X B H) (r : RegularMap X B H)
      (w : Sec N.F ⊤), (∀ V s, localOrbit w V s) ∧
    ∀ U V (j : Above X V U) (hp : p ∈ V) (f : Γ(X.left,U)),
      ¬ IsUnit (X.left.presheaf.germ U _ (j ⟨p,hp⟩) f) →
      N.mul (r.pull j f) (restrict N.F le_top w) = 0 := by
  obtain ⟨hd,hs,B,ho,r,a,ha,ex,law⟩ := ha
  have hc : compatible a := by
    intro U V j P hp
    obtain ⟨Q,hQ⟩ := ex U V j P hp
    refine ⟨Q,hQ.2.1,fun s => ?_⟩
    have e := law U V j P Q hQ (H.one V) s
    rw [fieldUnit hQ.2.1,N.unit,map_zero,LinearMap.zero_apply,zero_add,
      Module.End.one_apply,Module.End.one_apply] at e
    exact e.symm
  obtain ⟨u,hu⟩ := deltaGenerator h
  have gen := allSections a _ ha (cyclicPull a hs hd hc u
    (genAll h u (fun W hw => (hu W hw).2)))
  refine ⟨supported a h u gen,B,ho,r,_,gen,?_⟩
  intro U V j hp f hf
  rw [a.natural _ j le_top le_top,← a.scalar,(hu U (j ⟨p,hp⟩)).1 f hf,map_zero]


lemma originGood : good origin := by
  unfold good
  rw [originId]
  exact ⟨inferInstanceAs (LocallyOfFiniteType (𝟙 base)),
    inferInstanceAs (QuasiCompact (𝟙 base)),inferInstanceAs (IsSeparated (𝟙 base))⟩

lemma originEtale : ∃ j : origin ⟶ A 0, Etale j.left := by
  let j : origin ⟶ A 0 := Over.homMk (AffineSpace.homOfVector origin.hom
    (fun i : Fin 0 => Fin.elim0 i)) (AffineSpace.homOfVector_over _ _)
  have e : j.left ≫ (A 0).hom = 𝟙 (Spec (CommRingCat.of ℂ)) := (Over.w j).trans originId
  have e' : (A 0).hom ≫ j.left = 𝟙 (A 0).left := by
    apply AffineSpace.hom_ext
    · change ((A 0).hom ≫ j.left) ≫ (A 0).hom = 𝟙 _ ≫ (A 0).hom
      rw [Category.assoc,e,Category.id_comp]
      exact Category.comp_id _
    · exact fun i => Fin.elim0 i
  have : IsIso j.left := ⟨(A 0).hom,e,e'⟩
  exact ⟨j,inferInstance⟩

lemma originDetect [Fact (good origin)] (ho : Holomorphic X B H)
    (z : Points origin) (c : (B.O origin).ring z) (hc : (B.O origin).ev z c = 0) :
    c = 0 := by
  obtain ⟨j,hj⟩ := originEtale
  obtain ⟨b,rfl⟩ := (ho.2.2.1 j hj).2 z |>.surjective c
  rw [B.eval_pull] at hc
  obtain ⟨t,ht,rfl⟩ := (B.O (A 0)).realize _ b
  have h : t (push j z) = 0 := by
    apply ((ho.1 0 _).1 t ht).mpr
    apply Filter.Eventually.of_forall
    intro y
    have e : y = push j z := (ComplexPoints.bijective_coords (Fin 0)).1
      (funext fun i => Fin.elim0 i)
    rw [e]
    exact hc
  rw [h,map_zero]

lemma evKernel (ho : Holomorphic X B H) (p : Points X) (c : (B.O X).ring p)
    (hc : (B.O X).ev p c = 0) :
    c ∈ Ideal.map ((B.O X).reg p) (IsLocalRing.maximalIdeal (AlgStalk p)) := by
  let : Fact (good origin) := ⟨originGood⟩
  let i : origin ⟶ X := p
  let z : Points origin := 𝟙 origin
  suffices ∀ d : (B.O X).ring (push i z), (B.O X).ev (push i z) d = 0 →
      d ∈ Ideal.map ((B.O X).reg (push i z)) (IsLocalRing.maximalIdeal (AlgStalk (push i z))) by
    rw [show push i z = p from Category.id_comp i] at this
    exact this c hc
  intro d hd
  have t : d ∈ RingHom.ker (B.pull i z) :=
    originDetect ho z _ ((B.eval_pull i z d).trans hd)
  rw [((ho.2.1 i (closedPointMap p)).2 z).2] at t
  refine Ideal.map_mono ?_ t
  intro b hb
  exact fun h => (IsUnit.map (i.left.stalkMap (underlying z)).hom h).ne_zero hb


open Filter Topology

variable {p : Points X} {V W : Opens (An X)}

lemma repEqual {c : (B.O X).ring p} {f : Sec H.F V} {g : Sec H.F W}
    (a : DopPointScalars.Represents (H := H) B p c f) (b : DopPointScalars.Represents (H := H) B p c g)
    (hv : p ∈ V) (hw : p ∈ W) :
    ∃ Z, ∃ i : Z ≤ V, ∃ j : Z ≤ W, p ∈ Z ∧ restrict H.F i f = restrict H.F j g := by
  obtain ⟨s,hs,e,u⟩ := a
  obtain ⟨t,ht,d,v⟩ := b
  have eq := (B.O X).detect p (s-t) (((B.O X).sections p).sub_mem hs ht)
    (by rw [Pi.sub_apply,e,d,sub_self])
  obtain ⟨Y,hy,opn,hp⟩ := mem_nhds_iff.mp (eq.and (u.and v))
  let Z : Opens (An X) := (V ⊓ W) ⊓ ⟨Y,opn⟩
  have i : Z ≤ V := inf_le_left.trans inf_le_left
  have j : Z ≤ W := inf_le_left.trans inf_le_right
  refine ⟨Z,i,j,⟨⟨hv,hw⟩,hp⟩,H.faithful _ ?_⟩
  funext y
  obtain ⟨h,r,l⟩ := hy y.property.2
  rw [Pi.sub_apply,sub_eq_zero] at h
  rw [H.natural,H.natural,← r,← l,h]

/-- A positive-order product of vanishing regular factors kills the vacuum.
The localization case uses support at the point. -/
lemma killSmall (hoff : ∀ V : Opens (An X), p ∉ V → Subsingleton (Sec N.F V))
    (hr : ∀ U V (j : Above X V U) (hp : p ∈ V) (f : Γ(X.left,U)),
      ¬ IsUnit (X.left.presheaf.germ U _ (j ⟨p,hp⟩) f) →
      N.mul (r.pull j f) (restrict N.F le_top w) = 0)
    {k : ℕ} {f : Sec H.F V} (h : DopPointScalars.Small p r k f) (hk : 0 < k) :
    N.mul f (restrict N.F le_top w) = 0 := by
  have : T2Space (An X) := ComplexPoints.hausdorff X Fact.out
  induction h with
  | base => omega
  | zero => rw [map_zero]; rfl
  | add _ _ a b => rw [map_add,LinearMap.add_apply,a hk,b hk,add_zero]
  | mul _ _ a => rw [N.product,Module.End.mul_apply,a hk,map_zero]
  | step j hp x hx _ _ =>
    rw [mulComm,N.product,Module.End.mul_apply,hr _ _ j hp x hx,map_zero]
  | localize i hw _ a =>
    apply supportedInj hoff i hw
    rw [N.natural,Internal.res_res,map_zero]
    exact a hk

lemma vacuumOfRegular (ho : Holomorphic X B H)
    (hoff : ∀ V : Opens (An X), p ∉ V → Subsingleton (Sec N.F V))
    (hr : ∀ U V (j : Above X V U) (hp : p ∈ V) (f : Γ(X.left,U)),
      ¬ IsUnit (X.left.presheaf.germ U _ (j ⟨p,hp⟩) f) →
      N.mul (r.pull j f) (restrict N.F le_top w) = 0) :
    Vacuum (T := An X) p N w := by
  have : T2Space (An X) := ComplexPoints.hausdorff X Fact.out
  intro V hp f hf
  obtain ⟨s,hs,e⟩ := ((ho.2.2.2.2.2 V _).mp ⟨f,rfl⟩) ⟨p,hp⟩
  have z : (B.O X).ev p (s p) = 0 := (e.self_of_nhds hp).trans hf
  have mem : s p ∈ DopPointScalars.J B p ^ 1 := by
    rw [pow_one]
    exact evKernel ho p _ z
  obtain ⟨W,hw,g,b,hg⟩ := DopPointScalars.hasSmall (r := r) ho mem
  have a : DopPointScalars.Represents (H := H) B p (s p) f := ⟨s,hs,rfl,e⟩
  obtain ⟨Z,i,j,hz,d⟩ := repEqual a b hp hw
  apply supportedInj hoff i hz
  rw [N.natural,Internal.res_res,d,map_zero]
  exact killSmall w hoff hr (hg.res j hz) Nat.one_pos

theorem modelOfNonzero {n : ℕ} (h : IsDelta p M) (ha : Analytifies n M N)
    (hne : Nontrivial (Sec N.F ⊤)) : PolynomialModel n (T := An X) p N := by
  have : T2Space (An X) := ComplexPoints.hausdorff X Fact.out
  obtain ⟨hoff,B,ho,r,w,gen,hr⟩ := analyticCyclic h ha
  have nz : w ≠ 0 := by
    intro he
    have van (s : Sec N.F ⊤) : s = 0 := by
      obtain ⟨W,k,hw,P,_,e⟩ := gen ⊤ s p trivial
      apply supportedInj hoff k hw
      rw [e,he,map_zero,map_zero]
    obtain ⟨s,t,d⟩ := hne
    exact d ((van s).trans (van t).symm)
  exact polynomialModelOfCyclic hoff (localFrames ha.1 ho p) (vacuumOfRegular w ho hoff hr)
    nz (fun W hw s => gen W s p hw)

end Cyclic
end GeoVolumeTwo.DopPoint
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace GeoVolumeTwo.DopPoint
open Analytification GeoVolumeTwo.Differential AnalyticD Spencer
set_option backward.isDefEq.respectTransparency false
variable {T : TopCat.{0}} {O : Functions T} {U : Opens T} {n : ℕ}
  {M N : DModule O} {p : T}

lemma solutionExists (M : DModule O) (n : ℕ) : ∃ P, Sol n M P := by
  have ops := Internal.operators O
  obtain ⟨J⟩ := SpencerInjectives.existence O ops.add ops.comp ops.res ops.mul (structureSheaf O)
  exact ⟨_,_,_,isStructureSheaf O,⟨J,_,Internal.homComplex M J,⟨Iso.refl _⟩⟩,⟨Iso.refl _⟩⟩

lemma drExists {X : Space} [Fact (good X)] {H : Functions (An X)} (N : DModule H)
    (hs : SmoothVariety X) (hd : SmoothOfRelativeDimension n X.hom)
    {B : AnalyticFunctor} (ho : Holomorphic X B H) : ∃ P, DR n N P := by
  obtain ⟨C,hc⟩ := anResolution X n hs hd B H ho
  obtain ⟨⟨K,hk⟩,e⟩ := computeDR X n hs hd B H ho C hc N
  exact ⟨_,(e K hk _).mpr ⟨Iso.refl _⟩⟩

lemma solutionAway (hoff : ∀ V : Opens T, p ∉ V → Subsingleton (Sec M.F V))
    (h : p ∉ U) {R : Resolution N} {K : CochainComplex (Sh T) ℤ}
    (hk : HomComplex M R K) (i : ℤ) : Subsingleton (Sec (K.X i) U) := by
  obtain ⟨e,inj,_⟩ := hk
  constructor
  intro s t
  apply inj
  funext V
  apply LinearMap.ext
  intro a
  have := hoff V.val (fun hv => h (V.property hv))
  rw [Subsingleton.elim a 0,map_zero,map_zero]

lemma drAway (hoff : ∀ V : Opens T, p ∉ V → Subsingleton (Sec M.F V))
    (h : p ∉ U) {C : Hol.Data O} {K : CochainComplex (Sh T) ℤ}
    (hk : SpencerHom C M K) (q : ℕ) : Subsingleton (Sec (K.X q) U) := by
  obtain ⟨_,e,inj,_⟩ := hk
  constructor
  intro s t
  apply inj
  funext V
  apply LinearMap.ext
  intro a
  have := hoff V.val (fun hv => h (V.property hv))
  exact Subsingleton.elim _ _

namespace DRChart
open SpencerHomComparison
variable {ι : Type} [Fintype ι] {b : ι → Sec M.F U}

def onBasis (N : DModule O) (b : ι → Sec M.F U) :
    Internal.maps M N U →ₗ[ℂ] (ι → Sec N.F U) where
  toFun f i := f.val ⟨U,show U ≤ U from le_rfl⟩ (b i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma onBasisBijective (N : DModule O) (hb : FreeOn M b) :
    Function.Bijective (onBasis N b) := by
  classical
  constructor
  · intro f g e
    apply Subtype.ext
    funext V
    apply LinearMap.ext
    intro s
    obtain ⟨a,⟨ha,rfl⟩,_⟩ := hb _ V.property s
    rw [map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(f.property V.val V.property _).2 _ (ha i),(g.property V.val V.property _).2 _ (ha i)]
    exact congrArg (N.act (a i)) (((f.property U le_rfl (b i)).1 _ V.property).symm.trans
      ((congrArg (restrict N.F V.property) (congrFun e i)).trans
        ((g.property U le_rfl (b i)).1 _ V.property)))
  · intro y
    obtain ⟨f,hf,eq⟩ := hb.extend (Internal.operators O) (B := N) y
    refine ⟨⟨f,hf⟩,?_⟩
    funext i
    have simple (A : DModule O) (z : ι → Sec A.F U) :
        (∑ j, A.act (if j = i then 1 else 0 : Operator O U)
          (restrict A.F (le_refl U) (z j))) = z i := by
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl,← Coordinates.timesUnit,A.functions,A.unit,Internal.res_id]; rfl
      · intro j _ h
        rw [ite_eq_right h,Hol.actionZero]
      · simp
    have h := eq U le_rfl (fun j => if j = i then 1 else 0) (by
      intro j
      split
      · exact (Hol.ringD O U).one_mem
      · exact (Hol.ringD O U).zero_mem)
    rw [simple M b,simple N y] at h
    exact h

variable {C : Hol.Data O} {d : Fin n → Operator O U}

def wedges (C : Hol.Data O) (d : Fin n → Operator O U) (q : ℕ) (I : Hol.Index n q) :=
  C.w (fun i => d (I i))

open Classical in
lemma wedgesFree (h : Hol.Laws C)
    (hd : ∀ V (k : V ≤ U), Hol.BasisOn C (fun i => cut k (d i))) (q : ℕ) :
    FreeOn (C.term q) (wedges C d q) := by
  intro V j s
  have r (I : Hol.Index n q) :
      restrict (C.term q).F j (wedges C d q I) = C.w (fun i => cut j (d (I i))) :=
    h.natural j _ (fun i => (hd U le_rfl).1 (I i))
  simp only [r]
  exact (hd V j).2.2.2 q s

abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℂ

open Classical in
def coefficients (h : Hol.Laws C)
    (hd : ∀ V (k : V ≤ U), Hol.BasisOn C (fun i => cut k (d i)))
    (e : Sec N.F U ≃ₗ[ℂ] Pol n) (q : ℕ) :
    Internal.maps (C.term q) N U ≃ₗ[ℂ] (Hol.Index n q → Pol n) :=
  (LinearEquiv.ofBijective _ (onBasisBijective N (wedgesFree h hd q))).trans
    (LinearEquiv.piCongrRight fun _ => e)

def differential {q : ℕ} (s : Hol.Index n q → Pol n) (I : Hol.Index n (q+1)) : Pol n :=
  ∑ j, (-1 : ℤ)^j.val • (MvPolynomial.X (I j) * s (omitIndex I j))

lemma coefficients_d (h : Hol.Laws C)
    (hd : ∀ V (k : V ≤ U), Hol.BasisOn C (fun i => cut k (d i)))
    (e : Sec N.F U ≃ₗ[ℂ] Pol n)
    (he : ∀ i s, e (N.act (d i) s) = MvPolynomial.X i * e s)
    (q : ℕ) (f : Internal.maps (C.term q) N U) :
    coefficients h hd e (q+1) (Internal.preMap N h q U f) =
      differential (coefficients h hd e q f) := by
  funext I
  let top : Set.Iic U := ⟨U,show U ≤ U from le_rfl⟩
  change e (f.val top (C.d q U (C.w (fun j => d (I j))))) = _
  have a : Hol.BasisOn C d := hd U le_rfl
  have v : ∀ j, VectorField (d (I j)) := fun j => a.1 _
  have c : ∀ i j, Commute (d (I i)) (d (I j)) := fun i j => a.2.1 _ _
  rw [h.formula _ v,Hol.bracketVanish h _ v c,add_zero,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul,map_zsmul,(f.property U le_rfl _).2 _ (vectorD (v j)),he]
  rfl

end DRChart
end GeoVolumeTwo.DopPoint
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace GeoVolumeTwo.DopPoint.DRChart
open AnalyticD Spencer AdvCommAlg.Koszul AdvCommAlg.Koszul.SelfDuality
open AdvCommAlg.Koszul.PolynomialExample
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R : Type} [CommRing R] {n q : ℕ}

lemma termsCommAux (x : List R) (b : Fin n → R) (e : n = x.length)
    (h : ∀ i, x.get (Fin.cast e i) = b i) :
    ∃ F : ∀ k, (Hol.Index n k → R) ≃ₗ[R] (SelfDuality.cochainComplex R x).X k,
      ∀ q (s : Hol.Index n q → R), ((SelfDuality.cochainComplex R x).d q (q+1)).hom (F q s) =
        F (q+1) (fun I => ∑ j, (-1 : ℤ)^j.val • (b (I j) * s (omitIndex I j))) := by
  subst n
  refine ⟨fun k => (DopPointLocalKoszul.wedges x k).constr R,?_⟩
  intro q s
  rw [cochain_differential]
  apply (DopPointLocalKoszul.wedges x (q+1)).ext
  intro I
  erw [LinearMap.comp_apply,DopPointLocalKoszul.diff_wedges,map_sum,Module.Basis.constr_basis]
  simp only [DopPointLocalKoszul.delete_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [map_zsmul,map_smul,Module.Basis.constr_basis,smul_eq_mul]
  exact congrArg (fun r => (-1 : ℤ)^j.val • (r * s (omitIndex I j))) (h _)


abbrev polynomialComplex (n : ℕ) := SelfDuality.cochainComplex (Pol n) (variableList ℂ n)

lemma polynomialCoordinates (n : ℕ) :
    ∃ F : ∀ k, (Hol.Index n k → Pol n) ≃ₗ[Pol n] (polynomialComplex n).X k,
      ∀ q (s : Hol.Index n q → Pol n), ((polynomialComplex n).d q (q+1)).hom (F q s) =
        F (q+1) (differential s) := by
  apply termsCommAux (variableList ℂ n) (fun i : Fin n => MvPolynomial.X i)
    (variableList_length ℂ n).symm
  intro i
  simp [variableList]

abbrev forgetPol (n : ℕ) : ModuleCat.{0} (Pol n) ⥤ Vec :=
  ModuleCat.restrictScalars (algebraMap ℂ (Pol n))

def forgetEquiv (n : ℕ) (M : Type) [AddCommGroup M] [Module (Pol n) M]
    [Module ℂ M] [IsScalarTower ℂ (Pol n) M] :
    (forgetPol n).obj (ModuleCat.of (Pol n) M) ≃ₗ[ℂ] M where
  toFun m := m
  invFun m := m
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c m := IsScalarTower.algebraMap_smul (Pol n) c (show M from m)

lemma polyCohomology (n : ℕ) :
    (∀ q : ℕ, q ≠ n → IsZero ((polynomialComplex n).homology q)) ∧
    Nonempty ((forgetPol n).obj ((polynomialComplex n).homology n) ≅ ModuleCat.of ℂ ℂ) := by
  have reg := variableList_regular ℂ n
  obtain ⟨hz,⟨e⟩⟩ := ext_concentration _ reg
  constructor
  · intro q h
    exact (hz q (by simpa using h)).of_iso (cohomologyExtIso _ _ reg q)
  · rw [variableList_length] at e
    let f := (cohomologyExtIso _ _ reg n).toLinearEquiv.trans e
    refine ⟨(forgetPol n).mapIso f.toModuleIso ≪≫ ?_⟩
    exact (forgetEquiv n (Pol n ⧸ listIdeal (variableList ℂ n))).toModuleIso ≪≫
      (quotientCoefficientsEquiv (A := ℂ) (r := n)).toLinearEquiv.toModuleIso

variable {T : TopCat.{0}} {O : Functions T} {U : Opens T}
    {C : Hol.Data O} {N : DModule O} {d : Fin n → Operator O U}

def sectionComplex (N : DModule O) (h : Hol.Laws C) (U : Opens T) :
    CochainComplex Vec ℕ :=
  CochainComplex.of (fun q => ModuleCat.of ℂ (Internal.maps (C.term q) N U))
    (fun q => ModuleCat.ofHom (Internal.preMap N h q U))
    (fun q => congrArg (fun f : Internal.sheaf (C.term q) N ⟶ Internal.sheaf (C.term (q+2)) N =>
      f.hom.app (Opposite.op U)) (Internal.preSquare h N q))

lemma section_d (N : DModule O) (h : Hol.Laws C) (U : Opens T) (q : ℕ) :
    (sectionComplex N h U).d q (q+1) = ModuleCat.ofHom (Internal.preMap N h q U) := by
  exact CochainComplex.of_d (fun q => ModuleCat.of ℂ (Internal.maps (C.term q) N U))
    (fun q => ModuleCat.ofHom (Internal.preMap N h q U)) q

lemma sectionIso (h : Hol.Laws C)
    (hd : ∀ V (k : V ≤ U), Hol.BasisOn C (fun i => cut k (d i)))
    (e : Sec N.F U ≃ₗ[ℂ] Pol n)
    (he : ∀ i s, e (N.act (d i) s) = MvPolynomial.X i * e s) :
    Nonempty (sectionComplex N h U ≅
      ((forgetPol n).mapHomologicalComplex _).obj (polynomialComplex n)) := by
  obtain ⟨F,hF⟩ := polynomialCoordinates n
  let l (q : ℕ) : (Hol.Index n q → Pol n) ≃ₗ[ℂ] (forgetPol n).obj ((polynomialComplex n).X q) :=
    { toFun := fun s => F q s
      invFun := fun s => (F q).symm s
      left_inv := (F q).left_inv
      right_inv := (F q).right_inv
      map_add' := map_add _
      map_smul' := by
        intro c s
        change F q (c • s) = algebraMap ℂ (Pol n) c • F q s
        rw [← map_smul,IsScalarTower.algebraMap_smul] }
  refine ⟨HomologicalComplex.Hom.isoOfComponents
    (fun q => ((coefficients h hd e q).trans (l q)).toModuleIso) ?_⟩
  rintro q _ rfl
  apply ConcreteCategory.hom_ext
  intro s
  rw [section_d]
  change ((polynomialComplex n).d q (q+1)).hom (F q (coefficients h hd e q s)) =
    F (q+1) (coefficients h hd e (q+1) (Internal.preMap N h q U s))
  rw [hF,coefficients_d h hd e he]

lemma sectionCohomology (h : Hol.Laws C)
    (hd : ∀ V (k : V ≤ U), Hol.BasisOn C (fun i => cut k (d i)))
    (e : Sec N.F U ≃ₗ[ℂ] Pol n)
    (he : ∀ i s, e (N.act (d i) s) = MvPolynomial.X i * e s) :
    (∀ q : ℕ, q ≠ n → IsZero ((sectionComplex N h U).homology q)) ∧
    Nonempty ((sectionComplex N h U).homology n ≅ ModuleCat.of ℂ ℂ) := by
  obtain ⟨a⟩ := sectionIso h hd e he
  let l (q : ℕ) : (sectionComplex N h U).homology q ≅
      (forgetPol n).obj ((polynomialComplex n).homology q) :=
    (HomologicalComplex.homologyFunctor Vec _ q).mapIso a ≪≫
      ((polynomialComplex n).sc q).mapHomologyIso (forgetPol n)
  obtain ⟨hz,⟨top⟩⟩ := polyCohomology n
  exact ⟨fun q hq => ((forgetPol n).map_isZero (hz q hq)).of_iso (l q),⟨l n ≪≫ top⟩⟩

/-- Use the frame-independent Spencer construction to retain the basis
property in *every* chart with commuting coordinate fields. -/
lemma adaptedResolution {X : GeoVolumeTwo.Differential.Space} [Fact (Analytification.good X)]
    {B : Analytification.AnalyticFunctor} {H : Functions (An X)}
    (hs : AlgebraicGeometry.SmoothOfRelativeDimension n X.hom) (ho : Holomorphic X B H) :
    ∃ C : Hol.Data H, Hol.Resolves C n ∧
      ∀ U : Opens (An X), ∀ x : Fin n → Sec H.F U, ∀ b, Frame x b →
        ∀ V (j : V ≤ U), Hol.BasisOn C (fun i => cut j (b i)) := by
  have cov : SpencerHolTerms.Covered H n := by
    intro z
    obtain ⟨U,hz,x,b,t⟩ := Coordinates.holCover hs ho z
    exact ⟨U,hz,b,Hol.chartFrame t⟩
  obtain ⟨A,w,δ,ε,nat,alt,add,bal,formula,lin,rd,ev,al,ra,onto,sq,az,expand⟩ :=
    SpencerHolTerms.exists_terms H n (Hol.closed H) cov
  let L : Hol.Data H := ⟨A,w,δ,ε⟩
  have laws : Hol.Laws L := ⟨nat,alt,add,bal,formula,lin,rd,ev,al,ra,onto,sq,az⟩
  have chart {U : Opens (An X)} {x : Fin n → Sec H.F U} {b : Fin n → Operator H U}
      (t : Coordinates.Chart x b) (V : Opens (An X)) (j : V ≤ U) :
      Hol.BasisOn L (fun i => cut j (b i)) :=
    ⟨(t.sub j).field, HolExtension.commuteFrame (t.sub j),Coordinates.frame (t.sub j),
      expand b (Hol.chartFrame t) V j⟩
  refine ⟨L,Hol.resolve laws ?_,fun _ _ _ a => chart ⟨a.field,a.dual,a.detect⟩⟩
  intro z
  obtain ⟨U,hz,x,b,t⟩ := Coordinates.holCover hs ho z
  exact ⟨U,hz,b,fun V j => ⟨chart t V j,Hol.graded laws (chart t V j)
    (t.sub j).dual (Hol.chartEuler (t.sub j))⟩⟩

theorem localDR {X : GeoVolumeTwo.Differential.Space} [Fact (Analytification.good X)]
    {H : Functions (An X)} {E : DModule H} {M : GeoVolumeTwo.Differential.LeftModule X}
    {p : Analytification.Points X} (hm : IsDelta p M) (ha : Analytifies n M E)
    (hne : Nontrivial (Sec E.F ⊤)) :
    ∃ C : Hol.Data H, ∃ hc : Hol.Resolves C n,
    (∀ P, DR n E P ↔ Nonempty ((DerivedCategory.Q.obj (Internal.complex E hc.1))⟦(n : ℤ)⟧ ≅ P)) ∧
    (∀ V : Opens (An X), p ∉ V → ∀ q, Subsingleton ((sectionComplex E hc.1 V).X q)) ∧
    ∃ U : Opens (An X), p ∈ U ∧ ∀ V : Opens (An X), V ≤ U → p ∈ V →
      (∀ q : ℕ, q ≠ n → IsZero ((sectionComplex E hc.1 V).homology q)) ∧
      Nonempty ((sectionComplex E hc.1 V).homology n ≅ ModuleCat.of ℂ ℂ) := by
  obtain ⟨hoff,⟨U,hu,x,b,t⟩,_,_,_,model⟩ := Cyclic.modelOfNonzero hm ha hne
  obtain ⟨hs,hv,B,ho,_⟩ := ha
  obtain ⟨L,hl,charts⟩ := adaptedResolution hs ho
  have spec := Internal.spencerHom E hl.1
  refine ⟨L,hl,(computeDR X n hv hs B H ho L hl E).2 _ spec,
    fun _ h q => drAway hoff h spec q,U,hu,?_⟩
  intro V j hp
  obtain ⟨e,_,he⟩ := model V hp _ _ (t.smaller j)
  exact sectionCohomology hl.1 (charts V _ _ (t.smaller j)) e he

end GeoVolumeTwo.DopPoint.DRChart
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace GeoVolumeTwo.DopPoint
open AnalyticD Spencer
set_option backward.isDefEq.respectTransparency false
variable {T : TopCat.{0}} [T1Space T] {p : T} {U V : Opens T} {F : Sh T}

abbrev ps (F : Sh T) : TopCat.Presheaf Vec T := F.obj
def Supported (p : T) (F : Sh T) := ∀ V : Opens T, p ∉ V → Subsingleton (Sec F V)

lemma germIso (a : Supported p F) (h : p ∈ U) : IsIso ((ps F).germ U p h) := by
  suffices Function.Bijective ((ps F).germ U p h) from
    (LinearEquiv.ofBijective ((ps F).germ U p h).hom this).toModuleIso.isIso_hom
  constructor
  · intro s t e
    obtain ⟨V,hv,i,j,r⟩ := (ps F).germ_eq p h h s t e
    apply TopCat.Presheaf.IsSheaf.section_ext F.property
    intro y hy
    by_cases eq : y = p
    · subst y
      exact ⟨V,leOfHom i,hv,r⟩
    let W : Opens T := ⟨{p}ᶜ,isClosed_singleton.isOpen_compl⟩
    have := a (U ⊓ W) (fun hp => hp.2 rfl)
    exact ⟨U ⊓ W,inf_le_left,⟨hy,eq⟩,Subsingleton.elim _ _⟩
  · intro t
    obtain ⟨V,hv,s,rfl⟩ := (ps F).exists_germ_eq t
    let W : Opens T := ⟨{p}ᶜ,isClosed_singleton.isOpen_compl⟩
    let d : Bool → Opens T := fun i => if i then U ⊓ V else U ⊓ W
    let k (i : Bool) : d i ≤ U := by cases i <;> exact inf_le_left
    let g : ∀ i, Sec F (d i) := fun i => by
      cases i
      · exact 0
      · exact restrict F (show U ⊓ V ≤ V from inf_le_right) s
    have cv : U ≤ iSup d := by
      intro x hx
      by_cases e : x = p
      · subst x; exact Opens.mem_iSup.mpr ⟨true,h,hv⟩
      · exact Opens.mem_iSup.mpr ⟨false,hx,e⟩
    have cg : TopCat.Presheaf.IsCompatible F.obj d g := by
      intro i j
      cases i <;> cases j
      · rfl
      · have := a (d false ⊓ d true) (fun t => t.1.2 rfl)
        exact Subsingleton.elim _ _
      · have := a (d true ⊓ d false) (fun t => t.2.2 rfl)
        exact Subsingleton.elim _ _
      · rfl
    obtain ⟨u,hu,_⟩ := F.existsUnique_gluing' d U (fun i => homOfLE (k i)) cv g cg
    refine ⟨u,?_⟩
    have m : p ∈ d true := ⟨h,hv⟩
    rw [← (ps F).germ_res_apply (homOfLE (k true)) p m u,hu]
    exact (ps F).germ_res_apply (homOfLE (show U ⊓ V ≤ V from inf_le_right)) p m s

lemma offStalk (a : Supported p F) (x : T) (hx : x ≠ p) :
    IsZero ((stalk x).obj F) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have van (s : (ps F).stalk x) : s = 0 := by
    obtain ⟨V,hv,t,rfl⟩ := (ps F).exists_germ_eq s
    let W : Opens T := ⟨{p}ᶜ,isClosed_singleton.isOpen_compl⟩
    have := a (V ⊓ W) (fun h => h.2 rfl)
    have j : V ⊓ W ≤ V := inf_le_left
    rw [← (ps F).germ_res_apply (homOfLE j) x ⟨hv,hx⟩ t,Subsingleton.elim (restrict F j t) 0,map_zero]
  exact ⟨fun s t => (van s).trans (van t).symm⟩


open Classical StalkSkyscraperPresheafAdjunctionAuxs in
lemma pointSheaf (p : T) (F : Sh T) (a : ∀ x : T, x ≠ p → IsZero ((stalk x).obj F))
    (i : (stalk p).obj F ≅ ModuleCat.of ℂ ℂ) :
    Nonempty (F ≅ skyscraperSheaf p (ModuleCat.of ℂ ℂ)) := by
  let L := ModuleCat.of ℂ ℂ
  let u : F ⟶ skyscraperSheaf p L :=
    ⟨toSkyscraperPresheaf p (𝓕 := ps F) i.hom⟩
  suffices IsIso u from ⟨asIso u⟩
  rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
  intro x
  by_cases h : x = p
  · subst x
    let e := skyscraperPresheafStalkOfSpecializes p L specializes_rfl
    have eq : (TopCat.Presheaf.stalkFunctor Vec p).map u.hom ≫ e.hom = i.hom := by
      apply (ps F).stalk_hom_ext
      intro U hU
      rw [← Category.assoc,TopCat.Presheaf.stalkFunctor_map_germ]
      simp [u,toSkyscraperPresheaf,hU,e]
      erw [germ_skyscraperPresheafStalkOfSpecializes_hom]
      simp
    have : IsIso ((TopCat.Presheaf.stalkFunctor Vec p).map u.hom ≫ e.hom) := eq.symm ▸ i.isIso_hom
    exact IsIso.of_isIso_comp_right _ e.hom
  · have e := skyscraperPresheafStalkOfNotSpecializes p L (y := x)
      (fun s => h s.eq.symm)
    exact isIso_of_source_target_iso_zero _ (a x h).isoZero
      (e ≪≫ terminalIsTerminal.uniqueUpToIso (isZero_zero _).isTerminal)

open DerivedCategory in
lemma toSky (K : CochainComplex (Sh T) ℤ) (n : ℤ)
    (hz : ∀ i, i ≠ n → IsZero (K.homology i))
    (off : ∀ x : T, x ≠ p → IsZero ((stalk x).obj (K.homology n)))
    (top : Nonempty ((stalk p).obj (K.homology n) ≅ ModuleCat.of ℂ ℂ)) :
    Nonempty ((Q.obj K)⟦n⟧ ≅ sky p) := by
  obtain ⟨i⟩ := top
  obtain ⟨b⟩ := pointSheaf p _ off i
  have : (Q.obj K).IsGE n := by
    rw [isGE_Q_obj_iff,CochainComplex.isGE_iff]
    intro j hj
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (hz j hj.ne)
  have : (Q.obj K).IsLE n := by
    rw [isLE_Q_obj_iff,CochainComplex.isLE_iff]
    intro j hj
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (hz j hj.ne')
  obtain ⟨Y,⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (Q.obj K) n
  let j : Y ≅ K.homology n :=
    (singleFunctorCompHomologyFunctorIso (Sh T) n).symm.app Y ≪≫
    (homologyFunctor (Sh T) n).mapIso e.symm ≪≫ (homologyFunctorFactors (Sh T) n).app K
  exact ⟨(shiftFunctor _ n).mapIso (e ≪≫ (singleFunctor (Sh T) n).mapIso (j ≪≫ b)) ≪≫
    ((singleFunctors (Sh T)).shiftIso n 0 n (add_zero _)).app _⟩

open DRChart
variable {O : Functions T} {C : Hol.Data O} {N : DModule O}

omit [T1Space T] in
lemma spencerSupported (a : Supported p N.F) (h : Hol.Laws C) (q : ℕ) :
    Supported p ((Internal.complex N h).X q) :=
  fun _ hw => drAway a hw (Internal.spencerHom N h) q

def germAt (h : Hol.Laws C) (hp : p ∈ U) (q : ℕ) :
    (sectionComplex N h U).X q ⟶ (stalk p).obj ((Internal.complex N h).X q) :=
  (ps ((Internal.complex N h).X q)).germ U p hp

omit [T1Space T] in
lemma germComm (h : Hol.Laws C) (hp : p ∈ U) (q : ℕ) :
    germAt (N := N) h hp q ≫ (stalk p).map ((Internal.complex N h).d q (↑(q+1 : ℕ))) =
    (sectionComplex N h U).d q (q+1) ≫ germAt h hp (q+1) := by
  rw [Internal.delta_eq,section_d]
  exact TopCat.Presheaf.stalkFunctor_map_germ _ _ _ _


lemma stalkComparison (h : Hol.Laws C) (hp : p ∈ U) (a : Supported p N.F) (q : ℕ) :
    Nonempty ((sectionComplex N h U).homology q ≅
      (stalk p).obj ((Internal.complex N h).homology q)) := by
  let K := sectionComplex N h U
  let L := Internal.complex N h
  have unit (j : ℕ) : IsIso (germAt (N := N) h hp j) :=
    germIso (spencerSupported a h j) hp
  have first : ∃ f : K.X (q-1) ⟶ (stalk p).obj (L.X ((q : ℤ)-1)), Epi f ∧
      f ≫ (stalk p).map (L.d ((q : ℤ)-1) q) = K.d (q-1) q ≫ germAt h hp q := by
    cases q with
    | zero =>
      have z := (Internal.spencerHom N h).1 ((↑(0 : ℕ) : ℤ)-1) (by simp)
      have t := (stalk p).map_isZero z
      refine ⟨0,⟨fun _ _ _ => t.eq_of_src _ _⟩,?_⟩
      rw [zero_comp,K.shape _ _ (by simp [ComplexShape.up]),zero_comp]
    | succ q =>
      rw [show (↑(q+1 : ℕ) : ℤ) - 1 = ↑q by omega,Nat.succ_sub_one]
      exact ⟨germAt h hp q,@IsIso.epi_of_iso _ _ _ _ _ (unit q),germComm h hp q⟩
  obtain ⟨f,hf,e⟩ := first
  let A := K.sc' (q-1) q (q+1)
  let B := L.sc' ((q : ℤ)-1) q (↑(q+1 : ℕ))
  let m : A ⟶ B.map (stalk p) := ShortComplex.homMk f (germAt h hp q)
    (germAt h hp (q+1)) e (germComm h hp q)
  have := unit (q+1)
  have : IsIso (ShortComplex.homologyMap m) :=
    ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono' m hf (unit q)
      (inferInstanceAs (Mono (germAt (N := N) h hp (q+1))))
  refine ⟨K.homologyIsoSc' (q-1) q (q+1) ?_ ?_ ≪≫ asIso (ShortComplex.homologyMap m) ≪≫
    B.mapHomologyIso (TopCat.Sheaf.forget Vec T ⋙ TopCat.Presheaf.stalkFunctor Vec p) ≪≫ (stalk p).mapIso
      (L.homologyIsoSc' ((q : ℤ)-1) q (↑(q+1 : ℕ)) ?_ ?_).symm⟩
  all_goals try simp
  cases q <;> simp

lemma offHomology (h : Hol.Laws C) (a : Supported p N.F) (q : ℕ) (x : T) (hx : x ≠ p) :
    IsZero ((stalk x).obj ((Internal.complex N h).homology q)) := by
  let S := (Internal.complex N h).sc q
  exact ((S.map (stalk x)).isZero_homology_of_isZero_X₂
    (offStalk (spencerSupported a h q) x hx)).of_iso (S.mapHomologyIso (TopCat.Sheaf.forget Vec T ⋙ TopCat.Presheaf.stalkFunctor Vec x)).symm

open GeoVolumeTwo.Differential Analytification
theorem normalizedDR {X : Space} [Fact (good X)]
    {H : Functions (An X)} {E : DModule H} {M : LeftModule X}
    {p : Points X} {n : ℕ} (hm : IsDelta p M) (ha : Analytifies n M E)
    (hne : Nontrivial (Sec E.F ⊤)) (P : D (An X)) :
    DR n E P ↔ Nonempty (sky (T := An X) p ≅ P) := by
  have : T2Space (An X) := ComplexPoints.hausdorff X Fact.out
  obtain ⟨L,hL,computed,_,U,hp,hu⟩ := localDR hm ha hne
  obtain ⟨hz,⟨ht⟩⟩ := hu U le_rfl hp
  have a : Supported (T := An X) p E.F := (Cyclic.analyticCyclic hm ha).1
  let K := Internal.complex E hL.1
  have vanish (i : ℤ) (hi : i ≠ n) : IsZero (K.homology i) := by
    cases i with
    | negSucc i =>
      exact (K.sc (.negSucc i)).isZero_homology_of_isZero_X₂
        ((Internal.spencerHom E hL.1).1 (.negSucc i) (by omega))
    | ofNat i =>
      apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr
      intro x
      by_cases e : x = p
      · subst x
        obtain ⟨j⟩ := stalkComparison hL.1 hp a i
        exact (hz i (fun eq => hi (congrArg (fun z : ℕ => (z : ℤ)) eq))).of_iso j.symm
      · exact offHomology hL.1 a i x e
  obtain ⟨j⟩ := stalkComparison hL.1 hp a n
  obtain ⟨e⟩ := toSky K (n : ℤ) vanish (offHomology hL.1 a n) ⟨j.symm ≪≫ ht⟩
  rw [computed]
  exact ⟨fun ⟨f⟩ => ⟨e.symm ≪≫ f⟩,fun ⟨f⟩ => ⟨e ≪≫ f⟩⟩

end GeoVolumeTwo.DopPoint
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace GeoVolumeTwo.DopPoint
open AnalyticD Spencer DerivedCategory
set_option backward.isDefEq.respectTransparency false
variable {T : TopCat.{0}} [T1Space T] {p x : T} {O : Functions T} {E : DModule O}

open scoped ZeroObject in
lemma shiftedAway {P : D T} (K : CochainComplex (Sh T) ℤ)
    (n : ℤ) (e : (Q.obj K)⟦n⟧ ≅ P) (h : ∀ i, Supported p (K.X i)) (hx : x ≠ p) :
    HasStalk x P 0 := by
  let L := ((stalk x).mapHomologicalComplex (ComplexShape.up ℤ)).obj (K⟦n⟧)
  have z : IsZero L := by
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.Hom.ext
    funext i
    exact (offStalk (h (i+n)) x hx).eq_of_src _ _
  exact ⟨K⟦n⟧,⟨(Q.commShiftIso n).app K ≪≫ e⟩,⟨(Q.map_isZero z).isoZero⟩⟩

open scoped ZeroObject in
lemma solStalkAway (a : Supported p E.F) {n : ℕ} {P : D T} (h : Sol n E P) (hx : x ≠ p) :
    HasStalk x P 0 := by
  obtain ⟨B,A,_,⟨R,K,hk,⟨e⟩⟩,⟨f⟩⟩ := h
  exact shiftedAway K n ((shiftFunctor _ (n : ℤ)).mapIso e ≪≫ f)
    (fun i _ hv => solutionAway a hv hk i) hx

open GeoVolumeTwo.Differential Analytification
open scoped ZeroObject in
theorem stalkAway {X : Space} [Fact (good X)] {n : ℕ}
    {H : Functions (An X)} {N : DModule H} {M : LeftModule X}
    {p x : Points X} (hm : IsDelta p M) (ha : Analytifies n M N)
    (hx : x ≠ p) (P : D (An X)) (h : DR n N P ∨ Sol n N P) :
    HasStalk (T := An X) x P 0 := by
  have : T2Space (An X) := ComplexPoints.hausdorff X Fact.out
  have a : Supported (T := An X) p N.F := (Cyclic.analyticCyclic hm ha).1
  rcases h with h|h
  · obtain ⟨hd,hs,B,ho,_⟩ := ha
    obtain ⟨C,hc⟩ := anResolution X n hs hd B H ho
    obtain ⟨e⟩ := ((computeDR X n hs hd B H ho C hc N).2 _
      (Internal.spencerHom N hc.1) P).mp h
    apply shiftedAway _ _ e _ hx
    rintro (q|q)
    · exact spencerSupported a hc.1 q
    · intro U _
      have z := (Internal.spencerHom N hc.1).1 (.negSucc q) (by omega)
      exact ⟨fun s t => (SpencerHomComparison.zero_sections z U s).trans
        (SpencerHomComparison.zero_sections z U t).symm⟩
  · exact solStalkAway a h hx
end GeoVolumeTwo.DopPoint

/- The algebraic delta module is supported at the closed point. Take the
direct limit over shrinking neighbourhoods, and quotient by the images
of the local left ideals. Equality in the direct limit lets us test ideal
membership after a single further restriction. -/
namespace GeoVolumeTwo.DopPoint.GermQuotient
variable {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  {A : ι → Type} [∀ i, Ring (A i)] (f : ∀ i j : ι, i ≤ j → A i →+* A j)
  [DirectedSystem A (f · · ·)]

structure Relations where
  atIndex (i : ι) : AddSubgroup (A i)
  left : ∀ i (r s : A i), s ∈ atIndex i → r*s ∈ atIndex i
  down : ∀ i j (h : i ≤ j) s, s ∈ atIndex i → f i j h s ∈ atIndex j

variable {f} (I : Relations f)
abbrev germ (f : ∀ i j : ι, i ≤ j → A i →+* A j) [DirectedSystem A (f · · ·)] (i : ι) :=
  DirectLimit.Ring.of A f i

lemma changeIndex {i j : ι} (h : i ≤ j) (P : A i) :
    germ f j (f i j h P) = germ f i P := DirectLimit.Ring.of_f h P

lemma represent (a : DirectLimit A f) : ∃ i s, a = germ f i s :=
  DirectLimit.exists_eq_mk f a

def ideal : Submodule (DirectLimit A f) (DirectLimit A f) where
  carrier := {x | ∃ i, ∃ s ∈ I.atIndex i, x = germ f i s}
  zero_mem' := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i,0,(I.atIndex i).zero_mem,(map_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨i,s,hs,rfl⟩ ⟨j,t,ht,rfl⟩
    obtain ⟨k,u,v⟩ := exists_ge_ge i j
    refine ⟨k,_,(I.atIndex k).add_mem (I.down i k u s hs) (I.down j k v t ht),?_⟩
    rw [map_add,changeIndex,changeIndex]
  smul_mem' := by
    rintro x _ ⟨j,t,ht,rfl⟩
    obtain ⟨i,s,rfl⟩ := represent x
    obtain ⟨k,u,v⟩ := exists_ge_ge i j
    refine ⟨k,_,I.left k (f i k u s) _ (I.down j k v t ht),?_⟩
    rw [smul_eq_mul,map_mul,changeIndex,changeIndex]

lemma mem_ideal (i : ι) (s : A i) :
    germ f i s ∈ ideal I ↔ ∃ j, ∃ h : i ≤ j, f i j h s ∈ I.atIndex j := by
  constructor
  · rintro ⟨j,t,ht,e⟩
    have g : (DirectLimit.setoid f).r ⟨i,s⟩ ⟨j,t⟩ := Quotient.exact e
    obtain ⟨k,u,v,r⟩ := g
    exact ⟨k,u,r.symm ▸ I.down j k v t ht⟩
  · rintro ⟨j,h,hs⟩
    exact ⟨j,_,hs,(changeIndex h s).symm⟩

end GeoVolumeTwo.DopPoint.GermQuotient
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace GeoVolumeTwo.DopPoint.PointModule
open GeoVolumeTwo.Differential
set_option backward.isDefEq.respectTransparency false
variable {X : Space} {R : Type} [Ring R] (z : X.left) (E : Type) [AddCommGroup E] [Module R E]

structure Scalars (z : X.left) (R : Type) [Ring R] where
  toRing : ∀ U : X.left.Opens, z ∈ U → Γ(X.left,U) →+* R
  compat : ∀ {U V : X.left.Opens} (h : V ≤ U) (hv : z ∈ V) (f : Γ(X.left,U)),
    toRing V hv (X.left.presheaf.map (homOfLE h).op f) = toRing U (h hv) f

variable {z} (a : Scalars z R)

def sections (_a : Scalars z R) (E : Type) (U : X.left.Opens) := (PLift (z ∈ U) → E)

instance sectionsAdd (U : X.left.Opens) : AddCommGroup (sections a E U) :=
  inferInstanceAs (AddCommGroup (PLift (z ∈ U) → E))

instance sectionsModule (U : X.left.Opens) : Module Γ(X.left,U) (sections a E U) where
  smul f s := fun h => (a.toRing U h.down f) • s h
  one_smul s := funext fun h => by change a.toRing U h.down 1 • s h = s h; rw [map_one,one_smul]
  mul_smul f g s := funext fun h => by
    change a.toRing U h.down (f*g) • s h = a.toRing U h.down f • (a.toRing U h.down g • s h)
    rw [map_mul,mul_smul]
  smul_zero f := funext fun h => smul_zero (a.toRing U h.down f)
  smul_add f s t := funext fun h => smul_add (a.toRing U h.down f) (s h) (t h)
  add_smul f g s := funext fun h => by
    change a.toRing U h.down (f+g) • s h = a.toRing U h.down f • s h + a.toRing U h.down g • s h
    rw [map_add,add_smul]
  zero_smul s := funext fun h => by change a.toRing U h.down 0 • s h = 0; rw [map_zero,zero_smul]

def pre : X.left.PresheafOfModules where
  obj U := ModuleCat.of Γ(X.left,U.unop) (sections a E U.unop)
  map {U V} g := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (X.left.presheaf.map g).hom).obj
      (ModuleCat.of Γ(X.left,V.unop) (sections a E V.unop)))
    { toFun := fun s h => s ⟨g.unop.le h.down⟩
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro f s
        funext h
        change a.toRing U.unop (g.unop.le h.down) f • s ⟨g.unop.le h.down⟩ =
          a.toRing V.unop h.down (X.left.presheaf.map g f) • s ⟨g.unop.le h.down⟩
        exact congrArg (fun r : R => r • s ⟨g.unop.le h.down⟩) (a.compat g.unop.le h.down f).symm }
  map_id _ := rfl
  map_comp _ _ := rfl

def sheaf : X.left.Modules := by
  refine ⟨pre E a,?_⟩
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := X.left.toTopCat)
    (pre E a).presheaf).mpr
  intro ι O s c
  let b : ∀ i, PLift (z ∈ O i) → E := s
  have agree (i j : ι) (hi : z ∈ O i) (hj : z ∈ O j) : b i ⟨hi⟩ = b j ⟨hj⟩ :=
    congrFun (show (fun h : PLift (z ∈ O i ⊓ O j) => b i ⟨h.down.1⟩) = fun h => b j ⟨h.down.2⟩ from c i j) ⟨⟨hi,hj⟩⟩
  let t : PLift (z ∈ iSup O) → E := fun h => b (Opens.mem_iSup.mp h.down).choose
    ⟨(Opens.mem_iSup.mp h.down).choose_spec⟩
  refine ⟨t,fun i => funext fun hi => agree _ i (Opens.mem_iSup.mp ((le_iSup O i) hi.down)).choose_spec hi.down,?_⟩
  intro u hu
  funext h
  let i := (Opens.mem_iSup.mp h.down).choose
  have hi : z ∈ O i := (Opens.mem_iSup.mp h.down).choose_spec
  exact congrFun (show (fun e : PLift (z ∈ O i) => (show PLift (z ∈ iSup O) → E from u) ⟨(le_iSup O i) e.down⟩)
    = b i from hu i) ⟨hi⟩

end GeoVolumeTwo.DopPoint.PointModule
namespace GeoVolumeTwo.DopPoint.AlgebraicPoint
open GeoVolumeTwo.Differential Spencer DOP01 Analytification GermQuotient
set_option backward.isDefEq.respectTransparency false
variable (X : Space) (z : X.left)
abbrev N := (OpenNhdsOf z)ᵒᵈ
abbrev baseOpen (i : N X z) : X.left.Opens := (OrderDual.ofDual i).toOpens
abbrev idx {U : X.left.Opens} (hz : z ∈ U) : N X z := OrderDual.toDual (⟨U,hz⟩ : OpenNhdsOf z)
abbrev A (i : N X z) := ↥(Alg.ringD X (baseOpen X z i))
def down (i j : N X z) (h : i ≤ j) : A X z i →+* A X z j where
  toFun P := ⟨res (show baseOpen X z j ≤ baseOpen X z i from h) P.val,SpencerAlgTerms.restrict_mem _ P.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
instance system : DirectedSystem (A X z) (down X z · · ·) where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

def bad {U : X.left.Opens} (hv : z ∈ U) := AddSubgroup.closure {R : Op X U | ∃ Q ∈ operators X U,
  ∃ f : Γ(X.left,U), ¬ IsUnit (X.left.presheaf.germ U z hv f) ∧ R = Q * mult f}

lemma leftBad {U : X.left.Opens} (hv : z ∈ U) {P Q : Op X U} (hp : P ∈ operators X U)
    (hq : Q ∈ bad X z hv) : P * Q ∈ bad X z hv := by
  unfold bad at hq
  induction hq using AddSubgroup.closure_induction with
  | mem s hs =>
    obtain ⟨R,hR,f,hf,rfl⟩ := hs
    exact AddSubgroup.subset_closure ⟨P*R,prodD hp hR,f,hf,(mul_assoc _ _ _).symm⟩
  | zero => rw [mul_zero]; exact (bad X z hv).zero_mem
  | add a b _ _ ha hb => rw [mul_add]; exact (bad X z hv).add_mem ha hb
  | neg a _ ha => rw [show P * -a = -(P*a) from mul_neg P a]; exact (bad X z hv).neg_mem ha

lemma downBad {U V : X.left.Opens} (h : V ≤ U) (hv : z ∈ V) {Q : Op X U}
    (hq : Q ∈ bad X z (h hv)) : res h Q ∈ bad X z hv := by
  unfold bad at hq
  induction hq using AddSubgroup.closure_induction with
  | mem s hs =>
    obtain ⟨R,hR,f,hf,rfl⟩ := hs
    refine AddSubgroup.subset_closure ⟨res h R,SpencerAlgTerms.restrict_mem h hR,rs h f,?_,?_⟩
    · unfold rs
      rwa [X.left.presheaf.germ_res_apply (homOfLE h) z hv f]
    · rw [← SpencerAlgTerms.res_mult]; rfl
  | zero => exact (bad X z hv).zero_mem
  | add a b _ _ ha hb => exact (bad X z hv).add_mem ha hb
  | neg a _ ha => exact (bad X z hv).neg_mem ha

def rel : Relations (down X z) where
  atIndex i := (bad X z (OrderDual.ofDual i).mem).comap
    (Alg.ringD X (baseOpen X z i)).subtype.toAddMonoidHom
  left _i r _s hs := leftBad X z _ r.property hs
  down i j h _s hs := downBad X z (show baseOpen X z j ≤ baseOpen X z i from h) _ hs
abbrev D := DirectLimit (A X z) (down X z)
local instance dr : Ring (D X z) := inferInstanceAs (Ring (DirectLimit (A X z) (down X z)))
local instance da : AddCommGroup (D X z) := (dr X z).toAddCommGroup
abbrev Q := D X z ⧸ ideal (rel X z)
local instance qa : AddCommGroup (Q X z) := inferInstanceAs (AddCommGroup (D X z ⧸ ideal (rel X z)))
local instance qm : Module (D X z) (Q X z) := inferInstanceAs (Module (D X z) (D X z ⧸ ideal (rel X z)))

def coeff (U : X.left.Opens) : Γ(X.left,U) →+* ↥(Alg.ringD X U) where
  toFun f := ⟨mult f,multD f⟩
  map_zero' := Subtype.ext zeroMult
  map_one' := Subtype.ext oneMult
  map_add' f g := by
    apply Subtype.ext
    funext W
    apply AddMonoidHom.ext
    intro t
    change rs W.property (f+g) * t = rs W.property f * t + rs W.property g * t
    rw [map_add,add_mul]
  map_mul' f g := by
    apply Subtype.ext
    funext W
    apply AddMonoidHom.ext
    intro t
    change rs W.property (f*g) * t = rs W.property f * (rs W.property g * t)
    rw [map_mul,mul_assoc]

def scalars : PointModule.Scalars (X:=X) z (D X z) where
  toRing U h := (germ (down X z) (idx X z h)).comp (coeff X U)
  compat {U V} h hv f := by
    apply Eq.trans _ (changeIndex (f := down X z)
      (show idx X z (h hv) ≤ idx X z hv from h) (coeff X U f))
    exact congrArg (germ (down X z) (idx X z hv)) (Subtype.ext (SpencerAlgTerms.res_mult h f).symm)

abbrev S (U : X.left.Opens) := PointModule.sections (scalars X z) (Q X z) U

open Classical in
def act {U : X.left.Opens} (P : Op X U) : AddMonoid.End (S X z U) :=
  if hp : P ∈ operators X U then
    { toFun := fun s e => germ (down X z) (idx X z e.down) ⟨P,hp⟩ • s e
      map_zero' := funext fun _e => smul_zero _
      map_add' := fun s t => funext fun e => smul_add _ (s e) (t e) }
  else 0

lemma act_apply {U : X.left.Opens} {P : Op X U} (hp : P ∈ operators X U)
    (s : S X z U) (e : PLift (z ∈ U)) :
    act X z P s e = germ (down X z) (idx X z e.down) ⟨P,hp⟩ • s e := by
  unfold act
  rw [dite_eq_left hp]
  rfl

private lemma act_add {B R E : Type} [Ring B] [Ring R] [AddCommGroup E] [Module R E]
    (g : B →+* R) (p q : B) (e : E) : g (p+q) • e = g p • e + g q • e := by
  rw [map_add,add_smul]

private lemma act_mul {B R E : Type} [Ring B] [Ring R] [AddCommGroup E] [Module R E]
    (g : B →+* R) (p q : B) (e : E) : g (p*q) • e = g p • (g q • e) := by
  rw [map_mul,mul_smul]

private lemma quotient_action {R : Type} [Ring R] (I : Submodule R R) (r : R) :
    r • I.mkQ 1 = I.mkQ r := by rw [← map_smul,smul_eq_mul,mul_one]

private lemma vanishes {R : Type} [Ring R] (I : Submodule R R) (r : R) :
    I.mkQ r = 0 ↔ r ∈ I := Submodule.Quotient.mk_eq_zero I

set_option maxHeartbeats 650000 in
def delta : LeftModule X where
  M := PointModule.sheaf (Q X z) (scalars X z)
  act := act X z
  outside P hp := by unfold act; rw [dite_eq_right hp]
  add {U} P R hp hr := by
    apply AddMonoidHom.ext
    intro s
    funext e
    change act X z (P+R) s e = act X z P s e + act X z R s e
    rw [act_apply X z (sumD hp hr).1, act_apply X z hp, act_apply X z hr]
    exact act_add (germ (down X z) (idx X z e.down)) ⟨P,hp⟩ ⟨R,hr⟩ ((show S X z U from s) e)
  comp {U} P R hp hr := by
    apply AddMonoidHom.ext
    intro s
    funext e
    change act X z (P*R) s e = act X z P (act X z R s) e
    rw [act_apply X z (prodD hp hr), act_apply X z hp, act_apply X z hr]
    exact act_mul (germ (down X z) (idx X z e.down)) ⟨P,hp⟩ ⟨R,hr⟩ ((show S X z U from s) e)
  functions f s := funext fun e => act_apply X z (multD f) s e
  natural {U V} h P hp s := by
    funext e
    change act X z P s ⟨h e.down⟩ = act X z (res h P) (fun t => (show S X z U from s) ⟨h t.down⟩) e
    rw [act_apply X z hp,act_apply X z (SpencerAlgTerms.restrict_mem h hp)]
    exact congrArg (fun r : D X z => r • (show S X z U from s) ⟨h e.down⟩)
      (changeIndex (f := down X z) (show idx X z (h e.down) ≤ idx X z e.down from h) ⟨P,hp⟩).symm

def v : Sections (delta X z) ⊤ := fun _ => (ideal (rel X z)).mkQ 1

lemma generate {U : X.left.Opens} {P : Op X U} (hp : P ∈ operators X U) (e : PLift (z ∈ U)) :
    (show S X z U from (delta X z).act P (rest (delta X z) le_top (v X z))) e =
      (ideal (rel X z)).mkQ (germ (down X z) (idx X z e.down) ⟨P,hp⟩) := by
  apply (act_apply X z hp (fun _ => (ideal (rel X z)).mkQ 1) e).trans
  exact quotient_action (ideal (rel X z)) _

set_option maxHeartbeats 650000 in
theorem existsDelta (p : Points X) : ∃ M : LeftModule X, IsDelta p M := by
  let w := underlying p
  refine ⟨delta X w,fun U h => ⟨fun a b => funext fun e => False.elim (h e.down)⟩,v X w,?_⟩
  intro U hu
  constructor
  · intro s
    obtain ⟨a,ha⟩ := (ideal (rel X w)).mkQ_surjective ((show S X w U from s) ⟨hu⟩)
    obtain ⟨i,b,rfl⟩ := represent a
    let V := U ⊓ baseOpen X w i
    have hv : w ∈ V := ⟨hu,(OrderDual.ofDual i).mem⟩
    have h : V ≤ baseOpen X w i := inf_le_right
    have hp := SpencerAlgTerms.restrict_mem h (show b.val ∈ operators X _ from b.property)
    refine ⟨V,inf_le_left,hv,res h b.val,hp,?_⟩
    funext e
    exact ha.symm.trans ((congrArg (ideal (rel X w)).mkQ
      (changeIndex (f := down X w) (show i ≤ idx X w hv from h) b)).symm.trans (generate X w hp e).symm)
  · intro P hp
    constructor
    · intro h
      have g := (generate X w hp ⟨hu⟩).symm.trans
        (congrFun (show (show S X w U from (delta X w).act P (rest (delta X w) le_top (v X w))) = 0 from h) ⟨hu⟩)
      have k := (vanishes (ideal (rel X w)) (germ (down X w) (idx X w hu) ⟨P,hp⟩)).mp g
      obtain ⟨j,l,r⟩ := (mem_ideal (rel X w) _ _).mp k
      exact ⟨baseOpen X w j,l,(OrderDual.ofDual j).mem,r⟩
    · rintro ⟨V,h,hv,r⟩
      funext e
      apply (generate X w hp e).trans
      apply (vanishes (ideal (rel X w)) (germ (down X w) (idx X w hu) ⟨P,hp⟩)).mpr
      exact (mem_ideal (rel X w) _ _).mpr ⟨idx X w hv,h,r⟩

end GeoVolumeTwo.DopPoint.AlgebraicPoint

/- On an open with commuting tangent frame, transpose fixes functions and
negates the frame. We record both operators at once in D × Dᵒᵖ. Left
multiplication by a frame element preserves the paired expansions by
Leibniz. Uniqueness of the first normal form then determines the second
component. For a generator Q f of the point ideal, the transposed operator
has f on the left, so its value on 1 has nonunit germ. -/
namespace GeoVolumeTwo.DopPoint.Transpose
open GeoVolumeTwo.Differential Spencer DOP01 Analytification MulOpposite
set_option backward.isDefEq.respectTransparency false
variable {X : Space} {U : X.left.Opens} {n : ℕ} (b : Fin n → Op X U)

abbrev Pair (X : Space) (U : X.left.Opens) := Op X U × (Op X U)ᵐᵒᵖ
def c (f : Γ(X.left,U)) : Pair X U := (mult f, MulOpposite.op (mult f))
def d (i : Fin n) : Pair X U := (b i, MulOpposite.op (-b i))
lemma c_zero : c (X := X) (U := U) 0 = 0 := by simp [c,zeroMult]
lemma c_one : c (X := X) (U := U) 1 = 1 := by simp [c,oneMult]
lemma c_add (f g : Γ(X.left,U)) : c (f+g) = c f + c g := by
  have h : mult (f+g) = mult f + mult g :=
    congrArg Subtype.val (map_add (AlgebraicPoint.coeff X U) f g)
  exact Prod.ext h (congrArg MulOpposite.op h)
lemma c_mul (f g : Γ(X.left,U)) : c (f*g) = c f * c g := by
  have h (r s : Γ(X.left,U)) : mult (r*s) = mult r * mult s :=
    congrArg Subtype.val (map_mul (AlgebraicPoint.coeff X U) r s)
  exact Prod.ext (h f g) (congrArg MulOpposite.op ((congrArg mult (mul_comm f g)).trans (h g f)))

def expand : ((Fin n → ℕ) →₀ Γ(X.left,U)) →+ Pair X U where
  toFun a := a.sum fun i f => c f * powerWord (d b) i
  map_zero' := by simp
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => by rw [c_zero,zero_mul])
    (fun _ _ _ => by rw [c_add,add_mul])

lemma single (i : Fin n → ℕ) (f : Γ(X.left,U)) :
    expand b (Finsupp.single i f) = c f * powerWord (d b) i :=
  by change (Finsupp.single i f).sum (fun k g => c g * powerWord (d b) k) = _; exact Finsupp.sum_single_index (by rw [c_zero,zero_mul])

lemma first (a : (Fin n → ℕ) →₀ Γ(X.left,U)) : (expand b a).1 = DOP01.act b a := by
  change RingHom.fst _ _ (a.sum fun i f => c f * powerWord (d b) i) = _
  simp only [DOP01.act,Finsupp.sum,powerWord,map_sum,map_mul,map_list_prod,List.map_ofFn,
    Function.comp_def,map_pow]
  rfl

variable {b}
lemma leib (hb : frame b) (j : Fin n) (f : Γ(X.left,U)) :
    d b j * c f = c (b j ⟨U,show U ≤ U from le_rfl⟩ f) + c f * d b j := by
  have e := fieldMul (Extension.algOfTan (hb.1 j)) f
  refine Prod.ext e (congrArg MulOpposite.op ?_)
  change mult f * (-b j) = mult (b j ⟨U,show U ≤ U from le_rfl⟩ f) + (-b j) * mult f
  rw [mul_neg (mult f) (b j),neg_mul (b j) (mult f),e]
  abel

lemma commute (hb : frame b) (i j : Fin n) : Commute (d b i) (d b j) :=
  Prod.ext (hb.2.1 i j).eq (congrArg MulOpposite.op (show -b j * -b i = -b i * -b j by
    rw [neg_mul_neg (b j) (b i),neg_mul_neg (b i) (b j),(hb.2.1 j i).eq]))

def stable (b : Fin n → Op X U) : Subsemiring (Op X U) where
  carrier := {P | ∀ x ∈ (expand b).range, ∃ A : Op X U, (P,MulOpposite.op A) * x ∈ (expand b).range}
  zero_mem' := by
    intro x _
    exact ⟨0,show (0 : Pair X U) * x ∈ (expand b).range by rw [zero_mul]; exact (expand b).range.zero_mem⟩
  one_mem' := by
    intro x hx
    exact ⟨1,show (1 : Pair X U) * x ∈ (expand b).range by rwa [one_mul]⟩
  add_mem' := by
    intro P Q p q x hx
    obtain ⟨A,ha⟩ := p x hx
    obtain ⟨B,hb⟩ := q x hx
    refine ⟨A+B,?_⟩
    change ((P,MulOpposite.op A)+(Q,MulOpposite.op B)) * x ∈ (expand b).range
    rw [add_mul]
    exact (expand b).range.add_mem ha hb
  mul_mem' := by
    intro P Q p q x hx
    obtain ⟨B,hb⟩ := q x hx
    obtain ⟨A,ha⟩ := p _ hb
    exact ⟨B*A,show ((P,MulOpposite.op A)*(Q,MulOpposite.op B)) * x ∈ (expand b).range by rwa [mul_assoc]⟩

lemma stable_of_mono {P A : Op X U} (h : ∀ (i : Fin n → ℕ) (f : Γ(X.left,U)),
    (P,MulOpposite.op A) * (c f * powerWord (d b) i) ∈ (expand b).range) : P ∈ stable b := by
  rintro x ⟨a,rfl⟩
  refine ⟨A,?_⟩
  induction a using Finsupp.induction with
  | zero => rw [map_zero,mul_zero]; exact (expand b).range.zero_mem
  | single_add i f a _ _ ih =>
    rw [map_add,single,mul_add]
    exact (expand b).range.add_mem (h i f) ih

lemma stable_all (hb : frame b) (hn : normal b) {P : Op X U} (hp : P ∈ operators X U) :
    P ∈ stable b := by
  apply genAlg hn (stable b) _ _ P hp
  · intro g
    apply stable_of_mono (A := mult g)
    intro i f
    change c g * (c f * _) ∈ _
    rw [← mul_assoc,← c_mul]
    exact ⟨_,single b _ _⟩
  · intro j
    apply stable_of_mono (A := -b j)
    intro i f
    change d b j * (c f * _) ∈ _
    rw [← mul_assoc,leib hb,add_mul,mul_assoc,← powerInc (commute hb)]
    exact (expand b).range.add_mem ⟨_,single b _ _⟩ ⟨_,single b _ _⟩

lemma in_range (b : Fin n → Op X U) (f : Γ(X.left,U)) : c f ∈ (expand b).range :=
  ⟨_,(single b 0 f).trans (by rw [powerZero,mul_one])⟩

lemma zero_of_fst (hn : normal b) {x : Pair X U}
    (hx : x ∈ (expand b).range) (h : x.1 = 0) : x = 0 := by
  classical
  obtain ⟨a,rfl⟩ := hx
  rw [first] at h
  let m := a.support.sup total
  have hz : orderLE m (0 : Op X U) := fNat.mpr (fZero _)
  have eq := ((hn m 0).mp hz).unique (y₁ := a) (y₂ := 0)
    ⟨fun i hi => Finset.le_sup (f := total) hi,h.symm⟩
    ⟨by simp,by simp [DOP01.act]⟩
  rw [eq,map_zero]

def value (z : X.left) (hz : z ∈ U) (P : Op X U) :=
  X.left.presheaf.germ U z hz (P ⟨U,show U ≤ U from le_rfl⟩ 1)

lemma transpose_bad (hb : frame b) (hn : normal b) (z : X.left) (hz : z ∈ U)
    {P : Op X U} (h : P ∈ AlgebraicPoint.bad X z hz) :
    ∃ A : Op X U, (P,MulOpposite.op A) ∈ (expand b).range ∧
      value z hz A ∈ IsLocalRing.maximalIdeal _ := by
  unfold AlgebraicPoint.bad at h
  induction h using AddSubgroup.closure_induction with
  | mem s hs =>
    obtain ⟨Q,hq,f,hf,rfl⟩ := hs
    obtain ⟨A,ha⟩ := stable_all hb hn hq _ (in_range b f)
    refine ⟨mult f * A,ha,?_⟩
    change X.left.presheaf.germ U z hz (topEv U (mult f) (topEv U A 1)) ∈ _
    rw [topMult,map_mul]
    exact Ideal.mul_mem_right _ _ hf
  | zero =>
    refine ⟨0,(expand b).range.zero_mem,?_⟩
    change X.left.presheaf.germ U z hz 0 ∈ _
    rw [map_zero]
    exact Ideal.zero_mem _
  | add a e _ _ ha he =>
    obtain ⟨A,hA,u⟩ := ha
    obtain ⟨B,hB,v⟩ := he
    refine ⟨A+B,(expand b).range.add_mem hA hB,?_⟩
    change X.left.presheaf.germ U z hz (topEv U A 1 + topEv U B 1) ∈ _
    rw [map_add]
    exact Ideal.add_mem _ u v
  | neg a _ ha =>
    obtain ⟨A,hA,u⟩ := ha
    refine ⟨-A,(expand b).range.neg_mem hA,?_⟩
    change X.left.presheaf.germ U z hz (-topEv U A 1) ∈ _
    rw [map_neg]
    exact (IsLocalRing.maximalIdeal (X.left.presheaf.stalk z)).neg_mem (x := value z hz A) u

lemma proper_frame (hb : frame b) (hn : normal b) (z : X.left) (hz : z ∈ U) :
    (1 : Op X U) ∉ AlgebraicPoint.bad X z hz := by
  intro h
  obtain ⟨A,hA,ha⟩ := transpose_bad hb hn z hz h
  have g : (1 : Pair X U) ∈ (expand b).range := c_one ▸ in_range b 1
  have eq : (1,MulOpposite.op A) = (1 : Pair X U) :=
    sub_eq_zero.mp (zero_of_fst hn ((expand b).range.sub_mem hA g) (sub_self _))
  have e : A = 1 := congrArg (fun x : Pair X U => MulOpposite.unop x.2) eq
  subst A
  change X.left.presheaf.germ U z hz 1 ∈ _ at ha
  rw [map_one] at ha
  exact (show ¬ IsUnit (1 : X.left.presheaf.stalk z) from ha) isUnit_one

theorem proper (hs : SmoothVariety X) (hd : SmoothOfRelativeDimension n X.hom)
    (z : X.left) (hz : z ∈ U) : (1 : Op X U) ∉ AlgebraicPoint.bad X z hz := by
  intro h
  obtain ⟨W,hw,g,b,_,hb⟩ := SpencerAlgTerms.partial_neighborhood hs hd z
  have hv : z ∈ U ⊓ W := ⟨hz,hw⟩
  have q := hb (U ⊓ W) inf_le_right
  exact proper_frame q.2.1 q.1 z hv (AlgebraicPoint.downBad X z inf_le_left hv h)

theorem algebraicNonzero (hs : SmoothVariety X) (hd : SmoothOfRelativeDimension n X.hom)
    {p : Points X} {M : LeftModule X} (h : IsDelta p M)
    (hu : underlying p ∈ U) : Nontrivial (Sections M U) := by
  obtain ⟨v,hv⟩ := h.2
  refine ⟨_,0,show rest M (show U ≤ ⊤ from le_top) v ≠ 0 from ?_⟩
  intro e
  have k : (1 : Op X U) ∈ operators X U := (Alg.ringD X U).one_mem
  obtain ⟨V,l,hz,t⟩ := ((hv U hu).2 1 k).mp (by rw [e,map_zero])
  exact proper hs hd _ hz t

end GeoVolumeTwo.DopPoint.Transpose

namespace GeoVolumeTwo.DopPoint
open GeoVolumeTwo.Differential Analytification AnalyticD
set_option backward.isDefEq.respectTransparency false
variable {X : Space} [Fact (good X)] {M : LeftModule X} {p : Points X}

/-- The algebraic sections on any neighbourhood identify with the global ones. -/
lemma IsDelta.bijective (hm : IsDelta p M) {U V : X.left.Opens}
    (j : V ≤ U) (hv : underlying p ∈ V) : Function.Bijective (rest M j) := by
  let F : TopCat.Sheaf AddCommGrpCat.{0} X.left.toTopCat :=
    ⟨M.M.val.presheaf,M.M.isSheaf⟩
  let W : X.left.Opens := ⟨{underlying p}ᶜ,(Cyclic.pointClosed p).isOpen_compl⟩
  constructor
  · intro s t e
    apply TopCat.Presheaf.IsSheaf.section_ext F.property
    intro y hy
    by_cases he : y = underlying p
    · subst y; exact ⟨V,j,hv,e⟩
    exact ⟨U ⊓ W,inf_le_left,⟨hy,he⟩,(hm.1 (U ⊓ W) (fun h => h.2 rfl)).elim _ _⟩
  · intro s
    let d : Bool → X.left.Opens := fun i => if i then V else U ⊓ W
    let k (i : Bool) : d i ≤ U := by cases i; exact inf_le_left; exact j
    let g : ∀ i, Sections M (d i) := fun i => by cases i; exact 0; exact s
    have cv : U ≤ iSup d := by
      intro x hx
      by_cases e : x = underlying p
      · subst x; exact Opens.mem_iSup.mpr ⟨true,hv⟩
      · exact Opens.mem_iSup.mpr ⟨false,hx,e⟩
    have cg : TopCat.Presheaf.IsCompatible F.obj d g := by
      intro i l
      cases i <;> cases l
      · rfl
      · exact (hm.1 (d false ⊓ d true) (fun t => t.1.2 rfl)).elim _ _
      · exact (hm.1 (d true ⊓ d false) (fun t => t.2.2 rfl)).elim _ _
      · rfl
    obtain ⟨u,hu,_⟩ := F.existsUnique_gluing' d U (fun i => homOfLE (k i)) cv g cg
    exact ⟨u,hu true⟩

variable {B : AnalyticFunctor} {H : Functions (An X)}
  {r : RegularMap X B H} {E G : OModule H}

lemma nonzeroExtension (hs : SmoothVariety X) {n : ℕ}
    (hd : SmoothOfRelativeDimension n X.hom) (hm : IsDelta p M)
    (a : AnalyticD.Comparison r M E) (ha : ScalarExtension a)
    (b : AnalyticD.Comparison r M G)
    (hb : Function.Injective (b.pull (Cyclic.aboveTop X))) :
    Nontrivial (Sec E.F ⊤) := by
  obtain ⟨f,⟨_,hf⟩,_⟩ := ha G b
  have inj : Function.Injective (a.pull (Cyclic.aboveTop X)) := by
    intro s t e
    apply hb
    rw [← hf,← hf,e]
  have := Transpose.algebraicNonzero hs hd hm (U := ⊤) trivial
  exact inj.nontrivial
end GeoVolumeTwo.DopPoint

namespace GeoVolumeTwo.DopPoint.Jets
open GeoVolumeTwo.Differential Analytification AnalyticD
set_option backward.isDefEq.respectTransparency false

lemma lift_power {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) (I : Ideal A)
    (base : ∀ r, ∃ a, r - f a ∈ I.map f) (m : ℕ) (r : R) :
    ∃ a, r - f a ∈ I.map f ^ m := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih
    have step (s : R) (hs : s ∈ I.map f ^ m) : ∃ b, s - f b ∈ I.map f ^ (m+1) := by
      rw [← Ideal.map_pow] at hs
      change s ∈ Submodule.span R (f '' (↑(I ^ m) : Set A)) at hs
      induction hs using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨b,_,rfl⟩ := h
        exact ⟨b,by rw [sub_self]; exact Ideal.zero_mem _⟩
      | zero => exact ⟨0,by rw [map_zero,sub_zero]; exact Ideal.zero_mem _⟩
      | add x y _ _ hx hy =>
        obtain ⟨b,hb⟩ := hx
        obtain ⟨c,hc⟩ := hy
        exact ⟨b+c,by rw [map_add,add_sub_add_comm]; exact Ideal.add_mem _ hb hc⟩
      | smul t x hx e =>
        obtain ⟨b,hb⟩ := e
        obtain ⟨c,hc⟩ := base t
        have u : x ∈ I.map f ^ m := by rw [← Ideal.map_pow]; exact hx
        refine ⟨c*b,?_⟩
        rw [smul_eq_mul,map_mul,show t*x - f c * f b = (t-f c)*x + f c*(x-f b) by ring]
        apply Ideal.add_mem
        · rw [pow_succ']
          exact Ideal.mul_mem_mul hc u
        · exact Ideal.mul_mem_left _ _ hb
    obtain ⟨b,hb⟩ := step _ ha
    exact ⟨a+b,by rwa [map_add,← sub_sub]⟩

variable {X : Space} [Fact (good X)] {H : Functions (An X)} {B : AnalyticFunctor}
lemma regular_constant (p : Points X) (c : ℂ) :
    ∃ a, (B.O X).ev p ((B.O X).reg p a) = c := by
  let s := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c
  refine ⟨X.left.presheaf.germ ⊤ _ trivial (X.hom.appTop s),?_⟩
  rw [(B.O X).evaluates]
  have h : (p : origin ⟶ X).left ≫ X.hom = 𝟙 base := (Over.w _).trans Cyclic.originId
  unfold value
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((p : origin ⟶ X).left ≫ X.hom).appTop s) = c
  rw [h]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv_hom_id c

lemma regularJets (ho : Holomorphic X B H) (p : Points X) (m : ℕ) (r : (B.O X).ring p) :
    ∃ a, r - (B.O X).reg p a ∈
      (Ideal.map ((B.O X).reg p) (IsLocalRing.maximalIdeal (AlgStalk p))) ^ m := by
  apply lift_power
  intro s
  obtain ⟨a,ha⟩ := regular_constant (B := B) p ((B.O X).ev p s)
  exact ⟨a,Cyclic.evKernel ho p _ (by rw [map_sub,ha,sub_self])⟩
end GeoVolumeTwo.DopPoint.Jets

namespace GeoVolumeTwo.DopPoint
open AlgebraicGeometry GeoVolumeTwo.Differential Analytification AnalyticD
set_option backward.isDefEq.respectTransparency false

variable {X : Space} [Fact (good X)] {n : ℕ} {p : Points X} {M : LeftModule X}

theorem analyticExists (hs : SmoothVariety X) (hd : SmoothOfRelativeDimension n X.hom)
    (hm : IsDelta p M) :
    ∃ (H : Functions (An X)) (E : DModule H), Analytifies n M E := by
  obtain ⟨B,H,ho⟩ := Spencer.holomorphicExists X n hs hd
  exact ⟨H,DopPointAction.existsAction hs hd ho p M (Cyclic.pointClosed p)
    (Cyclic.pointInj (X := X)) hm.1 (fun j h => hm.bijective j h) (deltaGenerator hm)
    (Jets.regularJets ho p) (Cyclic.evKernel ho p)⟩

/-- For the given regular map, compare with the scalar extension whose
global sections identify with the nonzero algebraic fibre. -/
theorem analyticNonzero (hs : SmoothVariety X) (hd : SmoothOfRelativeDimension n X.hom)
    (hm : IsDelta p M) {H : Functions (An X)} {E : DModule H} (ha : Analytifies n M E) :
    Nontrivial (Sec E.F ⊤) := by
  obtain ⟨_,_,B,ho,r,a,ua,_⟩ := ha
  obtain ⟨G,b,_,_,bij⟩ := DopPointScalars.pointExtension hs hd ho p r M
    (Cyclic.pointClosed p) (Cyclic.pointInj (X := X)) hm.1
    (fun j h => hm.bijective j h) (deltaGenerator hm) (Jets.regularJets ho p)
    (Cyclic.evKernel ho p)
  exact nonzeroExtension hs hd hm a ua b (bij ⊤ ⊤ (Cyclic.aboveTop X) trivial).1

end GeoVolumeTwo.DopPoint

namespace GeoVolumeTwo.DopPoint
open CategoryTheory.Limits Analytification GeoVolumeTwo.Differential AnalyticD Spencer
set_option backward.isDefEq.respectTransparency false

section
variable {T : TopCat.{0}} {H : Functions T} {E L : DModule H} {p : T}
  {n : ℕ} {R : Resolution L} {K : CochainComplex (Sh T) ℤ}

/-- In any analytic coordinate domain around the point the same vacuum
gives the basis needed by the right-coordinate Koszul resolution. -/
lemma PolynomialModel.solutionStalk
    (m : PolynomialModel n p E) {e : OpenPartialHomeomorph T (Coordinates.Model n)}
    (a : Coordinates.Suitable H e) (hp : p ∈ Coordinates.domain e)
    (hl : StructureModule L) (hk : HomComplex E R K) :
    (∀ i : ℤ, i ≠ n → IsZero ((stalk p).obj (K.homology i))) ∧
    Nonempty ((stalk p).obj (K.homology (n : ℤ)) ≅ ModuleCat.of ℂ ℂ) := by
  obtain ⟨hoff,_,v,hv,_,poly⟩ := m
  refine DopPointSolStalk.solution a ⟨p,hp⟩ E v ?_ L hl R K hk
  refine ⟨hoff,hv,?_⟩
  intro V h hpV
  have c := (Coordinates.chart a).sub h
  exact poly V hpV (fun i => restrict H.F h (Coordinates.coordinate a i))
    (fun i => cut h (Coordinates.field a i)) ⟨c.field,c.dual,c.detect⟩

/-- Each term of the solution complex has zero stalk off the support.
Exactness of taking stalks gives the same conclusion in all degrees. -/
lemma solutionOffHomology [T1Space T] (hoff : Supported p E.F)
    (hk : HomComplex E R K) (i : ℤ) (x : T) (hx : x ≠ p) :
    IsZero ((stalk x).obj (K.homology i)) := by
  have h : Supported p (K.X i) := fun _ hv => solutionAway hoff hv hk i
  let S := K.sc i
  exact ((S.map (stalk x)).isZero_homology_of_isZero_X₂ (offStalk h x hx)).of_iso
    (S.mapHomologyIso (TopCat.Sheaf.forget Vec T ⋙ TopCat.Presheaf.stalkFunctor Vec x)).symm

lemma PolynomialModel.solutionIso [T1Space T]
    (m : PolynomialModel n p E) {e : OpenPartialHomeomorph T (Coordinates.Model n)}
    (a : Coordinates.Suitable H e) (hp : p ∈ Coordinates.domain e)
    {P : D T} (h : Sol n E P) : Nonempty (sky p ≅ P) := by
  obtain ⟨L,A,hl,⟨R,K,hk,⟨u⟩⟩,⟨w⟩⟩ := h
  obtain ⟨hz,ht⟩ := m.solutionStalk a hp hl hk
  have off := solutionOffHomology (p := p) m.1 hk
  have van (i : ℤ) (hi : i ≠ n) : IsZero (K.homology i) := by
    apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr
    intro x
    by_cases hxp : x = p
    · subst x
      exact hz i hi
    · exact off i x hxp
  obtain ⟨s⟩ := toSky K (n : ℤ) van (off n) ht
  exact ⟨s.symm ≪≫ (shiftFunctor _ (n : ℤ)).mapIso u ≪≫ w⟩
end

theorem normalizedSol {X : Space} [Fact (good X)] {n : ℕ} {p : Points X}
    {H : Functions (An X)} {E : DModule H} {M : LeftModule X}
    (ha : Analytifies n M E) (m : PolynomialModel n (T := An X) p E) (P : D (An X)) :
    Sol n E P ↔ Nonempty (sky (T := An X) p ≅ P) := by
  have : T2Space (An X) := ComplexPoints.hausdorff X Fact.out
  obtain ⟨hd,_,B,ho,_⟩ := ha
  obtain ⟨e,he,hp⟩ := ComplexPoints.Analytic.adapted_cover B ho.1 ho.2.2.1 X n hd p
  have a := Coordinates.suitableOfAdapted ho e he
  constructor
  · exact fun h => m.solutionIso a hp h
  · rintro ⟨j⟩
    obtain ⟨P',h⟩ := solutionExists E n
    obtain ⟨k⟩ := m.solutionIso a hp h
    obtain ⟨L,A,hl,r,⟨u⟩⟩ := h
    exact ⟨L,A,hl,r,⟨u ≪≫ k.symm ≪≫ j⟩⟩

/-- Both normalized functors on the delta quotient at a complex point.
The unshifted cohomology in degree n becomes a skyscraper in degree zero. -/
theorem comparison : Comparison := by
  intro X _ n hs hd p
  refine ⟨AlgebraicPoint.existsDelta X p,?_⟩
  intro M hm
  refine ⟨analyticExists hs hd hm,?_⟩
  intro H E ha
  have nz := analyticNonzero hs hd hm ha
  have m := Cyclic.modelOfNonzero hm ha nz
  exact ⟨m,fun P => ⟨normalizedDR hm ha nz P,normalizedSol ha m P⟩⟩

end GeoVolumeTwo.DopPoint
