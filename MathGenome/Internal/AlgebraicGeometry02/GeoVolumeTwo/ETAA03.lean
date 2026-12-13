import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPullComposition
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPullRestriction
import Mathlib.Algebra.Homology.ShortComplex.Ab
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FieldExtensionDimension
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaAffineBoundary
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPic
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaKummer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCurveUnits
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Constant coefficients on smooth affine curves

Use the boundary calculation of units and the Picard group on a connected
curve in the Kummer exact sequence. We compare the connecting maps using
derived adjunction. A finite clopen partition then recovers the result for
the entire scheme, with the same maps on cohomology.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedCategory.Plus
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
open Specs.GeoVolumeTwo.ETAA03
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace GeoVolumeTwo.ETAA03
open GeoVolumeTwo.EtaPullRestriction (toIdentity)
variable {X : Scheme.{u}} {d : ℕ} (r : rootsDescent.{u})

lemma power_eq (X : Scheme.{u}) (n : ℕ) :
    kummerPower r X n = n • 𝟙 (Gm r X) := by
  ext U x
  change n • (x : Roots 0 U.unop.left) = _
  induction n with
  | zero => rw [zero_smul, zero_smul]; rfl
  | succ n ih => rw [succ_nsmul, succ_nsmul, ih]; rfl

lemma power_apply (q : ℕ) (x : (H AddCommGrpCat.{u} X q).obj (Gm r X)) :
    (H AddCommGrpCat.{u} X q).map (kummerPower r X d) x = d • x := by
  rw [power_eq, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

lemma kummerShort (hk : Specs.GeoVolumeTwo.EtaKummer.exactSequence.{u})
    (hd : 0 < d) (hu : IsUnit (d : Γ(X, ⊤))) :
    ∃ w : kummerIn r X d ≫ kummerPower r X d = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  obtain ⟨he, w, ⟨l⟩⟩ := hk r X d hd hu
  refine ⟨w, ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ l) ?_ he⟩
  exact mono_of_isLimit_fork l

lemma vanishStep (ex : Specs.GeoVolumeTwo.EtaDerived.exactness.{u,u+1})
    {S : ShortComplex (AbSheaf X)} (s : S.ShortExact) (n : ℕ)
    (hp : Epi ((H AddCommGrpCat.{u} X n).map S.g))
    (hz : IsZero ((H AddCommGrpCat.{u} X (n+1)).obj S.X₂)) :
    IsZero ((H AddCommGrpCat.{u} X (n+1)).obj S.X₁) := by
  have t := (RGamma AddCommGrpCat.{u} X).map_distinguished _ ((ex _).1 s)
  let L := homologyFunctor AddCommGrpCat.{u} 0
  have e := L.homologySequence_exact₁ _ t n ((n+1 : ℕ) : ℤ) rfl
  apply e.isZero_X₂ _ (hz.eq_of_tgt _ _)
  rw [← cancel_epi ((H AddCommGrpCat.{u} X n).map S.g), comp_zero]
  exact L.comp_homologySequenceδ _ t n ((n+1 : ℕ) : ℤ) rfl

open Torsors
lemma picIso (pc : Specs.GeoVolumeTwo.EtaPic.comparison.{u}) :
    ∃ e : Pic X ≃ H1 (Gm r X), ∀ a b, e (a * b) = e a + e b := by
  obtain ⟨e, _, _, _, _, mul, _⟩ := pc r
  refine ⟨e X, fun a b => Quotient.inductionOn₂ a b ?_⟩
  intro L K
  exact mul X L K (SchemeFoundations.LineBundles.tensorLineBundle L K).property

lemma powerEpi (pc : Specs.GeoVolumeTwo.EtaPic.comparison.{u})
    (div : ∀ y : Pic X, ∃ x, x ^ d = y) :
    Epi ((H AddCommGrpCat.{u} X 1).map (kummerPower r X d)) := by
  obtain ⟨e, mul⟩ := picIso (X := X) r pc
  have one : e 1 = 0 := by
    have t := mul 1 1
    rw [one_mul] at t
    exact add_left_cancel ((add_zero _).trans t).symm
  have pow (x : Pic X) (n : ℕ) : e (x ^ n) = n • e x := by
    induction n with
    | zero => rw [pow_zero, one, zero_smul]
    | succ n ih => rw [pow_succ, mul, ih, succ_nsmul]
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro y
  obtain ⟨x,hx⟩ := div (e.symm y)
  refine ⟨e x, ?_⟩
  rw [power_apply, ← pow, hx, Equiv.apply_symm_apply]

lemma rootsVanish (ex : Specs.GeoVolumeTwo.EtaDerived.exactness.{u,u+1})
    (hk : Specs.GeoVolumeTwo.EtaKummer.exactSequence.{u})
    (pc : Specs.GeoVolumeTwo.EtaPic.comparison.{u})
    (hd : 0 < d) (hu : IsUnit (d : Γ(X, ⊤)))
    (div : ∀ y : Pic X, ∃ x, x ^ d = y)
    (hz : ∀ q : ℕ, 2 ≤ q → IsZero ((H AddCommGrpCat.{u} X q).obj (Gm r X)))
    (q : ℕ) (hq : 1 < q) :
    IsZero ((H AddCommGrpCat.{u} X q).obj (rootsSheaf r X d)) := by
  obtain ⟨w,s⟩ := kummerShort r hk hd hu
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  refine vanishStep ex s n ?_ (hz _ hq)
  by_cases h : n = 1
  · subst n
    exact powerEpi r pc div
  · exact ⟨fun a b _ => (hz n (by omega)).eq_of_src a b⟩

variable {k : Type u} [Field k] [IsAlgClosed k]
include r in
lemma constantVanish (ex : Specs.GeoVolumeTwo.EtaDerived.exactness.{u,u+1})
    (hk : Specs.GeoVolumeTwo.EtaKummer.exactSequence.{u})
    (triv : Specs.GeoVolumeTwo.EtaKummer.trivialization.{u})
    (pc : Specs.GeoVolumeTwo.EtaPic.comparison.{u})
    (cv : Specs.GeoVolumeTwo.EtaCurveUnits.vanishing.{u})
    (c : continuousChange.{u}) (p : X ⟶ Spec (.of k)) [Smooth p]
    (hc : IsIntegralCurve p) (hd : 0 < d) (hu : IsUnit (d : k))
    (div : ∀ y : Pic X, ∃ x, x ^ d = y) (q : ℕ) (hq : 1 < q) :
    IsZero ((H AddCommGrpCat.{u} X q).obj (coeff X d)) := by
  let i : k →+* Γ(X, ⊤) := p.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hg : IsUnit (d : Γ(X, ⊤)) := by rw [← map_natCast i]; exact hu.map _
  have : NeZero (d : k) := ⟨hu.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k d
  obtain ⟨e,_⟩ := triv r k d hd hu ζ hζ X i
  exact (rootsVanish r ex hk pc hd hg div (cv r c p hc).2 q hq).of_iso
    ((H AddCommGrpCat.{u} X q).mapIso e)

include r in
lemma connectedVanish (ex : Specs.GeoVolumeTwo.EtaDerived.exactness.{u,u+1})
    (hk : Specs.GeoVolumeTwo.EtaKummer.exactSequence.{u})
    (triv : Specs.GeoVolumeTwo.EtaKummer.trivialization.{u})
    (pc : Specs.GeoVolumeTwo.EtaPic.comparison.{u})
    (cv : Specs.GeoVolumeTwo.EtaCurveUnits.vanishing.{u})
    (c : continuousChange.{u})
    (ic : Specs.GeoVolumeTwo.Curves.integralCurve_iff.{u})
    (comp : Specs.GeoVolumeTwo.EtaAffineBoundary.completion.{u})
    (bc : Specs.GeoVolumeTwo.EtaAffineBoundary.comparison.{u})
    (U : SchemeOverRing k) [IsAffine U.left] [ConnectedSpace U.left]
    (h : IsSmoothCurve U.hom) (hd : 1 ≤ d) (hu : IsUnit (d : k))
    (q : ℕ) (hq : 1 < q) :
    IsZero ((H AddCommGrpCat.{u} U.left q).obj (coeff U.left d)) := by
  obtain ⟨C,j,D,hD,⟨i⟩,p,hb⟩ := comp U h
  obtain ⟨_,_,_,div,_⟩ := bc U h j p hb i d hd hu
  have : SmoothOfRelativeDimension 1 U.hom := h.2
  have := SmoothOfRelativeDimension.smooth 1 U.hom
  exact constantVanish r ex hk triv pc cv c U.hom
    ((ic U.hom).mpr ⟨hb.1,h.1⟩) hd hu div q hq

variable {Y : Scheme.{u}} {c : continuousChange.{u}}

lemma cyclic_ext [NeZero d] {A : AddCommGrpCat.{u}}
    (a b : AddCommGrpCat.of (cyclicCoefficients X d) ⟶ A)
    (h : a (1 : cyclicCoefficients X d) = b (1 : cyclicCoefficients X d)) : a = b := by
  apply ConcreteCategory.hom_ext
  intro x
  let z : cyclicCoefficients X d := x
  have hx : x = z.down.val • (1 : cyclicCoefficients X d) := by
    change z = _
    apply ULift.ext
    change z.down = z.down.val • (1 : ZMod d)
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hx]
  exact (map_nsmul a.hom _ _).trans ((congrArg (z.down.val • ·) h).trans
    (map_nsmul b.hom _ _).symm)

lemma compatibleTrivialization (triv : Specs.GeoVolumeTwo.EtaKummer.trivialization.{u})
    (c : continuousChange.{u}) (f : X ⟶ Y) (i : k →+* Γ(Y, ⊤))
    (hd : 0 < d) (hu : IsUnit (d : k)) :
    ∃ (e : coeff Y d ≅ rootsSheaf r Y d) (e' : coeff X d ≅ rootsSheaf r X d),
      e.hom ≫ rootsDirect r c f d = constantMap c f d ≫
        (direct AddCommGrpCat c f).map e'.hom := by
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero (d : k) := ⟨hu.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k d
  obtain ⟨e,he⟩ := triv r k d hd hu ζ hζ Y i
  obtain ⟨e',he'⟩ := triv r k d hd hu ζ hζ X (f.appTop.hom.comp i)
  refine ⟨e,e',?_⟩
  apply Sheaf.hom_ext
  apply sheafify_hom_ext Y.smallEtaleTopology (P := cyclicPre Y d) _ _
    ((direct AddCommGrpCat c f).obj (rootsSheaf r X d)).property
  change _ = _ ≫ (constantMap c f d).hom ≫ _
  unfold constantMap
  dsimp only
  rw [← Category.assoc, toSheafify_sheafifyLift]
  apply NatTrans.ext
  funext U
  apply cyclic_ext (X := Y) (d := d)
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  let V := (change f).obj U.unop
  let g := pullback.fst U.unop.hom f
  refine (congrArg (fun t => g.appTop t) (he U.unop)).trans (Eq.trans ?_ (he' V).symm)
  change g.appTop (U.unop.hom.appTop (i ζ)) =
    (pullback.snd U.unop.hom f).appTop (f.appTop (i ζ))
  exact DFunLike.congr_fun (congrArg (fun t => t.appTop.hom)
    (pullback.condition (f := U.unop.hom) (g := f))) (i ζ)

lemma isoOfZero {A B : AddCommGrpCat.{u}} (f : A ⟶ B) (ha : IsZero A) (hb : IsZero B) :
    IsIso f := by
  rw [ha.eq_of_src f (ha.iso hb).hom]
  infer_instance

open Specs.GeoVolumeTwo.EtaAffineBoundary
section
variable {A B M N P Q : Type*} [CommGroup A] [CommGroup B]
    [CommGroup M] [CommGroup N] [CommGroup P] [CommGroup Q]

/-- Exactness of the Kummer segment from global units through Picard torsion. -/
def Segment (d : ℕ) (δ : A →* M) (j : M →* P) : Prop :=
  (∀ a, δ a = 1 ↔ ∃ x, x ^ d = a) ∧
  (∀ m, j m = 1 ↔ ∃ a, δ a = m) ∧
  (∀ p, p ^ d = 1 ↔ ∃ m, j m = p)

lemma segmentComparison {δ : A →* M} {ε : B →* N} {j : M →* P} {l : N →* Q}
    {a : A →* B} {p : P →* Q} (m : M →* N)
    (s : Segment d δ j) (t : Segment d ε l)
    (ha : Powers d a) (hp : Torsion d p)
    (left : ∀ x, m (δ x) = ε (a x)) (right : ∀ x, l (m x) = p (j x)) :
    Function.Bijective m := by
  constructor
  · apply (injective_iff_map_eq_one m).mpr
    intro x hx
    have h : j x = 1 := by
      apply (hp 1 (one_pow d)).unique
      · exact ⟨(s.2.2 _).mpr ⟨x,rfl⟩, by rw [← right,hx,map_one]⟩
      · exact ⟨one_pow d,map_one p⟩
    obtain ⟨u,rfl⟩ := (s.2.1 _).mp h
    exact (s.1 u).mpr ((ha.1 u).mp ((t.1 _).mp ((left u).symm.trans hx)))
  · intro y
    obtain ⟨z,⟨hz,hzy⟩,_⟩ := hp (l y) ((t.2.2 _).mpr ⟨y,rfl⟩)
    obtain ⟨x,rfl⟩ := (s.2.2 _).mp hz
    obtain ⟨b,hb⟩ := (t.2.1 (y / m x)).mp (by rw [map_div,right,hzy,div_self'])
    obtain ⟨u,v,rfl⟩ := ha.2 b
    rw [map_mul,(t.1 _).mpr ⟨v,rfl⟩,mul_one] at hb
    exact ⟨δ u * x, by rw [map_mul,left,hb,div_mul_cancel]⟩
end

open SchemeFoundations.LineBundles (pullbackPic)
lemma extensionData
    (ic : Specs.GeoVolumeTwo.Curves.integralCurve_iff.{u})
    (comp : Specs.GeoVolumeTwo.EtaAffineBoundary.completion.{u})
    (bc : Specs.GeoVolumeTwo.EtaAffineBoundary.comparison.{u})
    (U : SchemeOverRing k) [IsAffine U.left] [ConnectedSpace U.left]
    (h : IsSmoothCurve U.hom) (hd : 1 ≤ d) (hu : IsUnit (d : k))
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] :
    let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let V := (GeoVolumeTwo.baseChange b).obj U
    let f := GeoVolumeTwo.projection U b
    IsAffine V.left ∧ IsIntegral V.left ∧ IsSmoothCurve V.hom ∧
      Torsion d (pullbackPic f) ∧ Powers d (Units.map f.appTop.hom.toMonoidHom) := by
  intro b V f
  obtain ⟨C,j,D,hD,⟨i⟩,p,hb⟩ := comp U h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ext⟩ := bc U h j p hb i d hd hu
  obtain ⟨_,_,ht,hp,_,_,_,_,hb',_⟩ := ext K
  have hi : IsIntegral V.left := hb'.1
  have := h.1.1
  have := h.1.2.1
  have : SmoothOfRelativeDimension 1 U.hom := h.2
  have : IsAffineHom b := by unfold b; infer_instance
  refine ⟨inferInstanceAs (IsAffine (pullback U.hom b)),hi,⟨?_,?_⟩,ht,hp⟩
  · apply ((ic (pullback.snd U.hom b)).mp ⟨hi,inferInstance,inferInstance,?_⟩).2
    exact (SchemeFoundations.FieldExtensionDimension.dimension_base_change k K U.hom).trans
      ((ic U.hom).mpr ⟨hb.1,h.1⟩).2.2.2
  · exact inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd U.hom b))

section
variable {w : kummerIn r X d ≫ kummerPower r X d = 0}

def boundaryMap (s : (ShortComplex.mk _ _ w).ShortExact) :
    (H AddCommGrpCat.{u} X 0).obj (Gm r X) ⟶ H1 (rootsSheaf r X d) :=
  (homologyFunctor AddCommGrpCat.{u} 0).homologySequenceδ
    ((RGamma AddCommGrpCat.{u} X).mapTriangle.obj (triangle s)) 0 1 rfl

lemma kummerSegment (ex : Specs.GeoVolumeTwo.EtaDerived.exactness.{u,u+1})
    (s : (ShortComplex.mk _ _ w).ShortExact) :
    Segment d (boundaryMap r s).hom.toMultiplicative
      ((H AddCommGrpCat.{u} X 1).map (kummerIn r X d)).hom.toMultiplicative := by
  have t := (RGamma AddCommGrpCat.{u} X).map_distinguished _ ((ex _).1 s)
  let L := homologyFunctor AddCommGrpCat.{u} 0
  have e₀ := (ShortComplex.ab_exact_iff_function_exact _).mp
    (L.homologySequence_exact₃ _ t 0 1 rfl)
  have e₁ := (ShortComplex.ab_exact_iff_function_exact _).mp
    (L.homologySequence_exact₁ _ t 0 1 rfl)
  have e₂ := (ShortComplex.ab_exact_iff_function_exact _).mp
    (L.homologySequence_exact₂ _ t 1)
  refine ⟨fun a => ?_, fun m => e₁ m.toAdd, fun p => ?_⟩
  · refine (e₀ a.toAdd).trans ?_
    change (∃ x, (H AddCommGrpCat.{u} X 0).map (kummerPower r X d) x = a.toAdd) ↔ _
    simp only [power_apply]
    rfl
  · refine Iff.trans ?_ (e₂ p.toAdd)
    change _ ↔ (H AddCommGrpCat.{u} X 1).map (kummerPower r X d) p.toAdd = 0
    rw [power_apply]
    rfl
end

include r in
lemma connectedHigh (ex : Specs.GeoVolumeTwo.EtaDerived.exactness.{u,u+1})
    (hk : Specs.GeoVolumeTwo.EtaKummer.exactSequence.{u})
    (triv : Specs.GeoVolumeTwo.EtaKummer.trivialization.{u})
    (pc : Specs.GeoVolumeTwo.EtaPic.comparison.{u})
    (cv : Specs.GeoVolumeTwo.EtaCurveUnits.vanishing.{u})
    (c : continuousChange.{u})
    (ic : Specs.GeoVolumeTwo.Curves.integralCurve_iff.{u})
    (comp : Specs.GeoVolumeTwo.EtaAffineBoundary.completion.{u})
    (bc : Specs.GeoVolumeTwo.EtaAffineBoundary.comparison.{u})
    (U : SchemeOverRing k) [IsAffine U.left] [ConnectedSpace U.left]
    (h : IsSmoothCurve U.hom) (hd : 1 ≤ d) (hu : IsUnit (d : k))
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    (q : ℕ) (hq : 1 < q) :
    let V := (GeoVolumeTwo.baseChange (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj U
    ∀ f : (H AddCommGrpCat.{u} U.left q).obj (coeff U.left d) ⟶
      (H AddCommGrpCat.{u} V.left q).obj (coeff V.left d), IsIso f := by
  intro V f
  obtain ⟨ha,hi,hv,_⟩ := extensionData ic comp bc U h hd hu K
  have : IsIntegral V.left := hi
  have : IsAffine V.left := ha
  have hk' : IsUnit (d : K) := by rw [← map_natCast (algebraMap k K)]; exact hu.map _
  exact isoOfZero f (connectedVanish r ex hk triv pc cv c ic comp bc U h hd hu q hq)
    (connectedVanish r ex hk triv pc cv c ic comp bc V hv hd hk' q hq)
/-- All roots in either integral scheme are powers of the same scalar root. -/
lemma rootsBijective [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    (i : k →+* Γ(Y, ⊤)) (hd : 0 < d) (hu : IsUnit (d : k)) :
    Function.Bijective (resRoot d f) := by
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero (d : k) := ⟨hu.ne_zero⟩
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X,trivial⟩⟩
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary Y,trivial⟩⟩
  have : IsDomain Γ(X, ⊤) := IsIntegral.component_integral _
  have : IsDomain Γ(Y, ⊤) := IsIntegral.component_integral _
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k d
  let j := f.appTop.hom.comp i
  have powers {T : Scheme.{u}} [IsDomain Γ(T, ⊤)] (a : k →+* Γ(T, ⊤))
      (x : Roots d T) : ∃ n : ℕ, a (ζ ^ n) = x.toMul.val.val := by
    have hx : x.toMul.val.val ^ d = 1 := by
      exact congrArg Units.val ((mem_rootsOfUnity _ _).mp x.toMul.property)
    obtain ⟨n,_,hn⟩ := (hζ.map_of_injective a.injective).eq_pow_of_pow_eq_one hx
    exact ⟨n,by rw [map_pow,hn]⟩
  constructor
  · intro x y h
    obtain ⟨m,hm⟩ := powers i x
    obtain ⟨n,hn⟩ := powers i y
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    have e : f.appTop x.toMul.val.val = f.appTop y.toMul.val.val :=
      congrArg (fun z : Roots d X => z.toMul.val.val) h
    rw [← hm,← hn] at e ⊢
    exact congrArg i (j.injective e)
  · intro y
    obtain ⟨n,hn⟩ := powers j y
    have h : i (ζ ^ n) ^ d = 1 := by
      rw [← map_pow,← pow_mul,mul_comm n,pow_mul,hζ.pow_eq_one,one_pow,map_one]
    let u := (IsUnit.of_pow_eq_one h hd.ne').unit
    refine ⟨Additive.ofMul ⟨u,(mem_rootsOfUnity _ _).mpr (Units.ext h)⟩,?_⟩
    exact Additive.toMul.injective (Subtype.ext (Units.ext hn))

/-! Naturality of the boundary for inverse image and derived sections. -/
open Pretriangulated
section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
    {L : C ⥤ D} {R : D ⥤ C} {G : C ⥤ E} {J : D ⥤ E}
    [L.CommShift ℤ] [R.CommShift ℤ] [G.CommShift ℤ] [J.CommShift ℤ]

/-- Transpose a map of triangles, then apply derived global sections. -/
def transposeTriangle (a : L ⊣ R) [NatTrans.CommShift a.unit ℤ]
    (b : J ≅ R ⋙ G) [NatTrans.CommShift b.hom ℤ]
    {S : Triangle C} {T : Triangle D} (v : L.mapTriangle.obj S ⟶ T) :
    G.mapTriangle.obj S ⟶ J.mapTriangle.obj T := by
  let η : S ⟶ (L ⋙ R).mapTriangle.obj S :=
    { hom₁ := a.unit.app _
      hom₂ := a.unit.app _
      hom₃ := a.unit.app _
      comm₁ := a.unit.naturality _
      comm₂ := a.unit.naturality _
      comm₃ := by
        have h := NatTrans.shift_app_comm a.unit (1 : ℤ) S.obj₁
        dsimp at h ⊢
        have hn := a.unit.naturality S.mor₃
        dsimp at hn
        rw [← Category.assoc, ← hn, Category.assoc, ← h]
        simp }
  exact G.mapTriangle.map (η ≫ (L.mapTriangleCompIso R).hom.app S ≫ R.mapTriangle.map v) ≫
    (R.mapTriangleCompIso G).inv.app T ≫ (Functor.mapTriangleIso b).inv.app T

lemma transposeComponents (a : L ⊣ R) [NatTrans.CommShift a.unit ℤ]
    (b : J ≅ R ⋙ G) [NatTrans.CommShift b.hom ℤ]
    {S : Triangle C} {T : Triangle D} (v : L.mapTriangle.obj S ⟶ T) :
    (transposeTriangle a b v).hom₁ = G.map (a.homEquiv _ _ v.hom₁) ≫ b.inv.app _ ∧
    (transposeTriangle a b v).hom₂ = G.map (a.homEquiv _ _ v.hom₂) ≫ b.inv.app _ ∧
    (transposeTriangle a b v).hom₃ = G.map (a.homEquiv _ _ v.hom₃) ≫ b.inv.app _ := by
  simp [transposeTriangle, Adjunction.homEquiv_unit]
end

lemma cancelSingle {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [F.Full] [F.Faithful] {A B Z : C} {A' B' : D}
    (a : A' ≅ F.obj A) (b : B' ≅ F.obj B) (p : A ⟶ B) [Epi p]
    (q : A' ⟶ B') (h : q ≫ b.hom = a.hom ≫ F.map p)
    (g g' : B' ⟶ F.obj Z) (e : q ≫ g = q ≫ g') : g = g' := by
  rw [← cancel_epi b.inv]
  let u := F.preimage (b.inv ≫ g)
  let v := F.preimage (b.inv ≫ g')
  have eq : u = v := by
    rw [← cancel_epi p]
    apply F.map_injective
    rw [F.map_comp, F.map_comp, ← cancel_epi a.hom]
    unfold u v
    simp only [F.map_preimage, ← reassoc_of% h, b.hom_inv_id_assoc, e]
  simpa [u,v] using congrArg F.map eq

section
variable {C D : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D]
    [Abelian C] [Abelian D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] (unitIso : IsIso F.rightDerivedFunctorPlusUnit)

def SingleNatural : Prop :=
  ∀ {A B : C} (p : A ⟶ B),
    (derive F).map ((singleFunctor _ 0).map p) ≫ (Low.onSingle F unitIso B).hom =
      (Low.onSingle F unitIso A).hom ≫ (singleFunctor _ 0).map (F.map p)

def singleLift {A : C} {B : D} (a : F.obj A ⟶ B) :
    (derive F).obj (Low.one A) ⟶ Low.one B :=
  (Low.onSingle F unitIso A).hom ≫ (singleFunctor _ 0).map a

variable {F unitIso}
lemma singleSquare (nat : SingleNatural F unitIso)
    {A B : C} {A' B' : D} {p : A ⟶ B} {q : A' ⟶ B'}
    {a : F.obj A ⟶ A'} {b : F.obj B ⟶ B'} (w : F.map p ≫ b = a ≫ q) :
    (derive F).map ((singleFunctor _ 0).map p) ≫ singleLift F unitIso b =
      singleLift F unitIso a ≫ (singleFunctor _ 0).map q := by
  unfold singleLift
  rw [← Category.assoc, nat p, Category.assoc, Category.assoc,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, w]

lemma liftTriangle [F.IsLeftAdjoint] (ex : Specs.GeoVolumeTwo.EtaDerived.exactness.{u,u+1})
    (nat : SingleNatural F unitIso)
    {S : ShortComplex (C)} {T : ShortComplex (D)}
    (h : S.ShortExact) (k : T.ShortExact)
    {a : F.obj S.X₁ ⟶ T.X₁} {b : F.obj S.X₂ ⟶ T.X₂} {z : F.obj S.X₃ ⟶ T.X₃}
    (w : F.map S.f ≫ b = a ≫ T.f) (w' : F.map S.g ≫ z = b ≫ T.g) :
    ∃ φ : (derive F).mapTriangle.obj (triangle h) ⟶ triangle k,
      φ.hom₁ = singleLift F unitIso a ∧ φ.hom₂ = singleLift F unitIso b ∧ φ.hom₃ = singleLift F unitIso z := by

  have := h.epi_g
  have : (singleFunctor (D) 0 ⋙ ι).Full :=
    inferInstanceAs (DerivedCategory.singleFunctor (D) 0).Full
  have : (singleFunctor (D) 0 ⋙ ι).Faithful :=
    inferInstanceAs (DerivedCategory.singleFunctor (D) 0).Faithful
  have : (singleFunctor (D) 0).Full := Functor.Full.of_comp_faithful _ ι
  have : (singleFunctor (D) 0).Faithful := Functor.Faithful.of_comp _ ι
  have h₁ := (derive F).map_distinguished _ ((ex _).1 h)
  obtain ⟨v,hv,hv'⟩ := complete_distinguished_triangle_morphism _ _ h₁ ((ex _).1 k)
    (singleLift F unitIso a) (singleLift F unitIso b) (singleSquare nat w)
  refine ⟨⟨_,_,v,singleSquare nat w,hv,hv'⟩,rfl,rfl,?_⟩
  exact cancelSingle (singleFunctor (D) 0) (Low.onSingle F unitIso S.X₂)
    (Low.onSingle F unitIso S.X₃) (F.map S.g) _ (nat S.g) (Z := T.X₃) v (singleLift F unitIso z)
    (hv.trans (singleSquare nat w').symm)

end

section
variable {C D : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [EnoughInjectives D]
    {F : C ⥤ D} [F.Additive] {R : D ⥤ C} [R.Additive]
    {G : C ⥤ AddCommGrpCat.{u}} {J : D ⥤ AddCommGrpCat.{u}} [G.Additive] [J.Additive]
    (adj : derive F ⊣ derive R) (e : R ⋙ G ≅ J) [IsIso (comparison e)]
    (ui : IsIso F.rightDerivedFunctorPlusUnit)

def pullHigher {A : C} {B : D} (a : F.obj A ⟶ B) (n : ℕ) :
    (higher G n).obj A ⟶ (higher J n).obj B :=
  (homologyFunctor AddCommGrpCat.{u} n).map
    ((derive G).map (adj.homEquiv _ _ (singleLift F ui a)) ≫
      inv ((comparison e).app (Low.one B)))

lemma higherSquare (nat : SingleNatural F ui)
    {A B : C} {A' B' : D} {p : A ⟶ B} {q : A' ⟶ B'}
    {a : F.obj A ⟶ A'} {b : F.obj B ⟶ B'} (w : F.map p ≫ b = a ≫ q) (n : ℕ) :
    (higher G n).map p ≫ pullHigher adj e ui b n =
      pullHigher adj e ui a n ≫ (higher J n).map q := by
  let u := (singleFunctor _ 0).map p
  let v := (singleFunctor _ 0).map q
  let g := derive G
  let j := derive J
  let l := adj.homEquiv _ _ (singleLift F ui a)
  let m := adj.homEquiv _ _ (singleLift F ui b)
  have sq : u ≫ m = l ≫ (derive R).map v := by
    unfold l m
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
    exact congrArg (adj.homEquiv _ _) (singleSquare nat w)
  have eq : g.map u ≫ g.map m ≫ inv ((comparison e).app (Low.one B')) =
      (g.map l ≫ inv ((comparison e).app (Low.one A'))) ≫ j.map v := by
    have he := (inv (comparison e)).naturality v
    simp only [NatIso.isIso_inv_app, CategoryTheory.Functor.comp_map] at he
    rw [← Category.assoc, ← g.map_comp, sq, g.map_comp, Category.assoc, Category.assoc]
    exact congrArg (g.map l ≫ ·) he
  let Hn := homologyFunctor AddCommGrpCat.{u} n
  exact (Hn.map_comp (g.map u) _).symm.trans ((congrArg Hn.map eq).trans (Hn.map_comp _ _))

def connecting (G : C ⥤ AddCommGrpCat.{u}) [G.Additive] {S : ShortComplex C} (h : S.ShortExact) :
    (higher G 0).obj S.X₃ ⟶ (higher G 1).obj S.X₁ :=
  (homologyFunctor AddCommGrpCat.{u} 0).homologySequenceδ
    ((derive G).mapTriangle.obj (triangle h)) 0 1 rfl

lemma higherBoundary [F.IsLeftAdjoint] [NatTrans.CommShift adj.unit ℤ]
    [NatTrans.CommShift (comparison e) ℤ]
    (ex : Specs.GeoVolumeTwo.EtaDerived.exactness.{u,u+1})
    (nat : SingleNatural F ui)
    {S : ShortComplex C} {T : ShortComplex D}
    (h : S.ShortExact) (k : T.ShortExact)
    {a : F.obj S.X₁ ⟶ T.X₁} {b : F.obj S.X₂ ⟶ T.X₂} {z : F.obj S.X₃ ⟶ T.X₃}
    (w : F.map S.f ≫ b = a ≫ T.f) (w' : F.map S.g ≫ z = b ≫ T.g) :
    pullHigher adj e ui z 0 ≫ connecting J k = connecting G h ≫ pullHigher adj e ui a 1 := by
  have : NatTrans.CommShift (asIso (comparison e)).hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (comparison e) ℤ)
  obtain ⟨v,v₁,_,v₃⟩ := liftTriangle ex nat h k w w'
  obtain ⟨t₁,_,t₃⟩ := transposeComponents adj (asIso (comparison e)) v
  rw [v₁] at t₁
  rw [v₃] at t₃
  have m := (homologyFunctor AddCommGrpCat.{u} 0).homologySequenceδ_naturality
    (transposeTriangle adj (asIso (comparison e)) v) 0 1 rfl
  rw [t₃,t₁] at m
  simp only [asIso_inv, NatIso.isIso_inv_app] at m
  exact m
end

/-! Degree zero for left-exact functors. -/

section
open HomologicalComplex
variable {C : Type (u+1)} {D : Type*} [Category.{u+1} C] [Category* D] [Abelian C] [Abelian D]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]

lemma mappedAtZero {I J : CochainComplex C ℤ}
    [I.IsStrictlyGE 0] [J.IsStrictlyGE 0] (i : I ⟶ J) [QuasiIso i] :
    IsIso (homologyMap ((G.mapHomologicalComplex _).map i) 0) := by
  have h (K : CochainComplex C ℤ) [K.IsStrictlyGE 0] :
      G.PreservesLeftHomologyOf (K.sc 0) :=
    G.preservesLeftHomology_of_zero_f _ ((CochainComplex.isZero_of_isStrictlyGE K 0 ((ComplexShape.up ℤ).prev 0)
      (by simp)).eq_of_src _ _)
  have := h I
  have := h J
  let φ := (shortComplexFunctor C (.up ℤ) 0).map i
  have a := ShortComplex.mapHomologyIso_hom_naturality φ G
  have : IsIso (ShortComplex.homologyMap φ) := inferInstanceAs (IsIso (homologyMap i 0))
  apply (isIso_comp_right_iff _ ((J.sc 0).mapHomologyIso G).hom).mp
  erw [a]
  infer_instance

variable [EnoughInjectives C]
lemma unitAtZero (A : C) :
    IsIso ((homologyFunctor D 0).map (G.rightDerivedFunctorPlusUnit.app (Low.stalkComplex A))) := by
  let I := injectiveResolution A
  let K : CochainComplex.Plus C := ⟨I.cochainComplex,0,inferInstance⟩
  let i : Low.stalkComplex A ⟶ K := ObjectProperty.homMk I.ι'
  have hi : IsIso (Q.map i) := by
    apply Localization.inverts Q (CochainComplex.Plus.quasiIso C)
    rw [CochainComplex.Plus.quasiIso_iff]
    exact inferInstanceAs (QuasiIso I.ι')
  have hk : ∀ n, Injective (K.obj.X n) := fun n =>
    inferInstanceAs (Injective (I.cochainComplex.X n))
  have hu : IsIso (G.rightDerivedFunctorPlusUnit.app K) := by
    simp only [Functor.rightDerivedFunctorPlusUnit_app]
    infer_instance
  let H := homologyFunctor D 0
  have hmap : IsIso (H.map (Q.map (G.mapCochainComplexPlus.map i))) := by
    have := mappedAtZero G I.ι'
    let e := DerivedCategory.homologyFunctorFactors D 0
    apply (isIso_comp_right_iff _ (e.hom.app (G.mapCochainComplexPlus.obj K).obj)).mp
    erw [e.hom.naturality (G.mapCochainComplexPlus.map i).hom]
    exact IsIso.comp_isIso' (by infer_instance) this
  apply (isIso_comp_right_iff _ (H.map ((derive G).map (Q.map i)))).mp
  rw [← H.map_comp]
  erw [← G.rightDerivedFunctorPlusUnit.naturality i, H.map_comp]
  exact IsIso.comp_isIso' hmap (by infer_instance)
end

section
variable {D : Type*} [Category* D] [Abelian D]
def middleIso (S : ShortComplex D) (h : S.f = 0) (k : S.g = 0) : S.X₂ ≅ S.homology := by
  have := S.isIso_iCycles k
  exact (asIso S.iCycles).symm ≪≫ S.asIsoHomologyπ h

lemma middleNat {S T : ShortComplex D} (a : S ⟶ T)
    (h : S.f = 0) (k : S.g = 0) (h' : T.f = 0) (k' : T.g = 0) :
    (middleIso S h k).hom ≫ ShortComplex.homologyMap a =
      a.τ₂ ≫ (middleIso T h' k').hom := by
  have := S.isIso_iCycles k
  have := T.isIso_iCycles k'
  rw [← cancel_epi S.iCycles]
  simp only [middleIso, Iso.trans_hom, Iso.symm_hom, asIso_inv,
    ← Category.assoc, IsIso.hom_inv_id, Category.id_comp, ← ShortComplex.cyclesMap_i a,
    ShortComplex.asIsoHomologyπ_hom]
  rw [ShortComplex.homologyπ_naturality, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc]

variable {C : Type (u+1)} [Category.{u+1} C] [Abelian C] [EnoughInjectives C]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]

abbrev concentrated (A : C) := (G.mapCochainComplexPlus.obj (Low.stalkComplex A)).obj

def atZero (A : C) : G.obj A ≅ (concentrated G A).homology 0 := by
  refine middleIso ((concentrated G A).sc 0) ?_ ?_
  · exact G.map_zero _ _
  · exact G.map_zero _ _

def zeroIso (A : C) : G.obj A ≅ (higher G 0).obj A := by
  have := unitAtZero G A
  exact atZero G A ≪≫ ((DerivedCategory.homologyFunctorFactors D 0).app
    (concentrated G A)).symm ≪≫ asIso ((homologyFunctor D 0).map
      (G.rightDerivedFunctorPlusUnit.app (Low.stalkComplex A)))

variable {B : Type (u+1)} [Category.{u+1} B] [Abelian B] [EnoughInjectives B]
    (J : B ⥤ D) [J.Additive] [PreservesFiniteLimits J]

lemma zeroSquare {A : C} {M : B} (t : concentrated G A ⟶ concentrated J M)
    (b : (higher G 0).obj A ⟶ (higher J 0).obj M)
    (h : (DerivedCategory.homologyFunctorFactors D 0).inv.app (concentrated G A) ≫
        (homologyFunctor D 0).map (G.rightDerivedFunctorPlusUnit.app (Low.stalkComplex A)) ≫ b =
      HomologicalComplex.homologyMap t 0 ≫
        (DerivedCategory.homologyFunctorFactors D 0).inv.app (concentrated J M) ≫
        (homologyFunctor D 0).map (J.rightDerivedFunctorPlusUnit.app (Low.stalkComplex M))) :
    (zeroIso G A).hom ≫ b = t.f 0 ≫ (zeroIso J M).hom := by
  have e : (atZero G A).hom ≫ HomologicalComplex.homologyMap t 0 =
      t.f 0 ≫ (atZero J M).hom :=
    middleNat ((HomologicalComplex.shortComplexFunctor D (.up ℤ) 0).map t)
      (G.map_zero _ _) (G.map_zero _ _) (J.map_zero _ _) (J.map_zero _ _)
  simp only [zeroIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, asIso_hom, Category.assoc]
  rw [h,← Category.assoc,e,Category.assoc]
end

section
variable {C D : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [EnoughInjectives D]
    {F : C ⥤ D} [F.Additive] {R : D ⥤ C} [R.Additive]
    {G : C ⥤ AddCommGrpCat.{u}} {J : D ⥤ AddCommGrpCat.{u}} [G.Additive] [J.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteLimits J]
    (adj : derive F ⊣ derive R) (e : R ⋙ G ≅ J) [IsIso (comparison e)]
    (ui : IsIso F.rightDerivedFunctorPlusUnit)

lemma pullZeroSquare {A : C} {M : D} (a : F.obj A ⟶ M)
    (l : Low.stalkComplex A ⟶ R.mapCochainComplexPlus.obj (Low.stalkComplex M))
    (eq : adj.homEquiv _ _ (singleLift F ui a) =
      Q.map l ≫ R.rightDerivedFunctorPlusUnit.app (Low.stalkComplex M))
    (h : let U := fun (K : CochainComplex.Plus C) =>
            (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 0).inv.app
              (G.mapCochainComplexPlus.obj K).obj ≫
            (homologyFunctor AddCommGrpCat.{u} 0).map (G.rightDerivedFunctorPlusUnit.app K)
         U (Low.stalkComplex A) ≫ (homologyFunctor AddCommGrpCat.{u} 0).map
           ((derive G).map (Q.map l ≫ R.rightDerivedFunctorPlusUnit.app (Low.stalkComplex M)) ≫
             inv ((comparison e).app (Low.one M))) =
           HomologicalComplex.homologyMap
             (G.mapCochainComplexPlus.map l ≫ e.hom.mapCochainComplexPlus.app (Low.stalkComplex M)).hom 0 ≫
             (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 0).inv.app (concentrated J M) ≫
             (homologyFunctor AddCommGrpCat.{u} 0).map (J.rightDerivedFunctorPlusUnit.app (Low.stalkComplex M))) :
    (zeroIso G A).hom ≫ pullHigher adj e ui a 0 =
      (G.map (l.hom.f 0) ≫ e.hom.app M) ≫ (zeroIso J M).hom := by
  refine zeroSquare G J
    (G.mapCochainComplexPlus.map l ≫ e.hom.mapCochainComplexPlus.app (Low.stalkComplex M)).hom _ ?_
  unfold pullHigher
  rw [eq,← Category.assoc]
  exact h
end

/-! Transporting the calculations of units and Picard torsion. -/

section
variable (s : Derived.System AddCommGrpCat.{u} c) (f : X ⟶ Y)
    (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))

abbrev changeRoots (n q : ℕ) :=
  Slice.pullCohomology s f hf (rootsPull r (c := c) s.adj f n) q

end

open Specs.GeoVolumeTwo.EtaAffineBoundary
section
variable {A B A' B' : Type*} [CommGroup A] [CommGroup B] [CommGroup A'] [CommGroup B']
    {g : A →* B} {h : A' →* B'}

lemma torsionTransport (u : A ≃* A') (v : B ≃* B') (w : ∀ x, h (u x) = v (g x))
    (t : Torsion d g) : Torsion d h := by
  intro b hb
  obtain ⟨y,rfl⟩ := v.surjective b
  obtain ⟨x,⟨hx,hy⟩,uniq⟩ := t y (v.injective (by rw [map_pow,hb,map_one]))
  refine ⟨u x,⟨by rw [← map_pow,hx,map_one],by rw [w,hy]⟩,?_⟩
  rintro z ⟨hz,hzy⟩
  obtain ⟨a,rfl⟩ := u.surjective z
  rw [w] at hzy
  exact congrArg u (uniq a ⟨u.injective (by rw [map_pow,hz,map_one]),v.injective hzy⟩)

lemma powersTransport (u : A ≃* A') (v : B ≃* B') (w : ∀ x, h (u x) = v (g x))
    (t : Powers d g) : Powers d h := by
  constructor
  · intro x
    obtain ⟨a,rfl⟩ := u.surjective x
    rw [w]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨y,rfl⟩ := v.surjective b
      obtain ⟨z,hz⟩ := (t.1 a).mp ⟨y,v.injective (by rw [map_pow,hb])⟩
      exact ⟨u z,by rw [← map_pow,hz]⟩
    · rintro ⟨z,hz⟩
      exact ⟨h z,by rw [← map_pow,hz,w]⟩
  · intro b
    obtain ⟨y,rfl⟩ := v.surjective b
    obtain ⟨x,z,rfl⟩ := t.2 y
    exact ⟨u x,v z,by rw [w,map_mul,map_pow]⟩
end

open SchemeFoundations.LineBundles (pullbackLineBundle pullbackPic tensorLineBundle)
open Torsors
lemma picTorsion (pc : Specs.GeoVolumeTwo.EtaPic.comparison.{u})
    (s : Derived.System AddCommGrpCat.{u} c) (f : X ⟶ Y)
    (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))
    (ht : Torsion d (pullbackPic f)) :
    Torsion d (changeRoots r s f hf 0 1).hom.toMultiplicative := by
  obtain ⟨e,_,_,_,_,mul,nat,_⟩ := pc r
  let u (Z : Scheme.{u}) : Pic Z ≃* Multiplicative (H1 (Gm r Z)) :=
    { toEquiv := (e Z).trans Multiplicative.ofAdd
      map_mul' := by
        intro a b
        refine Quotient.inductionOn₂ a b ?_
        intro L K
        exact mul Z L K (tensorLineBundle L K).property }
  refine torsionTransport (u Y) (u X) ?_ ht
  intro a
  refine Quotient.inductionOn a ?_
  intro L
  exact nat s f hf L (pullbackLineBundle f L).property

section
open Specs.GeoVolumeTwo.EtaAffineBoundary
variable (s : Derived.System AddCommGrpCat.{u} c) (f : X ⟶ Y)
    (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))

abbrev rootsZero (X : Scheme.{u}) (n : ℕ) :
    AddCommGrpCat.of (Roots n X) ≅ (H AddCommGrpCat.{u} X 0).obj (rootsSheaf r X n) :=
  zeroIso (sections AddCommGrpCat.{u} X) (rootsSheaf r X n)

lemma sectionRoots (n : ℕ) :
    (sections AddCommGrpCat.{u} Y).map (rootsDirect r c f n) ≫
      (Slice.sectionsIso AddCommGrpCat.{u} c f).hom.app (rootsSheaf r X n) =
        AddCommGrpCat.ofHom (resRoot n f) := by
  apply ConcreteCategory.hom_ext
  intro x
  let g : X ⟶ pullback (𝟙 Y) f := (Slice.overIdentity f).inv.left
  change resRoot n g (resRoot n (pullback.fst (𝟙 Y) f) x) = resRoot n f x
  have e : g ≫ pullback.snd (𝟙 Y) f = 𝟙 X := (Slice.overIdentity f).inv.w
  have h : pullback.fst (𝟙 Y) f = pullback.snd (𝟙 Y) f ≫ f := by
    simpa using pullback.condition (f := 𝟙 Y) (g := f)
  have hg : g ≫ pullback.fst (𝟙 Y) f = f := by rw [h,← Category.assoc,e,Category.id_comp]
  exact (resRoot_comp n g (pullback.fst (𝟙 Y) f) x).symm.trans
    (congrArg (fun t => resRoot n t x) hg)

def ZeroNatural : Prop :=
  ∀ n : ℕ, (rootsZero r Y n).hom ≫ changeRoots r s f hf n 0 =
    AddCommGrpCat.ofHom (resRoot n f) ≫ (rootsZero r X n).hom

lemma rootsZeroIso {k : Type u} [Field k] [IsAlgClosed k] [IsIntegral X] [IsIntegral Y]
    (z : ZeroNatural r s f hf) (i : k →+* Γ(Y, ⊤))
    (hd : 0 < d) (hu : IsUnit (d : k)) : IsIso (changeRoots r s f hf d 0) := by
  have : IsIso (AddCommGrpCat.ofHom (resRoot d f)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (rootsBijective f i hd hu)
  apply (isIso_comp_left_iff (rootsZero r Y d).hom _).mp
  rw [z d]
  infer_instance

def globalUnits (X : Scheme.{u}) :
    Γ(X, ⊤)ˣ ≃* Multiplicative ((H AddCommGrpCat.{u} X 0).obj (Gm r X)) where
  toFun u := Multiplicative.ofAdd ((rootsZero r X 0).hom
    (Additive.ofMul ⟨u,(mem_rootsOfUnity _ _).mpr (pow_zero u)⟩ : Roots 0 X))
  invFun x := (show Roots 0 X from (rootsZero r X 0).inv x.toAdd).toMul.val
  left_inv u := by
    change (show Roots 0 X from (rootsZero r X 0).inv ((rootsZero r X 0).hom _)).toMul.val = u
    rw [← ConcreteCategory.comp_apply,Iso.hom_inv_id]
    rfl
  right_inv x := by
    change Multiplicative.ofAdd ((rootsZero r X 0).hom ((rootsZero r X 0).inv x.toAdd)) = x
    rw [← ConcreteCategory.comp_apply,Iso.inv_hom_id]
    rfl
  map_mul' u v := by
    let t (a : Γ(X, ⊤)ˣ) : Roots 0 X :=
      Additive.ofMul ⟨a,(mem_rootsOfUnity _ _).mpr (pow_zero a)⟩
    exact map_add (rootsZero r X 0).hom.hom (t u) (t v)

lemma unitsPowers (z : ZeroNatural r s f hf)
    (hp : Powers d (Units.map f.appTop.hom.toMonoidHom)) :
    Powers d (changeRoots r s f hf 0 0).hom.toMultiplicative := by
  refine powersTransport (globalUnits r Y) (globalUnits r X) ?_ hp
  intro a
  exact ConcreteCategory.congr_hom (z 0)
    (Additive.ofMul ⟨a,(mem_rootsOfUnity _ _).mpr (pow_zero a)⟩ : Roots 0 Y)
end

section
variable (s : Derived.System AddCommGrpCat.{u} c) (f : X ⟶ Y)
    (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))

def NaturalPull : Prop :=
  letI := s.add f
  SingleNatural (inverseImage AddCommGrpCat.{u} f) (s.law f).1

lemma kummerSquares (ex : Specs.GeoVolumeTwo.EtaDerived.exactness.{u,u+1})
    (co : Specs.GeoVolumeTwo.EtaDerived.composite.{u,u})
    (compat : Specs.GeoVolumeTwo.EtaKummer.compatibility.{u})
    (nat : NaturalPull s f)
    {w : kummerIn r Y d ≫ kummerPower r Y d = 0}
    {w' : kummerIn r X d ≫ kummerPower r X d = 0}
    (h : (ShortComplex.mk _ _ w).ShortExact) (k : (ShortComplex.mk _ _ w').ShortExact) :
    changeRoots r s f hf 0 0 ≫ boundaryMap r k = boundaryMap r h ≫ changeRoots r s f hf d 1 ∧
    (H AddCommGrpCat.{u} Y 1).map (kummerIn r Y d) ≫ changeRoots r s f hf 0 1 =
      changeRoots r s f hf d 1 ≫ (H AddCommGrpCat.{u} X 1).map (kummerIn r X d) := by
  have := s.add f
  have := s.inj f
  have := (s.adj f).isLeftAdjoint
  have := (s.law f).2.1
  let e := Slice.sectionsIso AddCommGrpCat.{u} c f
  have := (co e).2
  have : IsIso (comparison e) := hf
  obtain ⟨a,b⟩ := compat r (c := c) s.adj f d
  exact ⟨higherBoundary (F := inverseImage AddCommGrpCat.{u} f) (R := direct AddCommGrpCat.{u} c f) (G := sections AddCommGrpCat.{u} Y) (J := sections AddCommGrpCat.{u} X) (s.derivedAdj f) e (s.law f).1 ex nat h k a b,
    higherSquare (F := inverseImage AddCommGrpCat.{u} f) (R := direct AddCommGrpCat.{u} c f) (G := sections AddCommGrpCat.{u} Y) (J := sections AddCommGrpCat.{u} X) (s.derivedAdj f) e (s.law f).1 nat a 1⟩

include r in
lemma rootsIffConstant {k : Type u} [Field k] [IsAlgClosed k]
    (triv : Specs.GeoVolumeTwo.EtaKummer.trivialization.{u}) (nat : NaturalPull s f)
    (i : k →+* Γ(Y, ⊤)) (hd : 0 < d) (hu : IsUnit (d : k)) (n : ℕ) :
    IsIso (changeRoots r s f hf d n) ↔
    IsIso (Slice.pullCohomology s f hf
      (((s.adj f).homEquiv _ _).symm (constantMap c f d)) n) := by
  have := s.add f
  obtain ⟨e,e',he⟩ := compatibleTrivialization r triv c f i hd hu
  have w : (inverseImage AddCommGrpCat.{u} f).map e.hom ≫ rootsPull r (c := c) s.adj f d =
      ((s.adj f).homEquiv _ _).symm (constantMap c f d) ≫ e'.hom := by
    unfold rootsPull
    rw [← Adjunction.homEquiv_naturality_left_symm,
      ← Adjunction.homEquiv_naturality_right_symm,he]
  have sq : (H AddCommGrpCat.{u} Y n).map e.hom ≫ changeRoots r s f hf d n =
      Slice.pullCohomology s f hf (((s.adj f).homEquiv _ _).symm (constantMap c f d)) n ≫
        (H AddCommGrpCat.{u} X n).map e'.hom :=
    higherSquare (F := inverseImage AddCommGrpCat.{u} f) (R := direct AddCommGrpCat.{u} c f) (G := sections AddCommGrpCat.{u} Y) (J := sections AddCommGrpCat.{u} X) (s.derivedAdj f) (Slice.sectionsIso AddCommGrpCat.{u} c f) (s.law f).1 nat w n
  rw [← isIso_comp_left_iff ((H AddCommGrpCat.{u} Y n).map e.hom)
      (changeRoots r s f hf d n), sq, isIso_comp_right_iff]
end

section
open Specs.GeoVolumeTwo.EtaAffineBoundary
open SchemeFoundations.LineBundles (pullbackPic)
variable (s : Derived.System AddCommGrpCat.{u} c) (f : X ⟶ Y)
    (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))

lemma firstRoots (ex : Specs.GeoVolumeTwo.EtaDerived.exactness.{u,u+1})
    (co : Specs.GeoVolumeTwo.EtaDerived.composite.{u,u})
    (compat : Specs.GeoVolumeTwo.EtaKummer.compatibility.{u})
    (hk : Specs.GeoVolumeTwo.EtaKummer.exactSequence.{u})
    (pc : Specs.GeoVolumeTwo.EtaPic.comparison.{u})
    (nat : NaturalPull s f) (z : ZeroNatural r s f hf)
    (hd : 0 < d) (hu : IsUnit (d : Γ(Y, ⊤)))
    (hp : Powers d (Units.map f.appTop.hom.toMonoidHom))
    (ht : Torsion d (pullbackPic f)) : IsIso (changeRoots r s f hf d 1) := by
  have hu' : IsUnit (d : Γ(X, ⊤)) := by
    rw [← map_natCast f.appTop.hom]
    exact hu.map _
  obtain ⟨w,h⟩ := kummerShort r hk hd hu
  obtain ⟨w',k⟩ := kummerShort r hk hd hu'
  obtain ⟨l,b⟩ := kummerSquares r s f hf ex co compat nat h k
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact segmentComparison (changeRoots r s f hf d 1).hom.toMultiplicative
    (kummerSegment r ex h) (kummerSegment r ex k) (unitsPowers r s f hf z hp)
    (picTorsion r pc s f hf ht) (fun x => ConcreteCategory.congr_hom l.symm x.toAdd)
      (fun x => ConcreteCategory.congr_hom b.symm x.toAdd)

end

include r in
lemma connectedRoots {k : Type u} [Field k] [IsAlgClosed k]
    (ex : Specs.GeoVolumeTwo.EtaDerived.exactness.{u,u+1})
    (co : Specs.GeoVolumeTwo.EtaDerived.composite.{u,u})
    (compat : Specs.GeoVolumeTwo.EtaKummer.compatibility.{u})
    (hk : Specs.GeoVolumeTwo.EtaKummer.exactSequence.{u})
    (triv : Specs.GeoVolumeTwo.EtaKummer.trivialization.{u})
    (pc : Specs.GeoVolumeTwo.EtaPic.comparison.{u})
    (cv : Specs.GeoVolumeTwo.EtaCurveUnits.vanishing.{u})
    (ic : Specs.GeoVolumeTwo.Curves.integralCurve_iff.{u})
    (comp : Specs.GeoVolumeTwo.EtaAffineBoundary.completion.{u})
    (bc : Specs.GeoVolumeTwo.EtaAffineBoundary.comparison.{u})
    (U : SchemeOverRing k) [IsAffine U.left] [ConnectedSpace U.left]
    (h : IsSmoothCurve U.hom) (hd : 1 ≤ d) (hu : IsUnit (d : k))
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] :
    let f := GeoVolumeTwo.projection U (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    ∀ (s : Derived.System AddCommGrpCat.{u} c)
      (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f))),
      NaturalPull s f → ZeroNatural r s f hf →
      ∀ q : ℕ, IsIso (changeRoots r s f hf d q) := by
  intro f s hf nat z q
  let i : k →+* Γ(U.left, ⊤) :=
    U.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  obtain ⟨_,hi,_,ht,hp⟩ := extensionData ic comp bc U h hd hu K
  obtain ⟨_,_,_,_,_,_,hb⟩ := comp U h
  have := hb.1
  match q with
  | 0 =>
    exact rootsZeroIso r s f hf z i hd hu
  | 1 =>
    have hg : IsUnit (d : Γ(U.left, ⊤)) := by rw [← map_natCast i]; exact hu.map _
    exact firstRoots r s f hf ex co compat hk pc nat z hd hg hp ht
  | n+2 =>
    apply (rootsIffConstant r s f hf triv nat i hd hu (n+2)).mpr
    exact connectedHigh r ex hk triv pc cv c ic comp bc U h hd hu K (n+2) (by omega) _

/-! Decomposition of the smooth affine curve. -/

lemma clopenCurve {k : Type u} [Field k] (U : SchemeOverRing k)
    [IsAffine U.left] (h : IsSmoothCurve U.hom)
    (j : X ⟶ U.left) [IsOpenImmersion j] (hc : IsClosed (Set.range j)) :
    IsAffine X ∧ IsSmoothCurve (j ≫ U.hom) := by
  have := IsClosedImmersion.of_isPreimmersion j hc
  have := h.1.1
  have := h.1.2.1
  have : SmoothOfRelativeDimension 1 U.hom := h.2
  refine ⟨isAffine_of_isAffineHom j,⟨inferInstance,inferInstance,?_⟩,?_⟩
  · intro V hv
    have hv' : j '' V ∈ irreducibleComponents U.left := by
      refine ⟨hv.1.image _ j.continuous.continuousOn,?_⟩
      intro W hw hsub
      have hn : (W ∩ Set.range j).Nonempty := by
        obtain ⟨x,hx⟩ := hv.1.1
        exact ⟨j x,hsub ⟨x,hx,rfl⟩,x,rfl⟩
      have le := hv.2 (hw.preimage j.isOpenEmbedding hn) (Set.image_subset_iff.mp hsub)
      have hw' := (subset_closure_inter_of_isPreirreducible_of_isOpen hw.2
        j.isOpenEmbedding.isOpen_range hn).trans (closure_minimal Set.inter_subset_right hc)
      intro y hy
      obtain ⟨x,rfl⟩ := hw' hy
      exact ⟨x,le hy,rfl⟩
    let e := j.isOpenEmbedding.toIsEmbedding.homeomorphImage V
    exact (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).trans (h.1.2.2 _ hv')
  · exact inferInstanceAs (SmoothOfRelativeDimension (0+1) (j ≫ U.hom))

open TopologicalSpace
lemma finiteComponents (T : Type u) [TopologicalSpace T] [NoetherianSpace T] :
    Finite (ConnectedComponents T) := by
  let b : irreducibleComponents T → ConnectedComponents T :=
    fun W => ConnectedComponents.mk W.property.1.1.choose
  have := (NoetherianSpace.finite_irreducibleComponents (α := T)).to_subtype
  apply Finite.of_surjective b
  intro y
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe y
  let W : irreducibleComponents T := ⟨_,irreducibleComponent_mem_irreducibleComponents x⟩
  exact ⟨W,ConnectedComponents.coe_eq_coe'.mpr
    (W.property.1.2.isPreconnected.subset_connectedComponent
      (show x ∈ W.val from mem_irreducibleComponent) W.property.1.1.choose_spec)⟩

lemma componentCover {k : Type u} [Field k] (U : SchemeOverRing k)
    [IsAffine U.left] (h : IsSmoothCurve U.hom) :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → U.left.Opens),
      (∀ i, IsClosed (V i : Set U.left) ∧ ConnectedSpace (V i).toScheme ∧
        IsAffine (V i).toScheme ∧ IsSmoothCurve ((V i).ι ≫ U.hom)) ∧
      ∀ x : U.left, ∃! i, x ∈ V i := by
  have := h.1.1
  have := LocallyOfFiniteType.isLocallyNoetherian U.hom
  have : AlgebraicGeometry.IsNoetherian U.left := ⟨⟩
  let I := ConnectedComponents U.left
  have : Finite I := finiteComponents U.left
  let W (i : I) : Set U.left := ConnectedComponents.mk ⁻¹' {i}
  have hw (i : I) : IsClosed (W i) ∧ _root_.IsConnected (W i) := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
    unfold W
    rw [connectedComponents_preimage_singleton]
    exact ⟨isClosed_connectedComponent,isConnected_connectedComponent⟩
  have ho (i : I) : IsOpen (W i) := by
    rw [← isClosed_compl_iff]
    have e : (W i)ᶜ = ⋃ j : {j : I // j ≠ i}, W j := by
      ext x
      simp only [Set.mem_compl_iff,Set.mem_iUnion,W,Set.mem_preimage,Set.mem_singleton_iff]
      exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,fun ⟨j,h⟩ => h.symm ▸ j.property⟩
    rw [e]
    exact isClosed_iUnion_of_finite fun j => (hw j).1
  let V : I → U.left.Opens := fun i => ⟨W i,ho i⟩
  refine ⟨I,this,V,fun i => ?_,fun x => ⟨ConnectedComponents.mk x,rfl,fun j hj => Eq.symm hj⟩⟩
  refine ⟨(hw i).1,isConnected_iff_connectedSpace.mp (hw i).2,clopenCurve U h (V i).ι ?_⟩
  rw [Scheme.Opens.range_ι]
  exact (hw i).1

/-! Sections on disjoint opens and their induced higher functors. -/

section
abbrev evaluateAt (V : X.Etale) :=
  Slice.inclusion AddCommGrpCat.{u} X ⋙ Slice.atObject AddCommGrpCat.{u} V

def restrictAt {U V : X.Etale} (j : V ⟶ U) :
    evaluateAt U ⟶ evaluateAt V where
  app F := F.obj.map j.op
  naturality _ _ t := (t.hom.naturality j.op).symm

/-- On a disjoint cover, maps into sections can be glued without any matching conditions. -/
lemma glueDisjoint (cover : Specs.GeoVolumeTwo.EtaSite.coverIff.{u,u})
    {ι : Type u} {V : ι → X.Etale} {U : X.Etale} (j : ∀ i, V i ⟶ U)
    (hm : ∀ i, Mono (j i).left)
    (hu : ∀ x : U.left, ∃! i, x ∈ Set.range (j i).left)
    (F : AbSheaf X) {A : AddCommGrpCat.{u}} (t : ∀ i, A ⟶ F.obj.obj (op (V i))) :
    ∃! g : A ⟶ F.obj.obj (op U), ∀ i, g ≫ F.obj.map (j i).op = t i := by
  have hj := (cover j).mpr (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (hu x).exists)
  apply F.property.existsUnique_amalgamation_ofArrows j hj t
  intro W i k a b w
  by_cases h : Nonempty W.left
  · obtain ⟨x⟩ := h
    have eq : a.left ≫ (j i).left = b.left ≫ (j k).left :=
      congrArg (fun m : W ⟶ U => m.left) w
    have h' : i = k := (hu ((a.left ≫ (j i).left) x)).unique
      ⟨a.left x,rfl⟩ ⟨b.left x,congrArg (fun m : W.left ⟶ U.left => m x) eq.symm⟩
    subst k
    have : a = b := by
      apply MorphismProperty.Over.Hom.ext
      exact (cancel_mono (j i).left).mp eq
    rw [this]
  · have := not_nonempty_iff.mp h
    let e : ∀ _ : ULift.{u} Empty, W ⟶ W := fun _ => 𝟙 W
    have he := (cover e).mpr (Set.eq_univ_of_forall fun x => isEmptyElim x)
    exact F.property.hom_ext_ofArrows e he (fun i => isEmptyElim i)

lemma splitSections (cover : Specs.GeoVolumeTwo.EtaSite.coverIff.{u,u})
    {ι : Type u} [Fintype ι] {V : ι → X.Etale} {U : X.Etale} (j : ∀ i, V i ⟶ U)
    (hm : ∀ i, Mono (j i).left)
    (hu : ∀ x : U.left, ∃! i, x ∈ Set.range (j i).left) :
    ∃ e : ∀ i, evaluateAt (V i) ⟶ evaluateAt U,
      (∑ i, restrictAt (j i) ≫ e i) = 𝟙 _ ∧
      (∀ i, e i ≫ restrictAt (j i) = 𝟙 _) ∧
      ∀ i k, i ≠ k → e i ≫ restrictAt (j k) = 0 := by
  classical
  have hj := (cover j).mpr (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (hu x).exists)
  let t (i : ι) (F : AbSheaf X) (k : ι) : F.obj.obj (op (V i)) ⟶ F.obj.obj (op (V k)) :=
    if h : i = k then eqToHom (by rw [h]) else 0
  choose b hb using fun i F => (glueDisjoint cover j hm hu F (t i F)).exists
  let e (i : ι) : evaluateAt (V i) ⟶ evaluateAt U :=
    { app := b i
      naturality := by
        intro F G a
        apply G.property.hom_ext_ofArrows j hj
        intro k
        change (a.hom.app _ ≫ b i G) ≫ _ = (b i F ≫ a.hom.app _) ≫ _
        rw [Category.assoc, hb, Category.assoc, ← a.hom.naturality, ← Category.assoc (b i F), hb]
        by_cases h : i = k
        · subst k; simp [t]
        · simp [t,h] }
  have ed (i : ι) : e i ≫ restrictAt (j i) = 𝟙 _ := by
    apply NatTrans.ext; funext F
    exact (hb i F i).trans (by simp [t])
  have en (i k : ι) (h : i ≠ k) : e i ≫ restrictAt (j k) = 0 := by
    apply NatTrans.ext; funext F
    exact (hb i F k).trans (by simp [t,h])
  refine ⟨e,?_,ed,en⟩
  have eq (k : ι) : (∑ i, restrictAt (j i) ≫ e i) ≫ restrictAt (j k) = restrictAt (j k) := by
    rw [Preadditive.sum_comp,Finset.sum_eq_single k]
    · rw [Category.assoc,ed,Category.comp_id]
    · intro i _ h
      rw [Category.assoc,en i k h,comp_zero]
    · simp
  apply NatTrans.ext; funext F
  apply F.property.hom_ext_ofArrows j hj
  intro k
  rw [NatTrans.id_app,Category.id_comp]
  exact NatTrans.congr_app (eq k) F
end

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [EnoughInjectives C] {F G L : C ⥤ D} [F.Additive] [G.Additive] [L.Additive]
  (A : C) (n : ℕ)

def higherMap (a : F ⟶ G) : (higher F n).obj A ⟶ (higher G n).obj A :=
  (homologyFunctor D n).map (a.rightDerivedFunctorPlus.app ((singleFunctor _ 0).obj A))

lemma higherMap_comp (a : F ⟶ G) (b : G ⟶ L) :
    higherMap A n (a ≫ b) = higherMap A n a ≫ higherMap A n b := by
  unfold higherMap
  rw [NatTrans.rightDerivedFunctorPlus_comp,NatTrans.comp_app,CategoryTheory.Functor.map_comp]

lemma higherMap_sum {ι : Type*} [Fintype ι] (a : ι → (F ⟶ G)) :
    higherMap A n (∑ i, a i) = ∑ i, higherMap A n (a i) := by
  let T := (evaluation (DerivedCategory.Plus C) (DerivedCategory.Plus D)).obj
    ((singleFunctor _ 0).obj A)
  let h : (F ⟶ G) →+ ((higher F n).obj A ⟶ (higher G n).obj A) :=
    (homologyFunctor D n).mapAddHom.comp
      (T.mapAddHom.comp NatTrans.rightDerivedFunctorPlusAddMonoidHom)
  exact map_sum h a Finset.univ

lemma higherMap_id : higherMap A n (𝟙 F) = 𝟙 _ := by
  simp [higherMap]

lemma higherMap_zero : higherMap A n (0 : F ⟶ G) = 0 := by
  simp [higherMap]

lemma zeroOfPieces {ι : Type*} [Fintype ι] {V : ι → C ⥤ D} [∀ i, (V i).Additive]
    (p : ∀ i, F ⟶ V i) (e : ∀ i, V i ⟶ F) (h : (∑ i, p i ≫ e i) = 𝟙 F)
    (z : ∀ i, IsZero ((higher (V i) n).obj A)) : IsZero ((higher F n).obj A) := by
  rw [IsZero.iff_id_eq_zero,← higherMap_id,← h,higherMap_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [higherMap_comp,(z i).eq_of_src (higherMap A n (e i)) 0,comp_zero]
end

section
variable (s : Derived.System AddCommGrpCat.{u} c)
include s in
lemma evalRootsZero (post : Specs.GeoVolumeTwo.EtaSlice.exactPost.{u,u+1,u})
    (sl : Specs.GeoVolumeTwo.EtaSlice.groups.{u})
    (pull : Specs.GeoVolumeTwo.EtaGm.pullIso.{u})
    (U : X.Etale) (hd : 0 < d) (hu : IsUnit (d : Γ(X, ⊤))) (q : ℕ)
    (h : IsZero ((H AddCommGrpCat.{u} U.left q).obj (rootsSheaf r U.left d))) :
    IsZero ((higher (evaluateAt U) q).obj (rootsSheaf r X d)) := by
  obtain ⟨e,_⟩ := post (Slice.inclusion AddCommGrpCat.{u} X)
    (Slice.atObject AddCommGrpCat.{u} U) q
  obtain ⟨_,v,_⟩ := (sl c s).2.1 q
  have := pull r (c := c) s.adj U.hom d hd hu
  exact h.of_iso (e.app (Low.one (rootsSheaf r X d)) ≪≫ (v U).app _ ≪≫
    (H AddCommGrpCat.{u} U.left q).mapIso (asIso (rootsPull r (c := c) s.adj U.hom d)))

abbrev openChart (V : X.Opens) : X.Etale :=
  MorphismProperty.Over.mk ⊤ V.ι (by infer_instance)
abbrev chartMap (V : X.Opens) : openChart V ⟶ Slice.identityObject X :=
  MorphismProperty.Over.homMk V.ι (Category.comp_id _) trivial

lemma zeroFromOpenCover (cover : Specs.GeoVolumeTwo.EtaSite.coverIff.{u,u})
    {ι : Type u} [Finite ι] (V : ι → X.Opens) (hu : ∀ x : X, ∃! i, x ∈ V i)
    (F : AbSheaf X) (q : ℕ)
    (h : ∀ i, IsZero ((higher (evaluateAt (openChart (V i))) q).obj F)) :
    IsZero ((H AddCommGrpCat.{u} X q).obj F) := by
  have := Fintype.ofFinite ι
  have hm (i : ι) : Mono (chartMap (V i)).left := inferInstanceAs (Mono (V i).ι)
  have hh : ∀ x : X, ∃! i, x ∈ Set.range (V i).ι := by
    simp only [Scheme.Opens.range_ι]
    exact hu
  obtain ⟨e,he,_⟩ := splitSections cover (fun i => chartMap (V i)) hm hh
  exact zeroOfPieces F q (fun i => restrictAt (chartMap (V i))) e he h
end

/-- A map compatible with the projections of two finite decompositions is
invertible if all its components are invertible. -/
lemma isoOfComponents {D : Type*} [Category* D] [Preadditive D]
    {ι : Type*} [Fintype ι] {A B : D} {V W : ι → D} (g : A ⟶ B)
    (p : ∀ i, A ⟶ V i) (e : ∀ i, V i ⟶ A)
    (q : ∀ i, B ⟶ W i) (t : ∀ i, W i ⟶ B)
    (a : (∑ i, p i ≫ e i) = 𝟙 A) (b : (∑ i, q i ≫ t i) = 𝟙 B)
    (d : ∀ i, e i ≫ p i = 𝟙 _) (o : ∀ i k, i ≠ k → e i ≫ p k = 0)
    (u : ∀ i, V i ≅ W i) (sq : ∀ i, g ≫ q i = p i ≫ (u i).hom) : IsIso g := by
  classical
  let l := ∑ i, q i ≫ (u i).inv ≫ e i
  refine ⟨l,?_,?_⟩
  · unfold l
    rw [Preadditive.comp_sum,← a]
    exact Finset.sum_congr rfl fun i _ => by rw [← Category.assoc,sq,Category.assoc,Iso.hom_inv_id_assoc]
  · have aux (k : ι) : l ≫ p k = q k ≫ (u k).inv := by
      unfold l
      rw [Preadditive.sum_comp,Finset.sum_eq_single k]
      · rw [Category.assoc,Category.assoc,d,Category.comp_id]
      · intro i _ h
        rw [Category.assoc,Category.assoc,o i k h,comp_zero,comp_zero]
      · simp
    calc
      l ≫ g = (l ≫ g) ≫ ∑ i, q i ≫ t i := by rw [b,Category.comp_id]
      _ = 𝟙 _ := by
        rw [Preadditive.comp_sum,← b]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Category.assoc,← Category.assoc g,sq,Category.assoc,← Category.assoc,
            aux,Category.assoc,Iso.inv_hom_id_assoc]

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [EnoughInjectives C] {F : C ⥤ D} [F.Additive]
  (A : C) (n : ℕ)
lemma splitHigher {ι : Type*} [Fintype ι] {V : ι → C ⥤ D} [∀ i, (V i).Additive]
    (p : ∀ i, F ⟶ V i) (e : ∀ i, V i ⟶ F) (h : (∑ i, p i ≫ e i) = 𝟙 F)
    (d : ∀ i, e i ≫ p i = 𝟙 _) (o : ∀ i k, i ≠ k → e i ≫ p k = 0) :
    (∑ i, higherMap A n (p i) ≫ higherMap A n (e i)) = 𝟙 _ ∧
    (∀ i, higherMap A n (e i) ≫ higherMap A n (p i) = 𝟙 _) ∧
    ∀ i k, i ≠ k → higherMap A n (e i) ≫ higherMap A n (p k) = 0 := by
  refine ⟨?_,fun i => ?_, fun i k hik => ?_⟩
  · simpa only [higherMap_sum,higherMap_comp,higherMap_id] using congrArg (higherMap A n) h
  · rw [← higherMap_comp,d,higherMap_id]
  · rw [← higherMap_comp,o i k hik,higherMap_zero]
end

include r in
lemma affineVanishing {k : Type u} [Field k] [IsAlgClosed k]
    (ex : Specs.GeoVolumeTwo.EtaDerived.exactness.{u,u+1})
    (hk : Specs.GeoVolumeTwo.EtaKummer.exactSequence.{u})
    (triv : Specs.GeoVolumeTwo.EtaKummer.trivialization.{u})
    (pc : Specs.GeoVolumeTwo.EtaPic.comparison.{u})
    (cv : Specs.GeoVolumeTwo.EtaCurveUnits.vanishing.{u})
    (s : Derived.System AddCommGrpCat.{u} c)
    (post : Specs.GeoVolumeTwo.EtaSlice.exactPost.{u,u+1,u})
    (sl : Specs.GeoVolumeTwo.EtaSlice.groups.{u})
    (pull : Specs.GeoVolumeTwo.EtaGm.pullIso.{u})
    (ic : Specs.GeoVolumeTwo.Curves.integralCurve_iff.{u})
    (comp : Specs.GeoVolumeTwo.EtaAffineBoundary.completion.{u})
    (bc : Specs.GeoVolumeTwo.EtaAffineBoundary.comparison.{u})
    (U : SchemeOverRing k) [IsAffine U.left]
    (h : IsSmoothCurve U.hom) (hd : 1 ≤ d) (hu : IsUnit (d : k))
    (q : ℕ) (hq : 1 < q) :
    IsZero ((H AddCommGrpCat.{u} U.left q).obj (coeff U.left d)) := by
  let i : k →+* Γ(U.left, ⊤) :=
    U.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hg : IsUnit (d : Γ(U.left, ⊤)) := by rw [← map_natCast i]; exact hu.map _
  obtain ⟨ι,fin,V,hV,hu'⟩ := componentCover U h
  have : NeZero (d : k) := ⟨hu.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k d
  obtain ⟨e,_⟩ := triv r k d hd hu ζ hζ U.left i
  refine IsZero.of_iso ?_ ((H AddCommGrpCat.{u} U.left q).mapIso e)
  have cover : Specs.GeoVolumeTwo.EtaSite.coverIff.{u,u} :=
    fun f => Scheme.ofArrows_mem_smallEtaleTopology_iff f
  refine zeroFromOpenCover cover V hu' _ _ ?_
  intro a
  obtain ⟨_,conn,aff,sm⟩ := hV a
  let W : SchemeOverRing k := Over.mk ((V a).ι ≫ U.hom)
  have : ConnectedSpace W.left := conn
  have : IsAffine W.left := aff
  have z := connectedVanish r ex hk triv pc cv c ic comp bc W sm hd hu q hq
  let j : k →+* Γ(W.left, ⊤) := W.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  obtain ⟨e',_⟩ := triv r k d hd hu ζ hζ W.left j
  exact evalRootsZero r s post sl pull (openChart (V a)) hd hg q
    (z.of_iso ((H AddCommGrpCat.{u} W.left q).mapIso e'.symm))

/-! Ordinary composition laws and the componentwise reduction for field extensions. -/

section
variable {Z : Scheme.{u}} (c : continuousChange.{u}) (p : X ⟶ Y) (q : Y ⟶ Z)
  (a : X ⟶ Z) (w : a = p ≫ q)
include w in
lemma composeRoots (n : ℕ) :
    rootsDirect r c q n ≫ (direct AddCommGrpCat c q).map (rootsDirect r c p n) ≫
      (directComp AddCommGrpCat c p q a w).hom.app (rootsSheaf r X n) =
      rootsDirect r c a n := by
  subst a
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  let g := ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤)
    p q).hom.app U.unop).left
  change (𝟙 _ ≫ AddCommGrpCat.ofHom (resRoot n g)) (resRoot n (pullback.fst (pullback.snd U.unop.hom q) p) (resRoot n (pullback.fst U.unop.hom q) x)) = _
  rw [Category.id_comp]
  exact (congrArg (resRoot n g) (resRoot_comp n _ _ x).symm).trans
    ((resRoot_comp n g _ x).symm.trans
      (congrArg (fun t => resRoot n t x)
        (MorphismProperty.Over.pullbackComp_left_fst_fst p q U.unop)))

open Slice
include w in
lemma composeSections (M : AbSheaf X) :
    (sectionsIso AddCommGrpCat.{u} c a).inv.app M ≫
      (sections AddCommGrpCat.{u} Z).map
        ((directComp AddCommGrpCat c p q a w).inv.app M) =
    (sectionsIso AddCommGrpCat.{u} c p).inv.app M ≫
      (sectionsIso AddCommGrpCat.{u} c q).inv.app ((direct AddCommGrpCat c p).obj M) := by
  let g := (MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤)
    p q a w).inv.app (identityObject Z)
  change M.obj.map (overIdentity a).hom.op ≫ (M.obj.map g.op ≫ 𝟙 _) =
    M.obj.map (overIdentity p).hom.op ≫ M.obj.map ((change p).map (overIdentity q).hom).op
  rw [Category.comp_id,← M.obj.map_comp,← M.obj.map_comp,← op_comp,← op_comp]
  have he : g ≫ (overIdentity a).hom = (change p).map (overIdentity q).hom ≫
      (overIdentity p).hom := by
    apply MorphismProperty.Over.Hom.ext
    exact (MorphismProperty.Over.w (g ≫ (overIdentity a).hom)).trans
      (MorphismProperty.Over.w ((change p).map (overIdentity q).hom ≫ (overIdentity p).hom)).symm
  rw [he]
end

section
variable {S T : Scheme.{u}} (a : Y ⟶ S) (b : T ⟶ S) (V : Y.Opens)

abbrev extendedInclusion : pullback (V.ι ≫ a) b ⟶ pullback a b :=
  (pullbackRightPullbackFstIso a b V.ι).inv ≫ pullback.snd V.ι (pullback.fst a b)

lemma extendedSquare :
    extendedInclusion a b V ≫ pullback.fst a b = pullback.fst (V.ι ≫ a) b ≫ V.ι := by
  rw [extendedInclusion, Category.assoc, pullbackRightPullbackFstIso_inv_snd_fst]

lemma extendedRange :
    Set.range (extendedInclusion a b V) = ↑((pullback.fst a b) ⁻¹ᵁ V) := by
  rw [extendedInclusion]
  change Set.range (pullback.snd V.ι (pullback.fst a b) ∘
    ⇑(pullbackRightPullbackFstIso a b V.ι).inv) = _
  rw [Set.range_comp, Set.range_eq_univ.mpr (show Function.Surjective (pullbackRightPullbackFstIso a b V.ι).inv from (pullbackRightPullbackFstIso a b V.ι).inv.homeomorph.surjective),
    Set.image_univ, IsOpenImmersion.range_pullbackSnd, Scheme.Opens.opensRange_ι]

abbrev extendedChart : (pullback a b).Etale :=
  MorphismProperty.Over.mk ⊤ (extendedInclusion a b V) (by unfold extendedInclusion; infer_instance)

end

section
variable {S T : Scheme.{u}} (a : Y ⟶ S) (b : T ⟶ S)
lemma glueExtended {ι : Type u} [Finite ι] (V : ι → Y.Opens)
    (hv : ∀ x : Y, ∃! i, x ∈ V i)
    {F : AbSheaf Y} {G : AbSheaf (pullback a b)} (n : ℕ)
    (g : (H AddCommGrpCat.{u} Y n).obj F ⟶ (H AddCommGrpCat.{u} (pullback a b) n).obj G)
    (u : ∀ i, (higher (evaluateAt (openChart (V i))) n).obj F ≅
      (higher (evaluateAt (extendedChart a b (V i))) n).obj G)
    (sq : ∀ i, g ≫ higherMap G n (restrictAt (toIdentity (extendedChart a b (V i)))) =
      higherMap F n (restrictAt (chartMap (V i))) ≫ (u i).hom) : IsIso g := by
  have := Fintype.ofFinite ι
  have cover : Specs.GeoVolumeTwo.EtaSite.coverIff.{u,u} :=
    fun f => Scheme.ofArrows_mem_smallEtaleTopology_iff f
  have hm (i : ι) : Mono (chartMap (V i)).left := inferInstanceAs (Mono (V i).ι)
  have hh : ∀ x : Y, ∃! i, x ∈ Set.range (V i).ι := by
    simp only [Scheme.Opens.range_ι]
    exact hv
  obtain ⟨e,he,hd,hn⟩ := splitSections cover (fun i => chartMap (V i)) hm hh
  obtain ⟨ha,da,oa⟩ := splitHigher F n (fun i => restrictAt (chartMap (V i))) e he hd hn
  have km (i : ι) : Mono (toIdentity (extendedChart a b (V i))).left := by
    change Mono (extendedInclusion a b (V i))
    unfold extendedInclusion
    infer_instance
  have kh : ∀ x : (pullback a b : Scheme), ∃! i, x ∈ Set.range (extendedInclusion a b (V i)) := by
    intro x
    simp only [extendedRange]
    exact hv (pullback.fst a b x)
  obtain ⟨t,ht,td,tn⟩ := splitSections cover (fun i => toIdentity (extendedChart a b (V i))) km kh
  have hb := (splitHigher G n (fun i => restrictAt (toIdentity (extendedChart a b (V i))))
    t ht td tn).1
  exact isoOfComponents g _ (fun i => higherMap F n (e i)) _ (fun i => higherMap G n (t i))
    ha hb da oa u sq
end

/-- Reduction to connected curves for a contravariant cohomology map
which agrees with restriction to étale charts. -/
lemma reduceConnected {k : Type u} [Field k] [IsAlgClosed k]
    (U : SchemeOverRing k) [IsAffine U.left] (h : IsSmoothCurve U.hom)
    {T : Scheme.{u}} (b : T ⟶ Spec (.of k)) (n : ℕ)
    (F : ∀ X : Scheme.{u}, AbSheaf X)
    (g : ∀ {X Y : Scheme.{u}}, (X ⟶ Y) →
      ((H AddCommGrpCat.{u} Y n).obj (F Y) ⟶ (H AddCommGrpCat.{u} X n).obj (F X)))
    (mul : ∀ {X Y Z : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ Z), g q ≫ g p = g (p ≫ q))
    (res : ∀ {X : Scheme.{u}}, (k →+* Γ(X, ⊤)) → ∀ V : X.Etale,
      ∃ e : (higher (evaluateAt V) n).obj (F X) ≅ (H AddCommGrpCat.{u} V.left n).obj (F V.left),
        higherMap (F X) n (restrictAt (toIdentity V)) ≫ e.hom = g V.hom)
    (conn : ∀ (W : SchemeOverRing k) [IsAffine W.left] [ConnectedSpace W.left],
        IsSmoothCurve W.hom → IsIso (g (GeoVolumeTwo.projection W b))) :
    IsIso (g (GeoVolumeTwo.projection U b)) := by
  let f := pullback.fst U.hom b
  let i := U.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  let j := f.appTop.hom.comp i
  obtain ⟨ι,fin,V,hV,hv⟩ := componentCover U h
  choose e he using fun a => res i (openChart (V a))
  choose t ht using fun a => res j (extendedChart U.hom b (V a))
  have hn (a : ι) : IsIso (g (pullback.fst ((V a).ι ≫ U.hom) b)) := by
    let W : SchemeOverRing k := Over.mk ((V a).ι ≫ U.hom)
    obtain ⟨_,cc,aff,sm⟩ := hV a
    have : ConnectedSpace W.left := cc
    have : IsAffine W.left := aff
    exact conn W sm
  refine glueExtended U.hom b V hv n (g f)
    (fun a => e a ≪≫ asIso (g (pullback.fst ((V a).ι ≫ U.hom) b)) ≪≫ (t a).symm) ?_
  intro a
  rw [← cancel_mono (t a).hom, Category.assoc, ht a]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [← Category.assoc (higherMap (F U.left) n (restrictAt (chartMap (V a)))), show higherMap (F U.left) n (restrictAt (chartMap (V a))) ≫
      (e a).hom = g (V a).ι from he a, mul, mul]
  exact congrArg (fun p => g p) (extendedSquare U.hom b (V a))

section
variable (s : Derived.System AddCommGrpCat.{u} c)
  (hc : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))

/-- Functoriality of the cohomology maps for the sheaves of roots. -/
lemma changeRoots_comp (comp : Specs.GeoVolumeTwo.EtaPullComposition.composition.{u})
    {Z : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) (d n : ℕ) :
    changeRoots r s q (hc q) d n ≫ changeRoots r s p (hc p) d n =
      changeRoots r s (p ≫ q) (hc _) d n := by
  have h := comp s p q _ rfl (hc p) (hc q) (hc _)
    (composeSections c p q _ rfl) (rootsDirect r c q d) (rootsDirect r c p d) n
  rw [composeRoots r c p q _ rfl d] at h
  exact h

/-- Identify restriction to a chart with pullback on roots. -/
lemma changeRoots_restrict (res : Specs.GeoVolumeTwo.EtaPullRestriction.restriction.{u})
    (pull : Specs.GeoVolumeTwo.EtaGm.pullIso.{u})
    (hd : 0 < d) (hg : IsUnit (d : Γ(X, ⊤))) (V : X.Etale) (n : ℕ) :
    ∃ e : (higher (evaluateAt V) n).obj (rootsSheaf r X d) ≅
      (H AddCommGrpCat.{u} V.left n).obj (rootsSheaf r V.left d),
      higherMap (rootsSheaf r X d) n (restrictAt (toIdentity V)) ≫ e.hom =
        changeRoots r s V.hom (hc V.hom) d n := by
  have := pull r (c := c) s.adj V.hom d hd hg
  exact res c s V (hc V.hom) _ _ (rootsPull r (c := c) s.adj V.hom d) n
end

section
variable (s : Derived.System AddCommGrpCat.{u} c) (f : X ⟶ Y)
    (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))

lemma naturalPull : NaturalPull s f := by
  have := s.add f
  exact fun {_ _} p => EtaLowEdge.oneNat (inverseImage AddCommGrpCat.{u} f) (s.law f).1 p

/-- Degree zero pullback is the ordinary restriction of global roots. -/
lemma zeroNatural : ZeroNatural r s f hf := by
  intro n
  have := s.add f
  have := hf
  let a := rootsPull r (c := c) s.adj f n
  let l := EtaPic.adjArrow (s.adj f) a
  have hl : l.hom.f 0 = rootsDirect r c f n :=
    (EtaPic.adjArrow_zero (s.adj f) a).trans
      (((s.adj f).homEquiv _ _).apply_symm_apply (rootsDirect r c f n))
  have z := pullZeroSquare (F := inverseImage AddCommGrpCat.{u} f)
    (R := direct AddCommGrpCat.{u} c f) (G := sections AddCommGrpCat.{u} Y)
    (J := sections AddCommGrpCat.{u} X) (s.derivedAdj f)
    (Slice.sectionsIso AddCommGrpCat.{u} c f) (s.law f).1 a l
    (EtaPic.adjArrow_derived (s.adj f) (s.derivedAdj f) (s.law f) a)
    (EtaPic.liftOnSections_homology (Slice.sectionsIso AddCommGrpCat.{u} c f) l 0)
  refine z.trans ?_
  have h := congrArg (fun j : rootsSheaf r Y n ⟶
      (direct AddCommGrpCat.{u} c f).obj (rootsSheaf r X n) =>
    (sections AddCommGrpCat.{u} Y).map j ≫
      (Slice.sectionsIso AddCommGrpCat.{u} c f).hom.app (rootsSheaf r X n)) hl
  exact congrArg (fun j => j ≫ (rootsZero r X n).hom) (h.trans (sectionRoots r (c := c) f n))
end

/-- Invertible constant coefficients on smooth affine curves (ETA-A03). -/
theorem affineCurve : Specs.GeoVolumeTwo.ETAA03.affineCurve.{u} := by
  intro k _ _ U _ h d hd hu
  constructor
  · let c₀ : continuousChange.{u} := EtaDerived.systems.{u}.1
    obtain ⟨s₀⟩ := (EtaDerived.systems.{u}.2.2.2 c₀).1
    exact affineVanishing EtaGm.descent EtaDerived.exactness.{u,u+1}
      EtaKummer.exactSequence EtaKummer.trivialization EtaPic.comparison EtaCurveUnits.vanishing
      s₀ EtaSlice.exactPost.{u,u+1,u} EtaSlice.groups EtaGm.pullIso (@Curves.integralCurve_iff)
      EtaAffineBoundary.completion EtaAffineBoundary.comparison U h hd hu
  · intro K _ _ _ f c s
    obtain ⟨hc,_⟩ := (EtaSlice.groups c s).2.1 0
    refine ⟨hc f, ?_⟩
    intro n
    let i : k →+* Γ(U.left, ⊤) :=
      U.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
    apply (rootsIffConstant EtaGm.descent s f (hc f) EtaKummer.trivialization
      (naturalPull s f) i hd hu n).mp
    refine reduceConnected U h (Spec.map (CommRingCat.ofHom (algebraMap k K))) n
      (fun X => rootsSheaf EtaGm.descent X d)
      (fun p => changeRoots EtaGm.descent s p (hc p) d n) ?_ ?_ ?_
    · intro X Y Z p q
      exact changeRoots_comp EtaGm.descent s hc EtaPullComposition.composition p q d n
    · intro X j V
      have hg : IsUnit (d : Γ(X, ⊤)) := by rw [← map_natCast j]; exact hu.map _
      exact changeRoots_restrict EtaGm.descent s hc EtaPullRestriction.restriction
        EtaGm.pullIso hd hg V n
    · intro W _ _ hW
      exact connectedRoots EtaGm.descent EtaDerived.exactness.{u,u+1}
        EtaDerived.composite.{u,u} EtaKummer.compatibility EtaKummer.exactSequence
        EtaKummer.trivialization EtaPic.comparison EtaCurveUnits.vanishing
        (@Curves.integralCurve_iff) EtaAffineBoundary.completion EtaAffineBoundary.comparison
        W hW hd hu K s (hc _) (naturalPull s _) (zeroNatural EtaGm.descent s _ (hc _)) n

end GeoVolumeTwo.ETAA03
