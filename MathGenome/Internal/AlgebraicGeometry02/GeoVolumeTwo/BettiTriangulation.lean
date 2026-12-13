import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FieldExtensionDimension
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiTriangulation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ComplexPoints
import MathGenome.Internal.RepresentationTheoryDeepening.RepTheorySurvey.Geometric.RealPolynomialChartTriangulation
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry Geometry Set Topology
open GeoVolumeTwo.Analytification GeoVolumeTwo.ComplexPoints
open RepTheorySurvey.Geometric.RealPolynomialChartTriangulationSpecs
open RepTheorySurvey.Geometric.RealPolynomialChartTriangulation
open private restrictComplex closure_intrinsicInterior_convexHull_finset from
  MathGenome.Internal.RepresentationTheoryDeepening.RepTheorySurvey.Geometric.RealPolynomialChartTriangulation

noncomputable section
namespace GeoVolumeTwo.BettiTriangulation
variable {n : ℕ}

/-- A closed union of open faces contains the closed hull of each of those faces. -/
theorem closed_subcomplex {K : ComplexOf n} (hK : K.faces.Finite)
    {S : Set K.space} (hu : IsUnionOfFaceInteriors K S) (hc : IsClosed S) :
    subcomplexSpace K S := by
  have hspace : IsClosed K.space :=
    hK.isClosed_biUnion fun t _ => t.finite_toSet.isClosed_convexHull ℝ
  let T := Subtype.val '' S
  have ht : IsClosed T := hspace.isClosedEmbedding_subtypeVal.isClosedMap _ hc
  refine ⟨restrictComplex K T, fun _ hs => hs.1, ?_⟩
  obtain ⟨A, hA, he⟩ := hu
  ext x
  rw [mem_preimage, SimplicialComplex.mem_space_iff]
  constructor
  · intro hx
    rw [he] at hx
    obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
    refine ⟨s, ⟨hA hs, ?_⟩, intrinsicInterior_subset hx⟩
    rw [← closure_intrinsicInterior_convexHull_finset (K.nonempty_of_mem_faces (hA hs))]
    apply closure_minimal _ ht
    intro y hy
    refine ⟨⟨y, SimplicialComplex.convexHull_subset_space (hA hs)
      (intrinsicInterior_subset hy)⟩, ?_, rfl⟩
    rw [he]
    exact mem_iUnion₂.mpr ⟨s, hs, hy⟩
  · rintro ⟨s,hs,hx⟩
    obtain ⟨y,hy,heq⟩ := hs.2 hx
    exact (Subtype.ext heq : y = x) ▸ hy

def SignSet {σ : Type} (S : Set (σ → ℝ)) :=
  ∃ P : Finset (MvPolynomial σ ℝ), IsUnionOfSignCells P S

theorem compatible_of_embedding
    (f : ProjectivePoints n → Ambient n) (hf : IsEmbedding f)
    (hs : ∀ Z : Set (projectiveSpace base n).left, IsLocallyClosed Z → SignSet (f '' locus Z))
    (m : ℕ) (Z : Set (projectiveSpace base n).left)
    (A : Fin m → Set (projectiveSpace base n).left)
    (hz : IsLocallyClosed Z) (hc : IsCompact (locus Z)) (ha : ∀ i, IsLocallyClosed (A i)) :
    ∃ (K : ComplexOf n) (e : K.space ≃ₜ locus Z), K.faces.Finite ∧
      ∀ i, let S := (fun x => (e x).val) ⁻¹' locus (A i)
           IsUnionOfFaceInteriors K S ∧ (IsClosed S → subcomplexSpace K S) := by
  classical
  obtain ⟨P,hP⟩ := hs Z hz
  choose Q hQ using fun i => hs _ (ha i)
  let R := P ∪ Finset.univ.biUnion Q
  have hR : IsUnionOfSignCells R (f '' locus Z) :=
    fun _ _ h => hP fun p hp => h p (Finset.mem_union_left _ hp)
  obtain ⟨K, e, hK, he⟩ := compactSignTriangulation _ R _ (hc.image hf.continuous) hR
  let g := hf.homeomorphImage (locus Z)
  refine ⟨K, e.trans g.symm, hK, fun i => ?_⟩
  have hi := he (f '' locus (A i)) (fun _ _ h => hQ i fun p hp =>
    h p (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩)))
  have eq : (fun x => (e x).val) ⁻¹' (f '' locus (A i)) =
      (fun x => ((e.trans g.symm) x).val) ⁻¹' locus (A i) := by
    ext x
    have hx : f (g.symm (e x)).val = (e x).val := congrArg Subtype.val (g.apply_symm_apply (e x))
    simp only [mem_preimage, Homeomorph.trans_apply, ← hx, hf.injective.mem_set_image]
  rw [eq] at hi
  exact ⟨hi, closed_subcomplex hK hi⟩

open ComplexPoints.Projective
open scoped ComplexConjugate
open Specs.SchemeFoundations.RelativeProjectiveSpace

def mass (v : Idx n → ℂ) : ℂ := ∑ i, v i * conj (v i)

lemma mass_ne (z : Projective.Vector n) : mass z.val ≠ 0 := by
  obtain ⟨i,hi⟩ := nonzero_coord z
  have h : 0 < ∑ j, Complex.normSq (z.val j) :=
    Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  simpa [mass, Complex.mul_conj] using
    (show ((∑ j, Complex.normSq (z.val j) : ℝ) : ℂ) ≠ 0 by exact_mod_cast h.ne')

def entry (v : Idx n → ℂ) (i j : Idx n) := v i * conj (v j) / mass v

def encode (v : Idx n → ℂ) : Ambient n := fun (i,j,b) =>
  if b then (entry v i j).im else (entry v i j).re

def readEntry (x : Ambient n) (i j : Idx n) : ℂ :=
  ⟨x (i,j,false), x (i,j,true)⟩

@[simp] lemma read_encode (v : Idx n → ℂ) (i j : Idx n) :
    readEntry (encode v) i j = entry v i j := rfl

lemma encode_smul (c : ℂˣ) (v : Idx n → ℂ) : encode (c • v) = encode v := by
  have he (i j : Idx n) :
      (c • v) i * conj ((c • v) j) = (c.val * conj c.val) * (v i * conj (v j)) := by
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, map_mul]
    ring
  have hm : mass (c • v) = (c.val * conj c.val) * mass v := by
    simp only [mass, he, Finset.mul_sum]
  have hh (i j : Idx n) : entry (c • v) i j = entry v i j := by
    rw [entry, he, hm, mul_div_mul_left _ _ (mul_ne_zero c.ne_zero
      (by simp))]
    rfl
  funext ⟨i,j,b⟩
  simp only [encode, hh]

def column (x : Ambient n) (j : Idx n) : Idx n → ℂ := fun i => readEntry x i j

lemma column_encode (z : Projective.Vector n) (j : Idx n) :
    column (encode z.val) j = (conj (z.val j) / mass z.val) • z.val := by
  funext i
  simp only [column, read_encode, entry, Pi.smul_apply, smul_eq_mul]
  ring

variable (C : StandardCharts base n)

/-- Real and imaginary parts of the rank-one Hermitian projector onto a complex line. -/
def projector (x : ProjectivePoints n) : Ambient n :=
  encode ((quotientMap C).surjective x).choose.val

lemma projector_quotient (z : Projective.Vector n) :
    projector C (quotient C z) = encode z.val := by
  obtain ⟨c,hc⟩ := (Projective.fiber C _ z).mp ((quotientMap C).surjective (quotient C z)).choose_spec
  unfold projector
  conv => rhs; rw [hc, encode_smul]

lemma quotient_column (z : Projective.Vector n) (j : Idx n)
    (hj : column (encode z.val) j ≠ 0) :
    quotient C ⟨column (encode z.val) j,hj⟩ = quotient C z := by
  symm
  apply (Projective.fiber C _ _).mpr
  have h : conj (z.val j) / mass z.val ≠ 0 := by
    intro he
    rw [column_encode, he, zero_smul] at hj
    exact hj rfl
  exact ⟨Units.mk0 _ h, column_encode z j⟩

lemma projector_embedding : IsEmbedding (projector C) := by
  have := compact_space n
  have hc : Continuous (projector C) := by
    rw [(quotientMap C).continuous_iff]
    simp only [Function.comp_def, projector_quotient]
    apply continuous_pi
    rintro ⟨i,j,b⟩
    have he : Continuous (fun z : Projective.Vector n => entry z.val i j) := by
      unfold entry
      have hv (k : Idx n) : Continuous (fun z : Projective.Vector n => z.val k) :=
        (continuous_apply k).comp continuous_subtype_val
      exact Continuous.div ((hv i).mul (Complex.continuous_conj.comp (hv j)))
        (continuous_finsetSum _ fun k _ => (hv k).mul (Complex.continuous_conj.comp (hv k))) mass_ne
    cases b
    · exact Complex.continuous_re.comp he
    · exact Complex.continuous_im.comp he
  apply (hc.isClosedEmbedding _).isEmbedding
  intro x y h
  obtain ⟨z,rfl⟩ := (quotientMap C).surjective x
  obtain ⟨w,rfl⟩ := (quotientMap C).surjective y
  rw [projector_quotient, projector_quotient] at h
  obtain ⟨j,hj⟩ := nonzero_coord z
  have hz : column (encode z.val) j ≠ 0 := by
    rw [column_encode]
    exact smul_ne_zero (div_ne_zero (by simpa using hj) (mass_ne z)) z.property
  rw [← quotient_column C z j hz, ← quotient_column C w j (h ▸ hz)]
  exact congrArg (quotient C) (Subtype.ext (congrArg (fun x => column x j) h))

section Sign
variable {σ : Type} {S T : Set (σ → ℝ)}

lemma SignSet.inter (hs : SignSet S) (ht : SignSet T) : SignSet (S ∩ T) := by
  classical
  obtain ⟨P,hp⟩ := hs
  obtain ⟨Q,hq⟩ := ht
  exact ⟨P ∪ Q, fun _ _ h => and_congr
    (hp fun p hp' => h p (Finset.mem_union_left _ hp'))
    (hq fun q hq' => h q (Finset.mem_union_right _ hq'))⟩

lemma SignSet.compl (hs : SignSet S) : SignSet Sᶜ := by
  obtain ⟨P,hp⟩ := hs
  exact ⟨P,fun _ _ h => not_congr (hp h)⟩

lemma sign_forall {ι : Type*} [Finite ι] (p : ι → (σ → ℝ) → Prop)
    (h : ∀ i, SignSet {x | p i x}) : SignSet {x | ∀ i, p i x} := by
  classical
  have := Fintype.ofFinite ι
  choose P hP using h
  exact ⟨Finset.univ.biUnion P, fun _ _ he => forall_congr' fun i =>
    hP i fun q hq => he q (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩)⟩

lemma sign_exists {ι : Type*} [Finite ι] (p : ι → (σ → ℝ) → Prop)
    (h : ∀ i, SignSet {x | p i x}) : SignSet {x | ∃ i, p i x} := by
  simpa only [Set.compl_ofPred, not_forall, not_not] using
    (sign_forall (fun i x => ¬ p i x) (fun i => (h i).compl)).compl

open MvPolynomial
def PolynomialPair (f : (σ → ℝ) → ℂ) :=
  ∃ p q : MvPolynomial σ ℝ, ∀ x, (f x).re = MvPolynomial.eval x p ∧ (f x).im = MvPolynomial.eval x q

variable {f g : (σ → ℝ) → ℂ}

lemma pair_const (c : ℂ) : PolynomialPair (σ := σ) (fun _ => c) :=
  ⟨MvPolynomial.C c.re, MvPolynomial.C c.im, by simp⟩

lemma PolynomialPair.add (hf : PolynomialPair f) (hg : PolynomialPair g) :
    PolynomialPair (fun x => f x + g x) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  exact ⟨a+c,b+d,fun x => by simp [(h x).1,(h x).2,(k x).1,(k x).2]⟩

lemma PolynomialPair.mul (hf : PolynomialPair f) (hg : PolynomialPair g) :
    PolynomialPair (fun x => f x * g x) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  exact ⟨a*c-b*d,a*d+b*c,fun x => by simp [(h x).1,(h x).2,(k x).1,(k x).2]⟩

lemma PolynomialPair.conj (hf : PolynomialPair f) :
    PolynomialPair (fun x => starRingEnd ℂ (f x)) := by
  obtain ⟨a,b,h⟩ := hf
  exact ⟨a,-b,fun x => by simp [(h x).1,(h x).2]⟩

lemma PolynomialPair.zero (hf : PolynomialPair f) : SignSet {x | f x = 0} := by
  classical
  obtain ⟨a,b,h⟩ := hf
  refine ⟨{a,b},fun x y he => ?_⟩
  have hz (p : MvPolynomial σ ℝ) (hp : p ∈ ({a,b} : Finset _)) :
      MvPolynomial.eval x p = 0 ↔ MvPolynomial.eval y p = 0 := by
    rw [le_antisymm_iff,le_antisymm_iff]
    exact and_congr (he p hp).2 (he p hp).1
  simp only [mem_ofPred_eq, Complex.ext_iff,Complex.zero_re,Complex.zero_im,
    (h x).1,(h x).2,(h y).1,(h y).2]
  exact and_congr (hz a (by simp)) (hz b (by simp))

end Sign

section Rational
variable {D : Set (Ambient n)} {f g : Ambient n → ℂ}

def FractionOn (D : Set (Ambient n)) (f : Ambient n → ℂ) :=
  ∃ a b : Ambient n → ℂ, PolynomialPair a ∧ PolynomialPair b ∧
    ∀ x ∈ D, b x ≠ 0 ∧ f x = a x / b x

lemma PolynomialPair.frac (hf : PolynomialPair f) : FractionOn D f :=
  ⟨f,fun _ => 1,hf,pair_const _,by simp⟩

lemma FractionOn.add (h : FractionOn D f) (k : FractionOn D g) :
    FractionOn D (fun x => f x + g x) := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  obtain ⟨c,d,hc,hd,k⟩ := k
  refine ⟨_,_,(ha.mul hd).add (hc.mul hb),hb.mul hd,fun x hx => ?_⟩
  obtain ⟨h₁,e⟩ := h x hx
  obtain ⟨h₂,l⟩ := k x hx
  exact ⟨mul_ne_zero h₁ h₂, by dsimp only; rw [e,l]; field_simp⟩

lemma FractionOn.mul (h : FractionOn D f) (k : FractionOn D g) :
    FractionOn D (fun x => f x * g x) := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  obtain ⟨c,d,hc,hd,k⟩ := k
  exact ⟨_,_,ha.mul hc,hb.mul hd,fun x hx =>
    ⟨mul_ne_zero (h x hx).1 (k x hx).1, by dsimp only; rw [(h x hx).2,(k x hx).2, div_mul_div_comm]⟩⟩

lemma FractionOn.zero (h : FractionOn D f) (hd : SignSet D) :
    SignSet {x | x ∈ D ∧ f x = 0} := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  convert hd.inter ha.zero using 1
  ext x
  exact and_congr_right fun hx => by
    change f x = 0 ↔ a x = 0
    rw [(h x hx).2, div_eq_zero_iff]
    simp [(h x hx).1]

lemma FractionOn.ne (h : FractionOn D f) (hd : SignSet D) :
    SignSet {x | x ∈ D ∧ f x ≠ 0} := by
  convert hd.inter (h.zero hd).compl using 1
  ext x
  exact and_congr_right fun hx => by simp [hx]

lemma FractionOn.eq (h : FractionOn D f) (k : FractionOn D g) (hd : SignSet D) :
    SignSet {x | x ∈ D ∧ f x = g x} := by
  simpa [← sub_eq_add_neg,sub_eq_zero] using (h.add ((pair_const (-1)).frac.mul k)).zero hd

open CategoryTheory
set_option backward.isDefEq.respectTransparency false in
lemma fraction_value {ι : Type} (v : Ambient n → ι → ℂ)
    (hv : ∀ i, FractionOn D (fun x => v x i)) (s : Γ((space ι).left,⊤)) :
    FractionOn D (fun x => value (X := space ι) s ((spaceHomeomorph ι).symm (v x))) := by
  obtain ⟨p,rfl⟩ := affine_polynomial s
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e (x : Points (space ι)) :
        value (X := space ι) ((space ι).hom.appTop a) x =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (origin.hom.appTop a) :=
      congrArg (fun g : origin.left ⟶ base =>
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (g.appTop a)) (Over.w (x : origin ⟶ space ι))
    simp only [MvPolynomial.eval₂Hom_C,e]
    exact (pair_const _).frac
  | add p q hp hq =>
    simp only [map_add,value] at *
    exact hp.add hq
  | mul_X p i hp =>
    have h : FractionOn D (fun x => value (X := space ι) (AffineSpace.coord base i)
        ((spaceHomeomorph ι).symm (v x))) := by
      convert hv i using 1
      exact funext fun x => congrFun ((spaceHomeomorph ι).apply_symm_apply (v x)) i
    simp only [value,map_mul,MvPolynomial.eval₂Hom_X'] at *
    exact hp.mul h

open TopologicalSpace

lemma affine_noetherian (ι : Type) [Finite ι] : NoetherianSpace (space ι).left := by
  have : IsNoetherianRing Γ(base,⊤) := isNoetherianRing_of_ringEquiv ℂ
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv
  exact (AffineSpace.isoOfIsAffine ι base).hom.homeomorph.isEmbedding.isInducing.noetherianSpace

lemma sign_open {ι : Type} [Finite ι] (v : Ambient n → ι → ℂ)
    (hv : ∀ i, FractionOn D (fun x => v x i)) (hd : SignSet D)
    (U : Set (space ι).left) (hu : IsOpen U) :
    SignSet {x | x ∈ D ∧ underlying ((spaceHomeomorph ι).symm (v x)) ∈ U} := by
  have : IsAffine (space ι).left := inferInstanceAs (IsAffine (AffineSpace ι base))
  have := affine_noetherian ι
  let W : (space ι).left.Opens := ⟨U,hu⟩
  choose r hr hx using fun x : U =>
    (isAffineOpen_top (space ι).left).exists_basicOpen_le (V := W) ⟨x.val,x.property⟩ trivial
  let B := fun x : U => ((space ι).left.basicOpen (r x) : Set (space ι).left)
  obtain ⟨s,hs⟩ := (NoetherianSpace.isCompact U).elim_finite_subcover B
    (fun x => ((space ι).left.basicOpen (r x)).isOpen)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩)
  let t := fun x => (spaceHomeomorph ι).symm (v x)
  have eq : {x | x ∈ D ∧ underlying (t x) ∈ U} =
      {x | ∃ i : s, x ∈ D ∧ value (X := space ι) (r i.val) (t x) ≠ 0} := by
    ext x
    constructor
    · rintro ⟨h,hx'⟩
      obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (hs hx')
      exact ⟨⟨i,hi⟩,h,(mem_basic _ _).mp hy⟩
    · rintro ⟨i,h,hi⟩
      exact ⟨h,hr i.val ((mem_basic _ _).mpr hi)⟩
  exact eq.symm ▸ sign_exists _ (fun i => (fraction_value v hv (r i.val)).ne hd)

lemma sign_locallyClosed {ι : Type} [Finite ι] (v : Ambient n → ι → ℂ)
    (hv : ∀ i, FractionOn D (fun x => v x i)) (hd : SignSet D)
    (Z : Set (space ι).left) (hz : IsLocallyClosed Z) :
    SignSet {x | x ∈ D ∧ underlying ((spaceHomeomorph ι).symm (v x)) ∈ Z} := by
  obtain ⟨U,T,hU,hT,rfl⟩ := hz
  convert (sign_open v hv hd U hU).inter (sign_open v hv hd Tᶜ hT.isOpen_compl).compl using 1
  ext x
  simp only [mem_ofPred_eq,mem_inter_iff,mem_compl_iff]
  tauto
end Rational

open CategoryTheory

set_option backward.isDefEq.respectTransparency false in
lemma chart_morphism (i : Idx n) :
    ∃ j : space (Vars i) ⟶ P n, ∀ (z : Projective.Vector n), z.val i ≠ 0 →
      push j ((spaceHomeomorph (Vars i)).symm (normalize z i)) = quotient C z := by
  obtain ⟨e,he,hcoord⟩ := C.affineCoordinates i
  let d := C.affineIso i ≪≫ e
  let O := C.opens i
  let j : space (Vars i) ⟶ P n := Over.homMk (d.inv ≫ O.ι) (by
    rw [Category.assoc, Iso.inv_comp_eq]
    change O.ι ≫ (P n).hom = ((C.affineIso i).hom ≫ e.hom) ≫ _
    rw [Category.assoc]
    exact (C.over i).symm.trans (congrArg (fun f => (C.affineIso i).hom ≫ f) he.symm))
  have hj : IsOpenImmersion j.left := by
    change IsOpenImmersion (d.inv ≫ O.ι)
    infer_instance
  refine ⟨j, fun z hz => ?_⟩
  have h : inside C (quotient C z) i := ((rep C z i).1.mpr hz)
  have hr : quotient C z ∈ Set.range (push j) := by
    rw [ComplexPoints.mem_range]
    change underlying _ ∈ (d.inv ≫ O.ι).opensRange
    rw [Scheme.Hom.opensRange_comp_of_isIso,Scheme.Opens.opensRange_ι]
    exact h
  obtain ⟨p,hp⟩ := hr
  have heq : (spaceHomeomorph (Vars i)) p = normalize z i := by
    funext k
    let a := (p : origin ⟶ space (Vars i)).left
    let b := a ≫ d.inv
    have hb : b ≫ O.ι = (quotient C z : origin ⟶ P n).left :=
      (Category.assoc a d.inv O.ι).trans (congrArg (fun t : origin ⟶ P n => t.left) hp)
    have w := Scheme.Hom.appLE_comp_appLE b O.ι O ⊤ ⊤ (by simp) (by simp)
    have hw : O.ι.appLE O ⊤ (by simp) = O.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; congr 1
    have ht : b.appLE ⊤ ⊤ (by simp) = b.appTop := by
      unfold Scheme.Hom.appTop Scheme.Hom.appLE
      simp
    rw [hw,ht] at w
    have hc : O.topIso.inv (C.coord i k.down.val) = d.hom.appTop (AffineSpace.coord base k) := by
      rw [← hcoord k.down]
      exact Iso.hom_inv_id_apply _ _
    refine Eq.trans ?_ ((rep C z i).2 h k.down.val)
    unfold Projective.ratio Projective.eval
    simp only [← hb]
    rw [← w,CommRingCat.comp_apply,CommRingCat.comp_apply,hc]
    unfold b
    rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,← CommRingCat.comp_apply d.hom.appTop,
      ← Scheme.Hom.comp_appTop,Iso.inv_hom_id,Scheme.Hom.id_appTop]
    rfl
  rw [← heq,Homeomorph.symm_apply_apply,hp]

def patch (i : Idx n) : Set (Ambient n) := {x | readEntry x i i ≠ 0}

lemma pair_read (i j : Idx n) : PolynomialPair (fun x => readEntry x i j) :=
  ⟨MvPolynomial.X (i,j,false), MvPolynomial.X (i,j,true),fun x => by simp [readEntry]⟩

lemma sign_patch (i : Idx n) : SignSet (patch i) := (pair_read i i).zero.compl

def ratios (i : Idx n) (x : Ambient n) (k : Vars i) :=
  readEntry x k.down.val i / readEntry x i i

lemma sign_chart (i : Idx n) (Z : Set (P n).left) (hz : IsLocallyClosed Z) :
    SignSet {x | x ∈ patch i ∧
      underlying ((chart C i).toPoint (ratios i x)) ∈ Z} := by
  obtain ⟨j,hj⟩ := chart_morphism C i
  have hv (k : Vars i) : FractionOn (patch i) (fun x => ratios i x k) :=
    ⟨_,_,pair_read k.down.val i,pair_read i i,fun _ h => ⟨h,rfl⟩⟩
  convert sign_locallyClosed _ hv (sign_patch i) _ (hz.preimage j.left.continuous) using 1
  ext x
  apply and_congr_right
  intro hx
  have hi : column x i i ≠ 0 := hx
  let z : Projective.Vector n := ⟨column x i,fun he => hi (congrFun he i)⟩
  have he : (chart C i).toPoint (ratios i x) =
      push j ((spaceHomeomorph (Vars i)).symm (ratios i x)) :=
    (quotient_chart C z i hi).symm.trans (hj z hi).symm
  rw [he]
  rfl

lemma pair_mass (i : Idx n) : PolynomialPair (fun x => mass (column x i)) := by
  classical
  unfold mass
  generalize (Finset.univ : Finset (Idx n)) = s
  induction s using Finset.induction_on with
  | empty => simpa using (pair_const (σ := Index n) 0)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact ((pair_read j i).mul (pair_read j i).conj).add ih

lemma sign_fixed (i : Idx n) : SignSet {x | x ∈ patch i ∧ encode (column x i) = x} := by
  have he (k l : Idx n) : FractionOn (patch i) (fun x => entry (column x i) k l) := by
    refine ⟨_,_,(pair_read k i).mul (pair_read l i).conj,pair_mass i,fun x hx => ⟨?_,rfl⟩⟩
    exact mass_ne ⟨column x i,fun h => hx (congrFun h i)⟩
  have h := sign_forall (fun k x => ∀ l, x ∈ patch i ∧
    entry (column x i) k l = readEntry x k l) (fun k =>
      sign_forall _ (fun l => (he k l).eq (pair_read k l).frac (sign_patch i)))
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx,h⟩ k l
    exact ⟨hx,congrArg (fun y => readEntry y k l) h⟩
  · intro hx
    refine ⟨(hx i i).1,?_⟩
    funext ⟨k,l,b⟩
    cases b
    · exact congrArg Complex.re (hx k l).2
    · exact congrArg Complex.im (hx k l).2

/-- On each patch a nonzero column recovers the line. Re-encoding it tests membership
in the projector image, and its ratios test membership in the algebraic locus. -/
lemma sign_image (Z : Set (P n).left) (hz : IsLocallyClosed Z) :
    SignSet (projector C '' locus Z) := by
  have h := sign_exists (fun i x =>
    (x ∈ patch i ∧ encode (column x i) = x) ∧
    (x ∈ patch i ∧ underlying ((chart C i).toPoint (ratios i x)) ∈ Z))
    (fun i => (sign_fixed i).inter (sign_chart C i Z hz))
  convert h using 1
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨z,rfl⟩ := (quotientMap C).surjective p
    rw [projector_quotient]
    obtain ⟨i,hi⟩ := nonzero_coord z
    have hd : encode z.val ∈ patch i :=
      div_ne_zero (mul_ne_zero hi (by simpa using hi)) (mass_ne z)
    let w : Projective.Vector n := ⟨column (encode z.val) i,fun he => hd (congrFun he i)⟩
    have hw : quotient C w = quotient C z := quotient_column C z i w.property
    refine ⟨i,⟨hd,?_⟩,hd,?_⟩
    · exact (projector_quotient C w).symm.trans
        ((congrArg (projector C) hw).trans (projector_quotient C z))
    · change underlying ((chart C i).toPoint (Projective.normalize w i)) ∈ Z
      rw [← quotient_chart C w i hd,hw]
      exact hp
  · rintro ⟨i,⟨hd,he⟩,_,hz'⟩
    let w : Projective.Vector n := ⟨column x i,fun h => hd (congrFun h i)⟩
    refine ⟨quotient C w,?_,(projector_quotient C w).trans he⟩
    rw [quotient_chart C w i hd]
    exact hz'

theorem compatible : Specs.GeoVolumeTwo.BettiTriangulation.compatible := by
  intro n
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts base n
  exact compatible_of_embedding _ (projector_embedding C) (sign_image C)

open private ringKrullDim_eq_of_integral_injection from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FieldExtensionDimension

/-! For dimension we use Noether normalization on an affine neighborhood.
For an integral generator, compare its values at points with equal normalization coordinates.
A continuous divided difference is nonzero near a simple root on the diagonal.
If every root is multiple on the chosen open set, differentiate and induct on degree.
Shrinking successively for finitely many generators gives an injective projection on
a nonempty open subset, to which invariance of domain applies. -/
section Separation
open Polynomial Filter
variable {T : Type*} [TopologicalSpace T] {R : Type*} [CommRing R]
    (a : T → R →+* ℂ) (ha : ∀ r, Continuous (fun t => a t r))
    (u : T → ℂ) (hu : Continuous u)

include ha hu in
lemma difference (p : Polynomial R) :
    ∃ b : T × T → ℂ, Continuous b ∧
      (∀ x, b (x,x) = p.derivative.eval₂ (a x) (u x)) ∧
      ∀ x y, a x = a y →
        p.eval₂ (a x) (u x) - p.eval₂ (a y) (u y) = b (x,y) * (u x - u y) := by
  induction p using Polynomial.induction_on with
  | C c =>
    exact ⟨fun _ => 0,continuous_const,by simp,fun x y h => by simp [h]⟩
  | add p q hp hq =>
    obtain ⟨b,hb,eb,fb⟩ := hp
    obtain ⟨c,hc,ec,fc⟩ := hq
    refine ⟨_,hb.add hc,fun x => by simp [eb,ec],fun x y h => ?_⟩
    simp only [eval₂_add,Pi.add_apply,add_mul,← fb x y h,← fc x y h]
    ring
  | monomial n c h =>
    obtain ⟨b,hb,eb,fb⟩ := h
    let q := Polynomial.C c * X ^ n
    have hq : Continuous (fun x => q.eval₂ (a x) (u x)) := by
      simp only [q,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
      exact (ha c).mul (hu.pow _)
    rw [pow_succ,← mul_assoc]
    refine ⟨_,(hb.mul (hu.comp continuous_fst)).add (hq.comp continuous_snd),
      fun x => ?_,fun x y h => ?_⟩
    · simp [eb,derivative_mul,q]
    · change (q * X).eval₂ (a x) (u x) - (q * X).eval₂ (a y) (u y) =
        (b (x,y) * u x + q.eval₂ (a y) (u y)) * (u x - u y)
      simp only [eval₂_mul,eval₂_X]
      have e : q.eval₂ (a x) (u x) - q.eval₂ (a y) (u y) =
          b (x,y) * (u x - u y) := fb x y h
      rw [sub_eq_iff_eq_add.mp e]
      ring


include ha hu in
lemma separate_root [HasUniqueDiv R] (p : Polynomial R)
    (hl : ∀ x, a x p.leadingCoeff ≠ 0)
    {U : Set T} (ho : IsOpen U) (hn : U.Nonempty)
    (hz : ∀ x ∈ U, p.eval₂ (a x) (u x) = 0) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, ∀ y ∈ V, a x = a y → u x = u y := by
  induction p using WellFounded.induction (measure (fun p : Polynomial R => p.natDegree)).wf with
  | h p ih =>
    have hd : p.natDegree ≠ 0 := by
      intro h
      obtain ⟨x,hx⟩ := hn
      apply hl x
      have e := hz x hx
      rw [eq_C_of_natDegree_eq_zero h,eval₂_C] at e
      simpa [leadingCoeff,h] using e
    by_cases h : ∀ x ∈ U, p.derivative.eval₂ (a x) (u x) = 0
    · refine ih _ (natDegree_derivative_lt hd) (fun x => ?_) h
      rw [leadingCoeff_derivative,map_mul,map_natCast]
      exact mul_ne_zero (hl x) (by exact_mod_cast hd)
    push Not at h
    obtain ⟨t,ht,he⟩ := h
    obtain ⟨b,hb,eb,fb⟩ := difference a ha u hu p
    have hm : {z | b z ≠ 0} ∈ 𝓝 (t,t) :=
      hb.continuousAt.eventually_ne (by rwa [eb])
    obtain ⟨W,hw,Y,hy,hwy⟩ := mem_nhds_prod_iff.mp hm
    obtain ⟨V,hv,hvo,htv⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds ht) (inter_mem hw hy))
    refine ⟨V,fun _ hx => (hv hx).1,hvo,⟨t,htv⟩,fun x hx y hy hxy => ?_⟩
    have hf := fb x y hxy
    rw [hz x (hv hx).1,hz y (hv hy).1,sub_self] at hf
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_left
      (hwy (show (x,y) ∈ W ×ˢ Y from ⟨(hv hx).2.1,(hv hy).2.2⟩)))

end Separation

section Normalization
variable {T B : Type} [TopologicalSpace T] [CommRing B] [Algebra ℂ B]
    {m : ℕ} (g : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B) (hi : g.IsIntegral)
    (e : T → B →ₐ[ℂ] ℂ) (he : ∀ b, Continuous (fun t => e t b))

include hi he in
lemma separate_generators (s : Finset B) {U : Set T} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, ∀ y ∈ V,
      (e x).comp g = (e y).comp g → ∀ b ∈ s, e x b = e y b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨U,Subset.rfl,ho,hn,by simp⟩
  | @insert b s _ ih =>
    obtain ⟨V,hv,hvo,hvn,hV⟩ := ih
    obtain ⟨p,hp,hpb⟩ := hi b
    let a := fun t => (e t).toRingHom.comp g.toRingHom
    have hz (x : T) (_ : x ∈ V) : p.eval₂ (a x) (e x b) = 0 := by
      exact (Polynomial.hom_eval₂ p g.toRingHom (e x).toRingHom b).symm.trans (by rw [hpb,map_zero])
    obtain ⟨W,hw,hwo,hwn,hW⟩ := separate_root a (fun r => he (g r)) _ (he b) p
      (fun x => by rw [hp.leadingCoeff,map_one]; exact one_ne_zero) hvo hvn hz
    refine ⟨W,hw.trans hv,hwo,hwn,fun x hx y hy h c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl|hc
    · exact hW x hx y hy (congrArg AlgHom.toRingHom h)
    · exact hV x (hw hx) y (hw hy) h c hc

lemma local_projection [Algebra.FiniteType ℂ B] [Nontrivial B]
    (v : T → B →ₐ[ℂ] ℂ) (hc : ∀ b, Continuous (fun t => v t b))
    (hinj : Function.Injective v) [Nonempty T] :
    ∃ (r : ℕ) (V : Set T) (f : T → Fin r → ℂ),
      ringKrullDim B = r ∧ IsOpen V ∧ V.Nonempty ∧ Continuous f ∧ InjOn f V := by
  classical
  obtain ⟨r,j,hj,hint⟩ := exists_integral_inj_algHom_of_fg ℂ B
  obtain ⟨l,q,hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℂ B)
  let s := Finset.univ.image (fun i => q (MvPolynomial.X i))
  obtain ⟨V,_,ho,hn,hs⟩ := separate_generators j hint v hc s isOpen_univ univ_nonempty
  refine ⟨r,V,fun t i => v t (j (MvPolynomial.X i)),?_,ho,hn,
    continuous_pi (fun i => hc _),?_⟩
  · rw [ringKrullDim_eq_of_integral_injection j.toRingHom hint hj,
      MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field]
    simp
  · intro x hx y hy h
    have e : (v x).comp j = (v y).comp j := MvPolynomial.algHom_ext (congrFun h)
    have eq : (v x).comp q = (v y).comp q :=
      MvPolynomial.algHom_ext fun i => hs x hx y hy e _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    apply hinj
    apply AlgHom.ext
    intro b
    obtain ⟨p,rfl⟩ := hq b
    exact DFunLike.congr_fun eq p
end Normalization


abbrev Eucl (m : ℕ) := EuclideanSpace ℝ (Fin m)
lemma invariant_dimension {m r : ℕ} {V : Set (Eucl m)} (ho : IsOpen V) (hn : V.Nonempty)
    (f : V → Fin r → ℂ) (hc : Continuous f) (hi : Function.Injective f) :
    m ≤ 2 * r := by
  by_contra! h
  have hr : Module.finrank ℝ (Fin r → ℂ) = 2 * r := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex,mul_comm]
  have hm : Module.finrank ℝ (Eucl m) = m := by simp [Eucl]
  have hlt : Module.rank ℝ (Fin r → ℂ) < Module.rank ℝ (Eucl m) := by
    rw [← Module.finrank_eq_rank,← Module.finrank_eq_rank,hr,hm]
    exact_mod_cast h
  obtain ⟨j,hj⟩ := Module.Free.exists_linearMap_injective_of_rank_lt hlt
  have hO := (P202.InvarianceDomain.invarianceDomain m (by omega) V ho (j ∘ f)
    (j.continuous_of_finiteDimensional.comp hc) (hj.comp hi)).2.1
  have htop : LinearMap.range j = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    obtain ⟨x,hx⟩ := hn
    exact ⟨_,interior_maximal (show Set.range (j ∘ f) ⊆ (j.range : Set (Eucl m)) from
      fun _ ⟨y,hy⟩ => ⟨f y,hy⟩) hO (mem_range_self (f := j ∘ f) ⟨x,hx⟩)⟩
  have he := j.finrank_range_le
  rw [htop,finrank_top,hr,hm] at he
  omega


section Affine
variable (Y : Variety)
abbrev scalars : ℂ →+* Γ(Y.left,⊤) :=
  Y.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom

lemma scalars_finite [IsAffine Y.left] [LocallyOfFiniteType Y.hom] :
    (scalars Y).FiniteType := by
  have h : Y.hom.appTop.hom.FiniteType :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance
  exact h.comp (RingHom.FiniteType.of_surjective _
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv.surjective)

def evalPoint (x : Points Y) : letI := (scalars Y).toAlgebra
    Γ(Y.left,⊤) →ₐ[ℂ] ℂ := by
  letI := (scalars Y).toAlgebra
  let t : origin ⟶ Y := x
  let E := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  refine { toRingHom := E.hom.hom.comp t.left.appTop.hom
           commutes' := fun c => ?_ }
  have h : origin.hom = 𝟙 base := by
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = _
    exact Spec.map_id _
  change E.hom (t.left.appTop (Y.hom.appTop (E.inv c))) = c
  rw [← CommRingCat.comp_apply Y.hom.appTop, ← Scheme.Hom.comp_appTop,Over.w,h,Scheme.Hom.id_appTop]
  exact E.commRingCatIsoToRingEquiv.apply_symm_apply _

lemma evalPoint_inj [IsAffine Y.left] : Function.Injective (evalPoint Y) := by
  intro x y h
  apply Over.OverMorphism.ext
  apply ext_of_isAffine
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.injective
    (DFunLike.congr_fun h a)

lemma affine_dimension [IsAffine Y.left] [LocallyOfFiniteType Y.hom]
    {m : ℕ} {U : Set (Eucl m)} (ho : IsOpen U) (hn : U.Nonempty)
    (f : U → Points Y) (hc : Continuous f) (hi : Function.Injective f) :
    ∀ d : ℕ, topologicalKrullDim Y.left ≤ d → m ≤ 2 * d := by
  let := (scalars Y).toAlgebra
  have : Algebra.FiniteType ℂ Γ(Y.left,⊤) := RingHom.finiteType_algebraMap.mp (scalars_finite Y)
  have : Nonempty U := hn.to_subtype
  have : Nontrivial Γ(Y.left,⊤) :=
    (evalPoint Y (f ⟨hn.some, hn.some_mem⟩)).toRingHom.domain_nontrivial
  obtain ⟨r,V,g,hr,hV,hne,hg,hgi⟩ := local_projection (evalPoint Y ∘ f)
    (fun b => (continuous_value Y b).comp hc) ((evalPoint_inj Y).comp hi)
  let W := (Subtype.val : U → Eucl m) '' V
  let e := ho.isOpenEmbedding_subtypeVal.toIsEmbedding.homeomorphImage V
  have hmr := invariant_dimension (ho.isOpenMap_subtype_val V hV) (hne.image _)
    (fun x => g (e.symm x).val) (hg.comp (continuous_subtype_val.comp e.symm.continuous))
    (fun x y h => e.symm.injective (Subtype.ext (hgi (e.symm x).property (e.symm y).property h)))
  have hdim : topologicalKrullDim Y.left = ringKrullDim Γ(Y.left,⊤) := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact le_antisymm Y.left.isoSpec.hom.homeomorph.isEmbedding.isInducing.topologicalKrullDim_le
      Y.left.isoSpec.inv.homeomorph.isEmbedding.isInducing.topologicalKrullDim_le
  intro d hd
  rw [hdim,hr] at hd
  have hrd : r ≤ d := by exact_mod_cast hd
  omega
end Affine


open Scheme.IdealSheafData

lemma closed_point_lift {X Y : Variety} (j : Y ⟶ X) [IsClosedImmersion j.left]
    (x : Points X) (hx : underlying x ∈ Set.range j.left) :
    x ∈ Set.range (push j) := by
  let t : origin ⟶ X := x
  have : AlgebraicGeometry.IsReduced origin.left := inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of ℂ)))
  have hk : j.left.ker ≤ t.left.ker := by
    rw [← map_bot t.left,le_map_iff_comap_le,le_bot_iff,← support_eq_top_iff,support_comap]
    apply top_unique
    intro p _
    have he : p = (IsLocalRing.closedPoint ℂ : base) := @Subsingleton.elim (PrimeSpectrum ℂ) _ _ _
    rw [he]
    exact j.left.range_subset_ker_support hx
  let b := IsClosedImmersion.lift j.left t.left hk
  have hb : b ≫ j.left = t.left := IsClosedImmersion.lift_fac _ _ _
  refine ⟨Over.homMk b ?_,Over.OverMorphism.ext hb⟩
  rw [← Over.w j,← Category.assoc,hb,Over.w]

lemma local_model {X : Variety} [LocallyOfFiniteType X.hom]
    {Z : Set X.left} (hz : IsLocallyClosed Z) (x : Points X) (hx : underlying x ∈ Z) :
    ∃ (Y : Variety) (j : Y ⟶ X) (W : Set (Points X)), IsAffine Y.left ∧
      LocallyOfFiniteType Y.hom ∧ IsEmbedding (push j) ∧
      topologicalKrullDim Y.left ≤ topologicalKrullDim Z ∧ IsOpen W ∧ x ∈ W ∧
      ∀ p ∈ W, underlying p ∈ Z → p ∈ Set.range (push j) := by
  obtain ⟨U,F,ho,hc,rfl⟩ := hz
  obtain ⟨R,i,hi,hxi,hiU⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := X.left) (U := ⟨U,ho⟩) (x := underlying x) hx.1
  let A : Variety := Over.mk (i ≫ X.hom)
  let a : A ⟶ X := Over.homMk i rfl
  have ha : IsOpenImmersion a.left := hi
  have hA : IsAffine A.left := inferInstanceAs (IsAffine (Spec R))
  let L : TopologicalSpace.Closeds A.left := ⟨a.left ⁻¹' F,hc.preimage a.left.continuous⟩
  let I := vanishingIdeal L
  let Y : Variety := Over.mk (I.subschemeι ≫ A.hom)
  let b : Y ⟶ A := Over.homMk I.subschemeι rfl
  have hb : IsClosedImmersion b.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have he : Set.range b.left = a.left ⁻¹' F :=
    I.range_subschemeι.trans (coe_support_vanishingIdeal L)
  have ht : LocallyOfFiniteType A.hom := inferInstanceAs (LocallyOfFiniteType (i ≫ X.hom))
  have hY : LocallyOfFiniteType Y.hom :=
    inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ A.hom))
  have hemb := openMaps a ha
  refine ⟨Y,b ≫ a,Set.range (push a),
    (IsClosedImmersion.isAffine_surjective_of_isAffine b.left).1,hY,?_,?_,
    hemb.isOpen_range,(ComplexPoints.mem_range a x).mpr hxi,?_⟩
  · have e : push (b ≫ a) = push a ∘ push b := funext (push_comp b a)
    rw [e]
    exact hemb.toIsEmbedding.comp (closed_embedding b).isEmbedding
  · have hmap (y : Y.left) : (a.left ∘ b.left) y ∈ U ∩ F :=
      ⟨hiU ⟨b.left y,rfl⟩,show b.left y ∈ a.left ⁻¹' F from he ▸ Set.mem_range_self y⟩
    exact ((a.left.isOpenEmbedding.toIsEmbedding.comp
      (IsClosedImmersion.isClosedEmbedding b.left).isEmbedding).isInducing.codRestrict
      hmap).topologicalKrullDim_le
  · rintro _ ⟨p,rfl⟩ hp
    obtain ⟨q,rfl⟩ := closed_point_lift b p (he.symm ▸
      (show underlying p ∈ a.left ⁻¹' F from hp.2))
    exact ⟨q,push_comp b a q⟩

lemma dimension_open {X : Variety} [LocallyOfFiniteType X.hom]
    {Z : Set X.left} (hz : IsLocallyClosed Z) {d : ℕ} (hd : topologicalKrullDim Z ≤ d)
    {m : ℕ} {U : Set (Eucl m)} (ho : IsOpen U) (hn : U.Nonempty)
    (f : U → Points X) (hc : Continuous f) (hi : Function.Injective f)
    (hs : ∀ x, underlying (f x) ∈ Z) : m ≤ 2*d := by
  obtain ⟨t,ht⟩ := hn
  obtain ⟨Y,j,W,hY,hft,hj,hD,hw,hx,hW⟩ :=
    local_model hz (f ⟨t,ht⟩) (hs _)
  let V := (Subtype.val : U → Eucl m) '' (f ⁻¹' W)
  have hv : IsOpen V := ho.isOpenMap_subtype_val _ (hw.preimage hc)
  have hvn : V.Nonempty := ⟨t,⟨t,ht⟩,hx,rfl⟩
  have hu : V ⊆ U := fun _ ⟨x,_,e⟩ => e ▸ x.property
  let i : V → U := Set.inclusion hu
  have hr (v : V) : f (i v) ∈ Set.range (push j) := by
    apply hW _ _ (hs _)
    obtain ⟨x,hx',he⟩ := v.property
    rwa [show i v = x from Subtype.ext he.symm]
  choose g hg using hr
  have eg : push j ∘ g = f ∘ i := funext hg
  refine affine_dimension Y hv hvn g (hj.continuous_iff.mpr ?_) ?_ d (hD.trans hd)
  · rw [eg]
    exact hc.comp (continuous_inclusion hu)
  · intro x y h
    exact Subtype.ext (congrArg (fun z : U => z.val) (hi ((hg x).symm.trans
      ((congrArg (push j) h).trans (hg y)))))

theorem dimensionBound : Specs.GeoVolumeTwo.BettiTriangulation.dimensionBound := by
  intro n d Z hz hd K s h f hc hi hs
  have : IsProper (P n).hom := SchemeFoundations.ProperProjectiveSpace.isProper base n
  let S := convexHull ℝ (s : Set (Ambient n))
  let L := affineSpan ℝ S
  let V := interior ((Subtype.val : L → Ambient n) ⁻¹' S)
  have hn : (intrinsicInterior ℝ S).Nonempty :=
    (convexHull_nonempty_iff.mpr (Finset.coe_nonempty.mpr
      (K.nonempty_of_mem_faces h))).intrinsicInterior (convex_convexHull ℝ _)
  obtain ⟨_,x,hx,rfl⟩ := hn
  have : Nonempty L := ⟨x⟩
  let m := Module.finrank ℝ L.direction
  have hm : m + 1 = s.card := by
    have : Nonempty (↥s) := (K.nonempty_of_mem_faces h).to_subtype
    have eq : L.direction = vectorSpan ℝ (s : Set (Ambient n)) := by
      simp only [L,S,affineSpan_convexHull,direction_affineSpan]
    have he : m = Module.finrank ℝ (vectorSpan ℝ (s : Set (Ambient n))) :=
      congrArg (fun W : Submodule ℝ (Ambient n) => Module.finrank ℝ W) eq
    rw [he]
    have hr : Set.range (fun x : s => (x : Ambient n)) = (s : Set (Ambient n)) := by
      ext y
      exact ⟨fun ⟨x,hx⟩ => hx ▸ x.property,fun hy => ⟨⟨y,hy⟩,rfl⟩⟩
    have hv := (K.indep h).finrank_vectorSpan_add_one
    have eqr := congrArg (fun t : Set (Ambient n) => Module.finrank ℝ (vectorSpan ℝ t)) hr
    exact (congrArg (· + 1) eqr.symm).trans (hv.trans (Fintype.card_coe s))
  let a : Eucl m ≃L[ℝ] L.direction := ContinuousLinearEquiv.ofFinrankEq (by simp [Eucl,m])
  let e : Eucl m ≃ₜ L := a.toHomeomorph.trans (AffineIsometryEquiv.vaddConst ℝ x).toHomeomorph
  let U := e ⁻¹' V
  have hu : IsOpen U := isOpen_interior.preimage e.continuous
  have hne : U.Nonempty := ⟨e.symm x,by simpa [U,V] using hx⟩
  have hin (y : U) : (e y.val).val ∈ intrinsicInterior ℝ S := ⟨e y.val,y.property,rfl⟩
  let g : U → openFace K s := fun y => ⟨⟨(e y.val).val,
    SimplicialComplex.convexHull_subset_space h (intrinsicInterior_subset (hin y))⟩,hin y⟩
  have hg : Continuous g :=
    ((continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk
      _).subtype_mk _
  have hgi : Function.Injective g := fun y z hy =>
    Subtype.ext (e.injective (Subtype.ext (congrArg (fun p => p.val.val) hy)))
  have he := dimension_open (X := P n) hz hd hu hne (f ∘ g) (hc.comp hg) (hi.comp hgi)
    (fun x => hs (g x))
  omega

end GeoVolumeTwo.BettiTriangulation
