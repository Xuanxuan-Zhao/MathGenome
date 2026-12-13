import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PointBlowupIntersectionFormulas
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationDominantFactorization
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Ample
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Blowup
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricCharts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SupportBundle
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MonomialBlowup

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace GeoVolumeTwo.SupportBundle
open Toric SupportSpec MonomialSpec AddMonoidAlgebra
universe u
variable {N : Type u} [AddCommGroup N] {k : Type u} [Field k]
  {Δ Θ : Set (Set (RealSpace N))} {σ τ ρ : Set (RealSpace N)}
  {h : RealSpace N → ℝ} {r : ℕ} {a : Fin r → Character N}

lemma commonShift (hl : IsLattice N) (hs : IsCone σ) (a : Fin r → Character N) :
    ∃ (c : Character N) (m : Fin r → chartMonoid σ), ∀ i, (m i).val = a i + c := by
  classical
  choose b hb d hd eq using fun i => (TOR01.monoid hl hs).2.2 (a i)
  let c := ∑ i, d i
  have mem (i : Fin r) : a i + c ∈ chartMonoid σ := by
    unfold c
    rw [eq i, ← Finset.add_sum_erase _ d (Finset.mem_univ i), ← add_assoc,
      sub_add_cancel]
    exact (chartMonoid σ).add_mem (hb i) ((chartMonoid σ).sum_mem fun j _ => hd j)
  exact ⟨c, fun i => ⟨_,mem i⟩, fun _ => rfl⟩

lemma shiftedRegion (ha : Presents Δ σ h a) {c : Character N}
    {m : Fin r → chartMonoid σ} (hm : ∀ i, (m i).val = a i + c) (i : Fin r) :
    region m i = {x ∈ σ | h x = extendCharacter N (a i) x} := by
  ext x
  have le (j : Fin r) : 0 ≤ extendCharacter N (diff m i j) x ↔
      extendCharacter N (a i) x ≤ extendCharacter N (a j) x := by
    rw [MonomialBlowup.minimum,hm,hm,map_add,map_add,LinearMap.add_apply,
      LinearMap.add_apply,add_le_add_iff_right]
  constructor
  · rintro ⟨hx,H⟩
    obtain ⟨lower,j,hj⟩ := ha.1 x hx
    exact ⟨hx,le_antisymm (lower i) (hj.symm ▸ (le j).mp (H j))⟩
  · rintro ⟨hx,H⟩
    exact ⟨hx, fun j => (le j).mpr (H ▸ (ha.1 x hx).1 j)⟩

lemma localCenter (hl : IsLattice N) (hs : IsCone σ) (ha : Presents Δ σ h a) :
    ∃ (c : Character N) (m : Fin r → chartMonoid σ),
      (∀ i, (m i).val = a i + c) ∧ (∀ i, region m i ∈ Δ) ∧
      (∀ τ ∈ Δ, τ ⊆ σ → ∃ i, τ ⊆ region m i) ∧
      ∀ i j, diff m i j = a j - a i := by
  obtain ⟨c,m,hm⟩ := commonShift hl hs a
  refine ⟨c,m,hm,fun i => (shiftedRegion ha hm i).symm ▸ ha.2.1 i,?_,?_⟩
  · intro τ ht sub
    obtain ⟨i,hi⟩ := ha.2.2 τ ht sub
    exact ⟨i,by rw [shiftedRegion ha hm]; exact fun x hx => ⟨sub hx, hi x hx⟩⟩
  · intro i j
    rw [diff,hm,hm,add_sub_add_right_eq_sub]

def Piece (h : RealSpace N → ℝ) (σ : Set (RealSpace N)) (b : Character N) : Prop :=
  ∀ x ∈ σ, h x = extendCharacter N b x

lemma pieces (sub : Subdivides Δ Θ) (H : Support Δ Θ h) :
    ∃ b : Δ → Character N, ∀ i : Δ, Piece h i.val (b i) := by
  apply Classical.axiomOfChoice
  intro i
  obtain ⟨σ,hs,hi⟩ := sub.1 _ i.property
  obtain ⟨r,a,ha⟩ := H σ hs
  obtain ⟨j,hj⟩ := ha.2.2 _ i.property hi
  exact ⟨a j,hj⟩

variable {b d e : Character N}

def ratio (hb : Piece h σ b) (hd : Piece h σ d) : chartMonoid σ :=
  ⟨d - b, by
    intro x hx
    change 0 ≤ extendCharacter N (d - b) x
    rw [map_sub,LinearMap.sub_apply,← hd x hx,← hb x hx,sub_self]⟩

lemma Piece.sub (hb : Piece h σ b) (ht : τ ⊆ σ) : Piece h τ b :=
  fun x hx => hb x (ht hx)

variable (k) in
def transition (hb : Piece h σ b) (hd : Piece h σ d) : chartRing k σ :=
  single (ratio hb hd) 1

lemma cocycle (hb : Piece h σ b) (hd : Piece h σ d) (he : Piece h σ e) :
    transition k hb hd * transition k hd he = transition k hb he := by
  have eq : ratio hb hd + ratio hd he = ratio hb he := by
    apply Subtype.ext
    change d - b + (e - d) = e - b
    abel
  simp [transition,eq]

lemma transitionUnit (hb : Piece h σ b) (hd : Piece h σ d) :
    IsUnit (transition k hb hd) := by
  have self {a : Character N} (ha : Piece h σ a) : transition k ha ha = 1 := by
    have eq : ratio ha ha = 0 := Subtype.ext (sub_self a)
    rw [transition,eq]
    rfl
  exact ⟨⟨_,transition k hd hb,(cocycle hb hd hb).trans (self hb),
    (cocycle hd hb hd).trans (self hd)⟩,rfl⟩

lemma transitionRestrict (hb : Piece h σ b) (hd : Piece h σ d) (ht : τ ⊆ σ) :
    restrictRing k ht (transition k hb hd) = transition k (hb.sub ht) (hd.sub ht) := by
  unfold transition restrictRing
  exact mapDomain_single (f := AddSubmonoid.inclusion
    (show chartMonoid σ ≤ chartMonoid τ from fun _ hm x hx => hm x (ht hx)))

open SchemeFoundations.DivisorSpecs
open SchemeFoundations.CartierAndWeilDivisors (fractionalFrame associatedLine)
open SchemeFoundations.LineBundleSpecs (sectionMap restrictSection)
open Opposite

section Cartier
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] {ι : Type u}
  (U : ι → X.Opens) (cov : ∀ x : X, ∃ i, x ∈ U i) (f : ι → X.functionFieldˣ)
  (t : ∀ i j, Γ(X, U i ⊓ U j)) (ht : ∀ i j, IsUnit (t i j))
  (eq : ∀ i j (x : ↥(U i ⊓ U j)), sectionInField x (t i j) * (f i).val = (f j).val)

include cov ht eq in
lemma glueEquations : ∃ D : CartierDiv X, ∀ i, HasEquation D (U i) (f i)⁻¹ := by
  choose idx mem using cov
  let d := fun x : ↥(⊤ : X.Opens) => equationClass x.val (f (idx x.val))⁻¹
  have agree (i : ι) (x : U i) : d ⟨x.val,trivial⟩ = equationClass x.val (f i)⁻¹ := by
    let j := idx x.val
    let y : ↥(U i ⊓ U j) := ⟨x.val,x.property,mem x.val⟩
    let g := Units.map (X.presheaf.germ _ y.val y.property).hom.toMonoidHom (ht i j).unit
    let v := Units.map (algebraMap (X.presheaf.stalk x.val) X.functionField).toMonoidHom g
    have hv : equationClass x.val v = 1 :=
      (QuotientGroup.eq_one_iff v).mpr ⟨g,rfl⟩
    have he : v * f i = f j := Units.ext (eq i j y)
    change equationClass x.val (f j)⁻¹ = _
    rw [← he,map_inv,map_mul,hv,map_inv]
    exact congrArg Inv.inv (one_mul (equationClass x.val (f i)))
  exact ⟨Additive.ofMul ⟨d, fun x => ⟨U (idx x.val),mem x.val,homOfLE le_top,
    _,agree (idx x.val)⟩⟩,agree⟩

include eq in
lemma glueFrames (D : CartierDiv X) (hD : ∀ i, HasEquation D (U i) (f i)⁻¹) :
    ∃ s : ∀ i, Γ(associatedModule D,U i),
    (∀ i, IsIso (sectionMap (s i))) ∧ ∀ i j,
      restrictSection (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) (s j) =
        t i j • restrictSection (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)) (s i) := by
  choose s val iso using fun i => fractionalFrame X D (U i) _ (hD i)
  let F := toAssociatedModule D
  refine ⟨fun i => F.app (op (U i)) (s i),iso,?_⟩
  intro i j
  let W := U i ⊓ U j
  let l : W ⟶ U i := homOfLE inf_le_left
  let r : W ⟶ U j := homOfLE inf_le_right
  let a : X.ringCatSheaf.obj.obj (op W) := t i j
  have E : (fractionalPresheaf D).map r.op (s j) =
      t i j • (show FractionalSection D W from (fractionalPresheaf D).map l.op (s i)) := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change fractionalValue (s j) (r x) = sectionInField x (t i j) * fractionalValue (s i) (l x)
    rw [val,val,inv_inv,inv_inv,eq]
  exact (PresheafOfModules.naturality_apply F r.op (s j)).symm.trans
    ((congrArg (F.app (op W)) E).trans (((F.app (op W)).hom.map_smul a _).trans
      (congrArg (fun z => a • z) (PresheafOfModules.naturality_apply F l.op (s i)))))
end Cartier

section Coordinates
variable {X : Scheme.{u}} {R S : CommRingCat.{u}}

def coordinates (j : Spec R ⟶ X) [IsOpenImmersion j] (U : X.Opens)
    (hj : U = j.opensRange) : Γ(X,U) ≅ R :=
  let e : ⊤ ≤ j ⁻¹ᵁ U := fun x _ => hj.symm ▸ (show j x ∈ j.opensRange from ⟨x,rfl⟩)
  letI : IsIso (j.appLE U ⊤ e) := by
    have E := hj.trans j.image_top_eq_opensRange.symm
    clear_value e
    clear hj
    subst U
    rw [← Scheme.Hom.appIso_hom']
    infer_instance
  asIso (j.appLE U ⊤ e) ≪≫ Scheme.ΓSpecIso R

lemma coordinatesRestrict (j : Spec R ⟶ X) [IsOpenImmersion j] (U : X.Opens)
    (hj : U = j.opensRange) (i : Spec S ⟶ X) [IsOpenImmersion i] (V : X.Opens)
    (hi : V = i.opensRange) (g : R ⟶ S) (hg : Spec.map g ≫ j = i) (le : V ≤ U) :
    X.presheaf.map (homOfLE le).op ≫ (coordinates i V hi).hom =
      (coordinates j U hj).hom ≫ g := by
  subst i
  simp only [coordinates, Iso.trans_hom, asIso_hom, Category.assoc,
    ← Scheme.ΓSpecIso_naturality, Scheme.Hom.map_appLE_assoc]
  erw [← Category.assoc, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE (Spec.map g), Scheme.Hom.appLE_comp_appLE]
  rfl
end Coordinates

section Torus
variable (A : Model k Δ)
local instance integralModel : AlgebraicGeometry.IsIntegral A.X.left := A.integral
local instance openT : IsOpenImmersion A.embedding.left := A.openT
local instance openChart (σ) (s : σ ∈ Δ) : IsOpenImmersion (A.j σ s) := A.immersion σ s

abbrev torusOpen := A.embedding.left.opensRange
local instance nonemptyT : Nonempty (torusOpen A) := by
  obtain ⟨y⟩ := (inferInstance : Nonempty (PrimeSpectrum (Laurent k (Character N))))
  exact ⟨⟨_,y,rfl⟩⟩

def rational : Laurent k (Character N) →+* A.X.left.functionField :=
  ((coordinates A.embedding.left (torusOpen A) rfl).inv ≫
    A.X.left.germToFunctionField (torusOpen A)).hom

lemma rationalOnChart (s : σ ∈ Δ) (U : A.X.left.Opens)
    (hu : U = (A.j σ s).opensRange) (a : chartRing k σ) (x : U) :
    sectionInField x ((coordinates (A.j σ s) U hu).inv a) =
      rational A (inclusion k (chartMonoid σ) a) := by
  let g := CommRingCat.ofHom (inclusion k (chartMonoid σ)).toRingHom
  have le : torusOpen A ≤ U := by
    rw [hu]
    rintro _ ⟨y,rfl⟩
    exact ⟨Spec.map g y,congrArg (fun f : (torus k N).left ⟶ A.X.left => f y) (A.onChart σ s)⟩
  let T := torusOpen A
  let E := coordinates (A.j σ s) U hu
  let F := coordinates A.embedding.left T rfl
  have he : E.inv ≫ A.X.left.presheaf.map (homOfLE le).op = g ≫ F.inv := by
    rw [← cancel_mono F.hom,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,coordinatesRestrict _ _ hu _ _ rfl g
      (A.onChart σ s) le,Iso.inv_hom_id_assoc]
  let : Nonempty U := ⟨x⟩
  change algebraMap _ A.X.left.functionField (A.X.left.presheaf.germ U x.val x.property
    (E.inv a)) = _
  rw [Scheme.algebraMap_germ_eq_germToFunctionField]
  have hg : A.X.left.presheaf.map (homOfLE le).op ≫
      A.X.left.germToFunctionField T = A.X.left.germToFunctionField U :=
    A.X.left.presheaf.germ_res _ _ _
  exact DFunLike.congr_fun (show (E.inv ≫ A.X.left.germToFunctionField U).hom =
    (g ≫ F.inv ≫ A.X.left.germToFunctionField T).hom by
      rw [← hg,← Category.assoc,he,Category.assoc]) a

def rationalUnit (b : Character N) : A.X.left.functionFieldˣ :=
  ((chi_isUnit k b).map (rational A)).unit

set_option maxHeartbeats 900000 in
lemma frames (sub : Subdivides Δ Θ) (H : Support Δ Θ h) :
    ∃ D : CartierDiv A.X.left,
      Frames A h ⟨associatedModule D,associatedLine _ D⟩ ∧
      ∀ τ (t : τ ∈ Δ), ∃ b, Piece h τ b ∧
        HasEquation D (A.j τ t).opensRange (rationalUnit A b)⁻¹ := by
  obtain ⟨a,ha⟩ := pieces sub H
  let U := fun i : Δ => (A.j i.val i.property).opensRange
  have cov : ∀ x : A.X.left, ∃ i, x ∈ U i := by
    intro x
    obtain ⟨σ,s,hx⟩ := A.covers x
    exact ⟨⟨_,s⟩,hx⟩
  let W := fun i j : Δ => i.val ∩ j.val
  have mem (i j : Δ) : W i j ∈ Δ :=
    A.fan.2.1.2.2.1 _ i.property _ (A.fan.2.1.2.2.2 _ i.property _ j.property).1
  have he (i j : Δ) : U i ⊓ U j = (A.j (W i j) (mem i j)).opensRange :=
    TopologicalSpace.Opens.ext (A.overlap _ i.property _ j.property)
  let E := fun i j => coordinates (A.j _ (mem i j)) _ (he i j)
  let B := fun i j => (ha i).sub (show W i j ⊆ i.val from Set.inter_subset_left)
  let C := fun i j => (ha j).sub (show W i j ⊆ j.val from Set.inter_subset_right)
  let t := fun i j => (E i j).inv (transition k (B i j) (C i j))
  have ht (i j) : IsUnit (t i j) :=
    (transitionUnit (B i j) (C i j)).map (E i j).inv.hom
  have eq (i j) (x : ↥(U i ⊓ U j)) :
      sectionInField x (t i j) * (rationalUnit A (a i)).val = (rationalUnit A (a j)).val := by
    change sectionInField x ((coordinates _ _ (he i j)).inv _) *
      rational A (chi k (a i)) = rational A (chi k (a j))
    rw [rationalOnChart,transition,inclusion_single,← map_mul]
    change rational A (chi k (a j - a i) * chi k (a i)) = _
    rw [← chi_add,sub_add_cancel]
  obtain ⟨D,hD⟩ := glueEquations U cov (fun i => rationalUnit A (a i)) t ht eq
  obtain ⟨s,hs,rel⟩ := glueFrames U (fun i => rationalUnit A (a i)) t eq D hD
  refine ⟨D,?_,fun τ w => ⟨a ⟨τ,w⟩,ha ⟨τ,w⟩,hD ⟨τ,w⟩⟩⟩
  refine ⟨a,s,fun i => ⟨ha i,hs i⟩,fun i j =>
    ⟨ratio (B i j) (C i j),t i j,rfl,ht i j,?_,rel i j⟩⟩
  exact ⟨fun x _ => (he i j).symm ▸
    (show A.j _ (mem i j) x ∈ (A.j _ (mem i j)).opensRange from ⟨x,rfl⟩),
    ConcreteCategory.congr_hom (E i j).inv_hom_id (transition k (B i j) (C i j))⟩
end Torus

section Refinement
variable {A : Model k Δ} {B : Model k Θ} {p : A.X.left ⟶ B.X.left}

lemma refinementMap (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (t : τ ∈ Δ) (s : σ ∈ Θ) (i : τ ⊆ σ) :
    A.j τ t ≫ p = faceMap k i ≫ B.j σ s := by
  obtain ⟨g,hg,eq⟩ := hp.2.2.1 τ t σ s (by
    rw [realMap, LinearMap.baseChange_id]; exact fun _ hx => i hx)
  have eg : g = (restrictRing k i).toRingHom := by
    apply RingHom.ext
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | single m c =>
      obtain ⟨_,e⟩ := hg m c
      rw [e]
      exact (mapDomain_single (f := AddSubmonoid.inclusion
        (show chartMonoid σ ≤ chartMonoid τ from fun _ hm x hx => hm x (i hx)))).symm
  rw [eg] at eq
  exact eq

lemma restrictFace (H : IsFan Δ) (t : τ ∈ Δ) (s : σ ∈ Θ)
    (H' : IsFan Θ) (r : ρ ∈ Θ) (i : τ ⊆ ρ) :
    τ ∩ σ ∈ Δ ∧ ∀ x : chartSpec k τ,
      faceMap k i x ∈ Set.range (faceMap k (Set.inter_subset_left : ρ ∩ σ ⊆ ρ)) ↔
      x ∈ Set.range (faceMap k (Set.inter_subset_left : τ ∩ σ ⊆ τ)) := by
  obtain ⟨e,he⟩ := ToricCharts.exposing H' r (ToricCharts.common H' r s) Set.inter_subset_left
  let d := AddSubmonoid.inclusion
    (show chartMonoid ρ ≤ chartMonoid τ from fun _ hm x hx => hm x (i hx)) e
  have hd (x) (hx : x ∈ τ) : extendCharacter N d.val x = 0 ↔ x ∈ τ ∩ σ :=
    (he x (i hx)).trans ⟨fun h => ⟨hx,h.2⟩,fun h => ⟨i hx,h.2⟩⟩
  refine ⟨H.2.1.2.2.1 τ t _ ⟨_,d.property,?_⟩,?_⟩
  · ext x
    exact ⟨fun h => ⟨h.1,(hd x h.1).mpr h⟩,fun h => (hd x h.1).mp h.2⟩
  · intro x
    rw [(ToricCharts.exposed k (H'.2.1.2.1 ρ r).1 Set.inter_subset_left e he).2,
      (ToricCharts.exposed k (H.2.1.2.1 τ t).1 Set.inter_subset_left d hd).2]
    change (restrictRing k i (single e (1:k)) ∉ (show PrimeSpectrum (chartRing k τ) from x).asIdeal)
      ↔ single d (1:k) ∉ _
    simp only [restrictRing,mapDomainAlgHom_apply,mapDomain_single,d]

lemma preimageChart (sub : Subdivides Δ Θ) (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (s : σ ∈ Θ) (x : A.X.left) :
    p x ∈ Set.range (B.j σ s) ↔ ∃ τ, ∃ t : τ ∈ Δ, τ ⊆ σ ∧ x ∈ Set.range (A.j τ t) := by
  constructor
  · intro h
    obtain ⟨τ,t,y,rfl⟩ := A.covers x
    obtain ⟨ρ,r,i⟩ := sub.1 τ t
    obtain ⟨w,eq⟩ := restrictFace (k := k) A.fan t s B.fan r i
    refine ⟨_,w,Set.inter_subset_right,?_⟩
    have hh : p (A.j τ t y) ∈ Set.range (B.j ρ r) ∩ Set.range (B.j σ s) :=
      ⟨⟨faceMap k i y,congrArg (fun f : chartSpec k τ ⟶ B.X.left => f y)
        (refinementMap hp t r i).symm⟩,h⟩
    rw [B.overlap] at hh
    obtain ⟨z,hz⟩ := hh
    have := B.immersion ρ r
    have hy : faceMap k i y ∈ Set.range (faceMap k (Set.inter_subset_left : ρ ∩ σ ⊆ ρ)) := by
      refine ⟨z,(B.j ρ r).isOpenEmbedding.injective ?_⟩
      exact (congrArg (fun f : chartSpec k (ρ ∩ σ) ⟶ B.X.left => f z)
        (B.restrict _ r _ (ToricCharts.common B.fan r s) Set.inter_subset_left)).trans
          (hz.trans (congrArg (fun f : chartSpec k τ ⟶ B.X.left => f y) (refinementMap hp t r i)))
    obtain ⟨u,hu⟩ := (eq y).mp hy
    exact ⟨u,(congrArg (fun f : chartSpec k (τ ∩ σ) ⟶ A.X.left => f u)
      (A.restrict _ t _ w Set.inter_subset_left).symm).trans (congrArg (A.j τ t) hu)⟩
  · rintro ⟨τ,t,i,y,rfl⟩
    exact ⟨faceMap k i y,congrArg (fun f : chartSpec k τ ⟶ B.X.left => f y)
      (refinementMap hp t s i).symm⟩
end Refinement

section Local
variable {c : Character N} {m : Fin r → chartMonoid σ}

lemma coverByRegions {A : Model k Δ} {B : Model k Θ} {p : A.X.left ⟶ B.X.left}
    (sub : Subdivides Δ Θ) (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (s : σ ∈ Θ) (ha : Presents Δ σ h a) (hm : ∀ i, (m i).val = a i + c)
    (x : A.X.left) :
    p x ∈ Set.range (B.j σ s) ↔ ∃ i, ∃ t : region m i ∈ Δ,
      x ∈ Set.range (A.j _ t) := by
  rw [preimageChart sub hp s]
  constructor
  · rintro ⟨τ,t,inc,y,rfl⟩
    obtain ⟨i,hi⟩ := ha.2.2 τ t inc
    have w : region m i ∈ Δ := (shiftedRegion ha hm i).symm ▸ ha.2.1 i
    have j : τ ⊆ region m i := by
      rw [shiftedRegion ha hm]
      exact fun z hz => ⟨inc hz,hi z hz⟩
    exact ⟨i,w,faceMap k j y,congrArg (fun f : chartSpec k τ ⟶ A.X.left => f y)
      (A.restrict _ w _ t j)⟩
  · rintro ⟨i,t,hx⟩
    exact ⟨_,t,fun _ hz => hz.1,hx⟩

/-- Even on a nonmaximal new cone, any chosen integral representative of
the support function gives a generator after the same shift. -/
lemma localGenerator (t : τ ∈ Δ) (inc : τ ⊆ σ) (ha : Presents Δ σ h a)
    (hm : ∀ i, (m i).val = a i + c) (hb : Piece h τ b) :
    ∃ z : chartMonoid τ, z.val = b + c ∧
      (center m k).map (restrictRing k inc).toRingHom = Ideal.span {single z (1:k)} := by
  obtain ⟨i,hi⟩ := ha.2.2 τ t inc
  let f := AddSubmonoid.inclusion (show chartMonoid σ ≤ chartMonoid τ from
    fun _ hx y hy => hx y (inc hy))
  let z := ratio hi hb + f (m i)
  have hz : z.val = b + c := by
    change b - a i + (m i).val = _
    rw [hm,← add_assoc,sub_add_cancel]
  refine ⟨z,hz,?_⟩
  rw [center,Ideal.map_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    have hj : a j - b ∈ chartMonoid τ := by
      intro x hx
      change 0 ≤ extendCharacter N (a j - b) x
      rw [map_sub,LinearMap.sub_apply,sub_nonneg,← hb x hx]
      exact (ha.1 x (inc hx)).1 j
    let q : chartMonoid τ := ⟨_,hj⟩
    have eq : z + q = f (m j) := by
      apply Subtype.ext
      change z.val + (a j - b) = (m j).val
      rw [hz,hm]
      abel
    apply Ideal.mem_span_singleton.mpr
    refine ⟨single q 1,?_⟩
    change mapDomain f (single (m j) (1:k)) = _
    rw [mapDomain_single,single_mul_single,eq,one_mul]
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have hg : single (f (m i)) (1:k) ∈ Ideal.span
        ((restrictRing k inc).toRingHom '' Set.range (fun j => gen m j k)) := by
      refine Ideal.subset_span ⟨_,Set.mem_range_self i,?_⟩
      exact mapDomain_single (f := f)
    simpa only [single_mul_single,one_mul,z] using
      Ideal.mul_mem_left _ (single (ratio hi hb) (1:k)) hg

lemma localTransition (hb : Piece h τ b) (hd : Piece h τ d)
    (z w : chartMonoid τ) (hz : z.val = b + c) (hw : w.val = d + c) :
    transition k hb hd * single z (1:k) = single w 1 := by
  have eq : ratio hb hd + z = w := by
    apply Subtype.ext
    change d - b + z.val = w.val
    rw [hz,hw,← add_assoc,sub_add_cancel]
  rw [transition,single_mul_single,eq,one_mul]

open Specs.SchemeFoundations.BlowupOfIdeal

def idealSheaf (k : Type u) [Field k] (m : Fin r → chartMonoid σ) :
    (chartSpec k σ).IdealSheafData :=
  (Scheme.IdealSheafData.equivOfIsAffine (X := chartSpec k σ)).symm
    ((center m k).map (Scheme.ΓSpecIso (.of (chartRing k σ))).inv.hom)

lemma idealSheaf_top (k : Type u) [Field k] (m : Fin r → chartMonoid σ) :
    (idealSheaf k m).ideal ⟨⊤,isAffineOpen_top _⟩ =
      (center m k).map (Scheme.ΓSpecIso (.of (chartRing k σ))).inv.hom :=
  (Scheme.IdealSheafData.equivOfIsAffine (X := chartSpec k σ)).apply_symm_apply _

lemma projectiveBlowup (k : Type u) [Field k] (m : Fin r → chartMonoid σ)
    (hr : 0 < r) : ClassicallyProjective (blowup _ (idealSheaf k m)).hom := by
  cases r with
  | zero => omega
  | succ n =>
    refine ⟨n,Blowup.projective.2 _ _ n (fun i =>
      (Scheme.ΓSpecIso (.of (chartRing k σ))).inv (gen m i k)) ?_⟩
    rw [idealSheaf_top,center,Ideal.map_span,← Set.range_comp]
    rfl

lemma projectiveFinite (hl : IsLattice N) (hs : IsCone σ) (hr : 0 < r)
    {Y : Scheme.{u}} (f : Y ⟶ (blowup _ (idealSheaf k m)).left) [IsFinite f] :
    ClassicallyProjective (f ≫ (blowup _ (idealSheaf k m)).hom) := by
  have ft : Algebra.FiniteType k (chartRing k σ) := by
    apply AddMonoidAlgebra.finiteType_iff_fg.mpr
    apply (AddMonoid.fg_iff_addSubmonoid_fg _).mpr
    obtain ⟨s,hs',e⟩ := (TOR01.monoid hl hs).1
    exact (AddSubmonoid.fg_iff _).mpr ⟨s,e,hs'⟩
  have noeth : IsNoetherianRing (chartRing k σ) := Algebra.FiniteType.isNoetherianRing k _
  have : IsLocallyNoetherian (chartSpec k σ) := isLocallyNoetherian_Spec.mpr noeth
  exact Ample.finite.2.2 _ f (projectiveBlowup k m hr)
end Local

open Specs.SchemeFoundations.BlowupOfIdeal
open private factorRange from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MonomialBlowup

set_option maxHeartbeats 800000 in
lemma finiteChart (hl : IsLattice N) (hs : IsCone σ)
    (m : Fin r → chartMonoid σ) (i : Fin r) (k : Type u) [Field k] :
    let B := chartAlgebra (center m k) (gen m i k)
    let j : region m i ⊆ σ := fun _ hx => hx.1
    ∃ f : B →+* chartRing k (region m i), Function.Injective f ∧ f.Finite ∧
      f.comp (algebraMap (chartRing k σ) B) = (restrictRing k j).toRingHom := by
  intro B j
  obtain ⟨F,hF,base,ran⟩ := MonomialBlowup.ordinary m i k
  let D := chartRing k (region m i)
  let H := (inclusion k (chartMonoid (region m i))).toRingHom
  have inj : Function.Injective H := inclusion_injective k _
  have sub : Set.range F ⊆ Set.range H := by
    rw [ran]
    rintro _ ⟨x,rfl⟩
    exact ⟨_,DFunLike.congr_fun (MonomialBlowup.compat k (MonomialBlowup.rawLe m i)) x⟩
  obtain ⟨f,hf⟩ := factorRange F H inj sub
  have eq : f.comp (algebraMap (chartRing k σ) B) = (restrictRing k j).toRingHom := by
    apply RingHom.ext
    intro x
    apply inj
    exact DFunLike.congr_fun (show (H.comp f).comp (algebraMap (chartRing k σ) B) =
        H.comp (restrictRing k j).toRingHom by
      rw [hf,base]; exact (MonomialBlowup.compat k _).symm) x
  refine ⟨f,fun x y h => hF (by rw [← hf]; exact congrArg H h),?_,eq⟩
  have geo := MonomialBlowup.geometry hl hs m i
  apply RingHom.finite_iff_isIntegral_and_finiteType.mpr
  constructor
  · let := f.toAlgebra
    intro x
    change IsIntegral B x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact isIntegral_zero
    | add x y hx hy => exact hx.add hy
    | single a c =>
      obtain ⟨n,hn,ha⟩ := (geo.2.2.1 a).mp a.property
      apply IsIntegral.of_pow hn
      obtain ⟨y,hy⟩ := ran.ge (Set.mem_range_self (f := inclusion k (raw m i))
        (single (⟨_,ha⟩ : raw m i) (c^n)))
      have E : single a c ^ n = algebraMap B D y := by
        apply inj
        change H _ = (H.comp f) y
        rw [hf,hy,map_pow]
        simp only [H,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,inclusion_single,single_pow]
      rw [E]
      exact isIntegral_algebraMap
  · have ft : Algebra.FiniteType k D := by
      apply AddMonoidAlgebra.finiteType_iff_fg.mpr
      apply (AddMonoid.fg_iff_addSubmonoid_fg _).mpr
      obtain ⟨s,hs',e⟩ := (TOR01.monoid hl geo.2.1).1
      exact (AddSubmonoid.fg_iff _).mpr ⟨s,e,hs'⟩
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap (chartRing k σ) B)
    rw [eq]
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k (chartRing k σ))
    rw [show (restrictRing k j).toRingHom.comp (algebraMap k (chartRing k σ)) =
      algebraMap k D from RingHom.ext (restrictRing k j).commutes]
    exact RingHom.finiteType_algebraMap.mpr ft


open CategoryTheory.Limits
open scoped nonZeroDivisors
section Pullback
variable {A : Model k Δ} {B : Model k Θ} {p : A.X.left ⟶ B.X.left}
  {c : Character N} {m : Fin r → chartMonoid σ}

lemma pullbackCover (sub : Subdivides Δ Θ) (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (s : σ ∈ Θ) (x : ↥(pullback p (B.j σ s) : Scheme.{u})) :
    ∃ τ, ∃ t : τ ∈ Δ, ∃ i : τ ⊆ σ, ∃ j : chartSpec k τ ⟶ pullback p (B.j σ s),
      IsOpenImmersion j ∧ j ≫ pullback.fst _ _ = A.j τ t ∧
      j ≫ pullback.snd _ _ = faceMap k i ∧ x ∈ Set.range j := by
  let u := pullback.fst p (B.j σ s)
  let v := pullback.snd p (B.j σ s)
  have := B.immersion σ s
  have eq : u ≫ p = v ≫ B.j σ s := pullback.condition
  obtain ⟨τ,t,i,y,hy⟩ := (preimageChart sub hp s (u x)).mp
    ⟨v x,congrArg (fun f : pullback p (B.j σ s) ⟶ B.X.left => f x) eq.symm⟩
  let j := pullback.lift (A.j τ t) (faceMap k i) (refinementMap hp t s i)
  have e : j ≫ u = A.j τ t := pullback.lift_fst ..
  have : IsOpenImmersion (j ≫ u) := e.symm ▸ A.immersion τ t
  exact ⟨τ,t,i,j,IsOpenImmersion.of_comp j u,e,pullback.lift_snd ..,y,
    u.isOpenEmbedding.injective ((congrArg (fun f : chartSpec k τ ⟶ A.X.left => f y) e).trans hy)⟩

lemma chartComposition {Y : Scheme.{u}} {R S : CommRingCat.{u}}
    (j : Spec S ⟶ Y) [IsOpenImmersion j] (q : Y ⟶ Spec R) (g : R ⟶ S)
    (e : j ≫ q = Spec.map g) :
    (Scheme.ΓSpecIso R).inv ≫ q.appLE ⊤ j.opensRange le_top ≫
      (coordinates j j.opensRange rfl).hom = g := by
  simp only [coordinates, Iso.trans_hom, asIso_hom]
  erw [Scheme.Hom.appLE_comp_appLE_assoc]
  change (Scheme.ΓSpecIso R).inv ≫ (j ≫ q).appTop ≫ (Scheme.ΓSpecIso S).hom = _
  rw [e,Scheme.ΓSpecIso_naturality,Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
lemma imageOnChart {Y : Scheme.{u}} (q : Y ⟶ chartSpec k σ)
    (j : chartSpec k τ ⟶ Y) [IsOpenImmersion j] (i : τ ⊆ σ)
    (e : j ≫ q = faceMap k i) (m : Fin r → chartMonoid σ) :
    let V : Y.affineOpens := ⟨j.opensRange,isAffineOpen_opensRange j⟩
    let E := (coordinates j j.opensRange rfl).commRingCatIsoToRingEquiv
    ((imageIdeal (idealSheaf k m) q).ideal V).map E.toRingHom =
      (center m k).map (restrictRing k i).toRingHom := by
  intro V E
  let U : (chartSpec k σ).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  have eq := chartComposition j q (CommRingCat.ofHom (restrictRing k i).toRingHom) e
  rw [Blowup.charts.2.2.2.1 _ q U V le_top]
  unfold U
  rw [idealSheaf_top,Ideal.map_map,Ideal.map_map]
  exact congrArg (Ideal.map · (center m k)) (congrArg CommRingCat.Hom.hom eq)

set_option backward.isDefEq.respectTransparency false in
lemma effective (sub : Subdivides Δ Θ) (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (s : σ ∈ Θ) (ha : Presents Δ σ h a) (hm : ∀ i, (m i).val = a i + c) :
    IsEffectiveCartier (imageIdeal (idealSheaf k m) (pullback.snd p (B.j σ s))) := by
  intro x
  obtain ⟨τ,t,i,j,ho,_,e,hx⟩ := pullbackCover sub hp s x
  obtain ⟨l,hl⟩ := ha.2.2 τ t i
  obtain ⟨z,_,hz⟩ := localGenerator (k := k) t i ha hm hl
  let E := (coordinates j j.opensRange rfl).commRingCatIsoToRingEquiv
  have := ToricCharts.chartDomain A.toAtlas t
  refine ⟨⟨j.opensRange,isAffineOpen_opensRange j⟩,hx,E.symm (single z (1:k)),?_,?_⟩
  · apply mem_nonZeroDivisors_of_injective E.injective
    rw [E.apply_symm_apply,mem_nonZeroDivisors_iff_ne_zero]
    exact single_ne_zero.mpr one_ne_zero
  · apply E.idealComapOrderIso.symm.injective
    change Ideal.map E.toRingHom _ = Ideal.map E.toRingHom _
    rw [imageOnChart _ j i e m,hz,Ideal.map_span,Set.image_singleton]
    exact congrArg (fun a => Ideal.span {a}) (E.apply_symm_apply _).symm

lemma blowupLift (sub : Subdivides Δ Θ) (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (s : σ ∈ Θ) (ha : Presents Δ σ h a) (hm : ∀ i, (m i).val = a i + c) :
    ∃! f : pullback p (B.j σ s) ⟶ (blowup _ (idealSheaf k m)).left,
      f ≫ (blowup _ (idealSheaf k m)).hom = pullback.snd p (B.j σ s) :=
  Blowup.universal.1 _ _ (effective sub hp s ha hm)
end Pullback

open private chartAlgebraEquiv chartAlgebraEquiv_algebraMap_of_eq
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts
open SchemeFoundations.SmoothCenterBlowupCharts (generatingChartsCover)

section Rees
variable (k : Type u) [Field k] (m : Fin r → chartMonoid σ)
abbrev ReesRing (i : Fin r) := chartAlgebra (center m k) (gen m i k)
abbrev ReesSpec (i : Fin r) := Spec (CommRingCat.of (ReesRing k m i))
abbrev projection (i : Fin r) : ReesSpec k m i ⟶ chartSpec k σ :=
  Spec.map (CommRingCat.ofHom (algebraMap (chartRing k σ) (ReesRing k m i)))
abbrev modification := blowup _ (idealSheaf k m)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
lemma reesCover :
    ∃ j : ∀ i, ReesSpec k m i ⟶ (modification k m).left,
      (∀ i, IsOpenImmersion (j i) ∧ j i ≫ (modification k m).hom = projection k m i) ∧
      ∀ x : (modification k m).left, ∃ i, x ∈ Set.range (j i) := by
  let R := CommRingCat.of (chartRing k σ)
  let I := idealSheaf k m
  let U : (Spec R).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let E := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  have hI : (center m k).map E.toRingHom = I.ideal U := (idealSheaf_top k m).symm
  let b (i : Fin r) : I.ideal U :=
    ⟨E (gen m i k),hI ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i))⟩
  have hb : Ideal.span (Set.range fun i => (b i).val) = I.ideal U := by
    change Ideal.span (Set.range fun i => E (gen m i k)) = I.ideal U
    rw [← hI,center,Ideal.map_span,← Set.range_comp]
    rfl
  obtain ⟨M,G,d,_,chart,_⟩ := Blowup.charts.2.2.1 _ I
  let C (i : Fin r) := chartAlgebra (I.ideal U) (b i).val
  let l (i : Fin r) := chartImmersion M U (b i) (d U (b i)) ≫ G.ι.app U
  let ψ (i : Fin r) : ReesRing k m i ≃+* C i :=
    (hI ▸ chartAlgebraEquiv E (center m k) (gen m i k) :
      ReesRing k m i ≃+* chartAlgebra (I.ideal U) (E (gen m i k)))
  have comm (i : Fin r) (x : R) :
      ψ i (algebraMap R (ReesRing k m i) x) = algebraMap Γ(Spec R,U.val) (C i) (E x) :=
    chartAlgebraEquiv_algebraMap_of_eq E (center m k) (I.ideal U) hI (gen m i k) x
  let q (i : Fin r) := Spec.map (CommRingCat.ofHom (ψ i).symm.toRingHom)
  have iso (i) : IsIso (q i) := by
    let g := CommRingCat.ofHom (ψ i).symm.toRingHom
    have : IsIso g := (ConcreteCategory.isIso_iff_bijective _).mpr (ψ i).symm.bijective
    exact inferInstanceAs (IsIso (Spec.map g))
  refine ⟨fun i => q i ≫ l i,?_,?_⟩
  · intro i
    have := iso i
    have : IsOpenImmersion (l i) := (chart U (b i)).1
    refine ⟨inferInstance,?_⟩
    have eq : l i ≫ (modification k m).hom =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(Spec R,U.val) (C i))) ≫ U.2.fromSpec :=
      (chart U (b i)).2
    have hu : U.2.fromSpec = Spec.map (Scheme.ΓSpecIso R).inv := by
      rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
    rw [Category.assoc,eq,hu]
    unfold q projection
    rw [← Spec.map_comp,← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change (ψ i).symm (algebraMap Γ(Spec R,U.val) (C i) (E x)) = _
    rw [← comm,RingEquiv.symm_apply_apply]
    rfl
  · intro x
    obtain ⟨i,y,hy⟩ := generatingChartsCover M G U b hb (fun i => d U (b i)) x trivial
    have := iso i
    obtain ⟨z,hz⟩ := (q i).homeomorph.surjective y
    exact ⟨i,z,(congrArg (l i) (show q i z = y from hz)).trans hy⟩

end Rees

section Standard
variable {m : Fin r → chartMonoid σ}

lemma faceEffective (hl : IsLattice N) (hs : IsCone σ) (i : Fin r) :
    IsEffectiveCartier (imageIdeal (idealSheaf k m)
      (faceMap k (show region m i ⊆ σ from fun _ hx => hx.1))) := by
  let j : region m i ⊆ σ := fun _ hx => hx.1
  let X := chartSpec k (region m i)
  let q := faceMap k j
  intro x
  let V : X.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let U : (chartSpec k σ).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let E := (Scheme.ΓSpecIso (.of (chartRing k (region m i)))).commRingCatIsoToRingEquiv
  obtain ⟨_,hn,hg,_⟩ := (MonomialBlowup.gluing hl hs m i k).1
  let z := restrictRing k j (gen m i k)
  have : IsDomain (chartRing k (region m i)) :=
    (TOR01.normal hl (MonomialBlowup.geometry hl hs m i).2.1 k).1
  refine ⟨V,trivial,E.symm z,?_,?_⟩
  · apply mem_nonZeroDivisors_of_injective E.injective
    rw [E.apply_symm_apply,mem_nonZeroDivisors_iff_ne_zero]
    exact hn
  · apply E.idealComapOrderIso.symm.injective
    change Ideal.map E.toRingHom _ = Ideal.map E.toRingHom _
    have he : E.toRingHom.comp ((q.appLE ⊤ ⊤ le_top).hom.comp
        (Scheme.ΓSpecIso (.of (chartRing k σ))).inv.hom) = (restrictRing k j).toRingHom := by
      let g := CommRingCat.ofHom (restrictRing k j).toRingHom
      exact congrArg CommRingCat.Hom.hom
        (show (Scheme.ΓSpecIso _).inv ≫ (Spec.map g).appTop ≫ (Scheme.ΓSpecIso _).hom = g by
          rw [Scheme.ΓSpecIso_naturality,Iso.inv_hom_id_assoc])
    rw [Blowup.charts.2.2.2.1 _ q U V le_top]
    unfold U V
    erw [idealSheaf_top,Ideal.map_map,Ideal.map_map,he ]
    conv_rhs => rw [Ideal.map_span,Set.image_singleton]
    exact hg.trans (congrArg (fun a => Ideal.span {a}) (E.apply_symm_apply z).symm)

lemma finiteFactor (hl : IsLattice N) (hs : IsCone σ) (i : Fin r)
    {Y : Scheme.{u}} (q : Y ⟶ chartSpec k σ)
    (f : Y ⟶ (modification k m).left) (hf : f ≫ (modification k m).hom = q)
    (j : ReesSpec k m i ⟶ (modification k m).left)
    (hj : j ≫ (modification k m).hom = projection k m i)
    (l : chartSpec k (region m i) ⟶ Y)
    (hlq : l ≫ q = faceMap k (show region m i ⊆ σ from fun _ hx => hx.1)) :
    ∃ g : chartSpec k (region m i) ⟶ ReesSpec k m i, IsFinite g ∧ Function.Surjective g ∧ g ≫ j = l ≫ f := by
  obtain ⟨F,hinj,hfin,base⟩ := finiteChart hl hs m i k
  let g := Spec.map (CommRingCat.ofHom F)
  refine ⟨g,(IsFinite.SpecMap_iff _).mpr hfin,hfin.to_isIntegral.comap_surjective hinj,?_⟩
  apply (Blowup.universal.1 (idealSheaf k m) _ (faceEffective hl hs i)).unique
  · change (g ≫ j) ≫ (modification k m).hom = _
    rw [Category.assoc,hj]
    unfold g projection faceMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext base)
  · change (l ≫ f) ≫ (modification k m).hom = _
    rw [Category.assoc,hf,hlq]
end Standard

lemma finiteOnOpen {X Y U V : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [Nonempty U]
    (f : X ⟶ Y) [IsSeparated f] (j : V ⟶ Y) [IsOpenImmersion j]
    (l : U ⟶ X) [IsOpenImmersion l] (g : U ⟶ V) [IsFinite g]
    (e : g ≫ j = l ≫ f) : IsFinite (pullback.snd f j) := by
  let a := pullback.lift l g e.symm
  let p := pullback.fst f j
  let q := pullback.snd f j
  have h : a ≫ p = l := pullback.lift_fst ..
  have h' : a ≫ q = g := pullback.lift_snd ..
  have : IsOpenImmersion (a ≫ p) := h.symm ▸ inferInstanceAs (IsOpenImmersion l)
  have := IsOpenImmersion.of_comp a p
  have : IsFinite (a ≫ q) := h'.symm ▸ inferInstanceAs (IsFinite g)
  have := IsFinite.of_comp a q
  have : Nonempty (pullback f j : Scheme.{u}) := Nonempty.map a inferInstance
  have := isIntegral_of_isOpenImmersion p
  have : IsIso a := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    apply TopologicalSpace.Opens.ext
    exact IsClopen.eq_univ ⟨a.isClosedMap.isClosed_range,a.isOpenEmbedding.isOpen_range⟩
      (Set.range_nonempty _)
  have eq : q = inv a ≫ g := by rw [← h',IsIso.inv_hom_id_assoc]
  change IsFinite q
  rw [eq]
  infer_instance

section Finite
variable {A : Model k Δ} {B : Model k Θ} {p : A.X.left ⟶ B.X.left}
  {c : Character N} {m : Fin r → chartMonoid σ}

lemma separatedRefinement (hp : Induced A B (RingHom.id k) LinearMap.id p) :
    IsSeparated p := by
  have : IsSeparated (p ≫ B.X.hom) := by
    rw [hp.2.1]
    have := A.separated
    have : IsIso (CommRingCat.ofHom (RingHom.id k)) :=
      inferInstanceAs (IsIso (𝟙 (CommRingCat.of k)))
    infer_instance
  exact IsSeparated.of_comp p B.X.hom

set_option backward.isDefEq.respectTransparency false in
lemma finiteLift (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (s : σ ∈ Θ) (ha : Presents Δ σ h a) (hm : ∀ i, (m i).val = a i + c)
    (f : pullback p (B.j σ s) ⟶ (modification k m).left)
    (hf : f ≫ (modification k m).hom = pullback.snd p (B.j σ s)) : IsFinite f := by
  obtain ⟨j,hj,cover⟩ := reesCover k m
  let C : (modification k m).left.OpenCover :=
    Scheme.Cover.mkOfCovers (Fin r) (ReesSpec k m) j cover (fun i => (hj i).1)
  have := separatedRefinement hp
  have := B.immersion σ s
  have := A.integral
  have : IsSeparated (f ≫ (modification k m).hom) := by rw [hf]; infer_instance
  have := IsSeparated.of_comp f (modification k m).hom
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite) C).mpr
  intro i
  change Fin r at i
  have t : region m i ∈ Δ := (shiftedRegion ha hm i).symm ▸ ha.2.1 i
  let inc : region m i ⊆ σ := fun _ hx => hx.1
  let l := pullback.lift (A.j _ t) (faceMap k inc) (refinementMap hp t s inc)
  have : IsOpenImmersion (l ≫ pullback.fst p (B.j σ s)) := by
    unfold l
    rw [pullback.lift_fst]
    exact A.immersion _ t
  have := IsOpenImmersion.of_comp l (pullback.fst p (B.j σ s))
  have : Nonempty (chartSpec k (region m i)) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (chartRing k (region m i))))
  have : Nonempty (pullback p (B.j σ s) : Scheme.{u}) := Nonempty.map l inferInstance
  have := isIntegral_of_isOpenImmersion (pullback.fst p (B.j σ s))
  obtain ⟨g,hg,_,eq⟩ := finiteFactor B.fan.1 (B.fan.2.1.2.1 σ s) i _ f hf (j i)
    (hj i).2 l (pullback.lift_snd ..)
  have := (hj i).1
  exact finiteOnOpen f (j i) l g eq

lemma projectiveChart (sub : Subdivides Δ Θ) (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (s : σ ∈ Θ) (H : Support Δ Θ h) : ClassicallyProjective (pullback.snd p (B.j σ s)) := by
  obtain ⟨r,a,ha⟩ := H σ s
  have hs := B.fan.2.1.2.1 σ s
  obtain ⟨c,m,hm⟩ := commonShift B.fan.1 hs a
  obtain ⟨i,_⟩ := (ha.1 0 (ToricCharts.zero_sub hs.1 (Set.mem_singleton _))).2
  obtain ⟨f,hf,_⟩ := blowupLift sub hp s ha hm
  have := finiteLift hp s ha hm f hf
  rw [← hf]
  exact projectiveFinite B.fan.1 hs (Nat.zero_le i.val |>.trans_lt i.isLt) f

end Finite
section Identification
open SchemeFoundations.IntegralSchemeNormalization
open SchemeFoundations.NormalizationDominantFactorization
open SchemeFoundations.NormalizationAffineComparison
open private genericPointMorphism_dominant exists_genericPointMap
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationDominantFactorization

lemma finiteNormalizationIso {T Y Z S : Scheme.{u}} [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsIntegral Z] [Nonempty T] (hY : Y.IsNormal)
    (f : Y ⟶ Z) [IsFinite f] [IsDominant f] (π : Z ⟶ S) [IsSeparated π]
    (t : T ⟶ Y) [IsOpenImmersion t] [IsOpenImmersion (t ≫ f ≫ π)] :
    ∃ e : Y ≅ normalization Z, e.hom ≫ fromNormalization Z = f := by
  let p := genericPointMorphism Z
  let q := genericPointMorphism Y
  have : IsDominant q := genericPointMorphism_dominant Y
  have : IsDominant p := genericPointMorphism_dominant Z
  obtain ⟨a,ha⟩ := exists_genericPointMap f
  change a ≫ p = q ≫ f at ha
  have : Subsingleton (Spec Z.functionField) := inferInstanceAs (Subsingleton (PrimeSpectrum Z.functionField))
  have : Subsingleton (Spec Y.functionField) := inferInstanceAs (Subsingleton (PrimeSpectrum Y.functionField))
  have : IsDominant a := ⟨fun x => subset_closure ⟨Classical.arbitrary _,Subsingleton.elim _ _⟩⟩
  have : AlgebraicGeometry.IsIntegral T := isIntegral_of_isOpenImmersion t
  have hq : Set.range q ⊆ Set.range t := by
    rintro _ ⟨x,rfl⟩
    rw [show x = IsLocalRing.closedPoint Y.functionField from Subsingleton.elim _ _]
    exact ⟨genericPoint T,(genericPoint_eq_of_isOpenImmersion t).trans
      Y.fromSpecStalk_closedPoint.symm⟩
  let u := IsOpenImmersion.lift t q hq
  have hu : u ≫ t = q := IsOpenImmersion.lift_fac .. 
  have hb : Set.range (p ≫ π) ⊆ Set.range (t ≫ f ≫ π) := by
    rintro _ ⟨x,rfl⟩
    let y : Spec Y.functionField := Classical.arbitrary _
    rw [show x = a y from Subsingleton.elim _ _]
    exact ⟨u y,congrArg (fun g : Spec Y.functionField ⟶ S => g y)
      (show u ≫ t ≫ f ≫ π = a ≫ p ≫ π by
        rw [← Category.assoc,hu,← Category.assoc a,ha,Category.assoc])⟩
  let v := IsOpenImmersion.lift (t ≫ f ≫ π) (p ≫ π) hb
  have hv : v ≫ t ≫ f ≫ π = p ≫ π := IsOpenImmersion.lift_fac ..
  have av : a ≫ v = u := by
    rw [← cancel_mono (t ≫ f ≫ π),Category.assoc,hv,← Category.assoc a,ha,
      Category.assoc,← Category.assoc u,hu]
  let b := v ≫ t
  have ab : a ≫ b = q := by unfold b; rw [← Category.assoc,av,hu]
  have bf : b ≫ f = p := by
    refine ext_of_isDominant_of_isSeparated π (by unfold b; rw [Category.assoc,Category.assoc,hv]) a ?_
    · rw [← Category.assoc,ab,ha]
  let d := p.normalizationDesc b f bf.symm
  have df : d ≫ f = fromNormalization Z := p.normalizationDesc_comp b f bf.symm
  obtain ⟨g,hg,_⟩ := existsUnique_factorization_of_isIntegral hY f
  have hpb := genericPullback Z
  have gen : q ≫ g = a ≫ p.toNormalization := by
    have hc : (q ≫ g) ≫ fromNormalization Z = a ≫ p := by rw [Category.assoc,hg,ha]
    have hl : hpb.lift (q ≫ g) a hc = a := by simpa using hpb.lift_snd (q ≫ g) a hc
    simpa only [hl] using (hpb.lift_fst (q ≫ g) a hc).symm
  have gd : g ≫ d = 𝟙 Y := by
    refine ext_of_isDominant_of_isSeparated f (by rw [Category.assoc,df,hg,Category.id_comp]) q ?_
    rw [← Category.assoc,gen,Category.assoc,Category.comp_id]
    exact (congrArg (a ≫ ·) (p.toNormalization_normalizationDesc b f bf.symm)).trans ab
  have := integral_normalization Z
  have : IsDominant (fromNormalization Z) := ⟨(surjective_fromNormalization Z).denseRange⟩
  have dg : d ≫ g = 𝟙 _ := by
    apply (existsUnique_factorization_of_isIntegral (normal_normalization Z)
      (fromNormalization Z)).unique
    · rw [Category.assoc,hg,df]
    · rw [Category.id_comp]
  exact ⟨⟨g,d,gd,dg⟩,hg⟩

open private blowup_isSeparated from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupUniversalProperty
variable {A : Model k Δ} {B : Model k Θ} {p : A.X.left ⟶ B.X.left}
  {c : Character N} {m : Fin r → chartMonoid σ}

lemma surjectiveLift (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (s : σ ∈ Θ) (ha : Presents Δ σ h a) (hm : ∀ i, (m i).val = a i + c)
    (f : pullback p (B.j σ s) ⟶ (modification k m).left)
    (hf : f ≫ (modification k m).hom = pullback.snd p (B.j σ s)) :
    Function.Surjective f := by
  obtain ⟨j,hj,cover⟩ := reesCover k m
  intro x
  obtain ⟨i,y,rfl⟩ := cover x
  have t : region m i ∈ Δ := (shiftedRegion ha hm i).symm ▸ ha.2.1 i
  let inc : region m i ⊆ σ := fun _ hx => hx.1
  let l := pullback.lift (A.j _ t) (faceMap k inc) (refinementMap hp t s inc)
  obtain ⟨g,_,surj,eq⟩ := finiteFactor B.fan.1 (B.fan.2.1.2.1 σ s) i _ f hf (j i)
    (hj i).2 l (pullback.lift_snd ..)
  obtain ⟨z,rfl⟩ := surj y
  exact ⟨l z,congrArg (fun a : chartSpec k (region m i) ⟶ (modification k m).left => a z)
    eq.symm⟩

lemma reducedBlowup (hl : IsLattice N) (hs : IsCone σ) (m : Fin r → chartMonoid σ) :
    AlgebraicGeometry.IsReduced (modification k m).left := by
  obtain ⟨j,hj,cover⟩ := reesCover k m
  let C : (modification k m).left.OpenCover :=
    Scheme.Cover.mkOfCovers (Fin r) (ReesSpec k m) j cover (fun i => (hj i).1)
  have : ∀ i, AlgebraicGeometry.IsReduced (C.X i) := by
    intro i
    change Fin r at i
    obtain ⟨F,hinj,_,_⟩ := finiteChart hl hs m i k
    have := (TOR01.normal hl (MonomialBlowup.geometry hl hs m i).2.1 k).1
    have : IsDomain (ReesRing k m i) := Function.Injective.isDomain F hinj
    exact (affine_isReduced_iff (.of (ReesRing k m i))).mpr inferInstance
  exact AlgebraicGeometry.IsReduced.of_openCover _ C

set_option backward.isDefEq.respectTransparency false in
lemma normalizedLift (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (s : σ ∈ Θ) (ha : Presents Δ σ h a) (hm : ∀ i, (m i).val = a i + c)
    (f : pullback p (B.j σ s) ⟶ (modification k m).left)
    (hf : f ≫ (modification k m).hom = pullback.snd p (B.j σ s)) :
    ∃ _ : AlgebraicGeometry.IsIntegral (modification k m).left,
    ∃ e : pullback p (B.j σ s) ≅ normalization (modification k m).left,
      e.hom ≫ fromNormalization (modification k m).left = f := by
  let Y := pullback p (B.j σ s)
  let Z := (modification k m).left
  let u := pullback.fst p (B.j σ s)
  let z : Set (RealSpace N) := {0}
  let i : z ⊆ σ := ToricCharts.zero_sub (B.fan.2.1.2.1 σ s).1
  let t := pullback.lift (A.j z A.fan.2.2) (faceMap k i)
    (refinementMap hp A.fan.2.2 s i)
  have := B.immersion σ s
  have := A.integral
  have : Nonempty (chartSpec k z) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (chartRing k z)))
  have : Nonempty Y := Nonempty.map t inferInstance
  have : AlgebraicGeometry.IsIntegral Y := isIntegral_of_isOpenImmersion u
  have hY : Y.IsNormal := by
    intro x
    have := A.normal (u x)
    exact ⟨inferInstance,IsIntegrallyClosed.of_equiv
      (asIso (u.stalkMap x)).commRingCatIsoToRingEquiv⟩
  have surj := surjectiveLift hp s ha hm f hf
  have : IsDominant f := ⟨surj.denseRange⟩
  have : IrreducibleSpace Z := surj.irreducibleSpace f.continuous
  have : AlgebraicGeometry.IsReduced Z := reducedBlowup B.fan.1 (B.fan.2.1.2.1 σ s) m
  have hz := isIntegral_of_irreducibleSpace_of_isReduced Z
  have := finiteLift hp s ha hm f hf
  have : IsOpenImmersion (t ≫ u) := by
    unfold t u
    rw [pullback.lift_fst]
    exact A.immersion _ _
  have := IsOpenImmersion.of_comp t u
  have : IsOpenImmersion (t ≫ f ≫ (modification k m).hom) := by
    rw [hf]
    unfold t
    rw [pullback.lift_snd]
    have : IsOpenImmersion (faceMap k i ≫ B.j σ s) := by
      rw [B.restrict _ s _ B.fan.2.2]
      exact B.immersion _ _
    exact IsOpenImmersion.of_comp _ (B.j σ s)
  have : IsSeparated (modification k m).hom := blowup_isSeparated _
  exact ⟨hz,finiteNormalizationIso hY f (modification k m).hom t⟩

end Identification

section Positivity
open Specs.SchemeFoundations.RelativeProj (QCGradedAlgebra Gluing)
open Specs.SchemeFoundations.ProjTwistingLine (X GeneratedInDegreeOne LocalDegreeOne
  standardOpen standardOpen_le chartRatio TwistingData restrictModule)
open SchemeFoundations.LineBundleSpecs (nonvanishing IsLineBundle)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealModule)
open private basicOpen_ratio from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
open private basicOpen_eq_inf_nonvanishing from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private nonvanishing_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private powerIsLineBundle from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
open TopologicalSpace

variable {S : Scheme.{u}} {D : QCGradedAlgebra S} (G : Gluing D (relativeProj S D))
set_option backward.isDefEq.respectTransparency false in
lemma overlapRatio (U : S.affineOpens) (f g : LocalDegreeOne D U) :
    (X D).basicOpen (chartRatio G U f g) = standardOpen G U f ⊓ standardOpen G U g := by
  let j : Proj (D.grading U.val) ⟶ X D := G.ι.app U
  let z := Proj.awayToSection (D.grading U.val) f.val
    (Specs.SchemeFoundations.ProjTwistingLine.ratio (D.grading U.val) f.property g.property)
  change (X D).basicOpen ((j.appIso _).inv z) = _
  rw [← Scheme.image_basicOpen (f := j) z, show (Proj (D.grading U.val)).basicOpen z =
      Proj.basicOpen (D.grading U.val) f.val ⊓ Proj.basicOpen (D.grading U.val) g.val from
        basicOpen_ratio _ f.property g.property]
  apply Opens.ext
  exact Set.image_inter j.isOpenEmbedding.injective

lemma standardCoverTop [IsAffine S] (hd : GeneratedInDegreeOne D) (x : X D) :
    let U : S.affineOpens := ⟨⊤,isAffineOpen_top S⟩
    ∃ f : LocalDegreeOne D U, x ∈ standardOpen G U f := by
  intro U
  obtain ⟨y,_,hy⟩ := Scheme.exists_preimage_of_isPullback (G.isPullback U)
    ⟨(relativeProj S D).hom x,trivial⟩ x rfl
  have hcov : (⨆ f : LocalDegreeOne D U, Proj.basicOpen (D.grading U.val) f.val) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' _ _ (fun f => ⟨1,f.property⟩) (hd U)
  obtain ⟨f,hf⟩ := Opens.mem_iSup.mp (hcov.symm ▸ (show y ∈ (⊤ : (D.chart U).Opens) from trivial) :
    y ∈ ⨆ f : LocalDegreeOne D U, Proj.basicOpen (D.grading U.val) f.val)
  exact ⟨f,y,hf,hy⟩

set_option backward.isDefEq.respectTransparency false in
lemma ampleTwisting [IsAffine S] [CompactSpace (X D)] (hd : GeneratedInDegreeOne D)
    (L : LineBundle (X D)) (T : TwistingData G L.val) : IsAmple L := by
  let U : S.affineOpens := ⟨⊤,isAffineOpen_top S⟩
  let s : LocalDegreeOne D U → Γ(L.val,⊤) := fun i => T.sections U i
  have eq (i : LocalDegreeOne D U) : nonvanishing (s i) = standardOpen G U i := by
    ext x
    obtain ⟨j,hj⟩ := standardCoverTop G hd x
    have he := basicOpen_eq_inf_nonvanishing L.property (s i) (s j)
      (U := standardOpen G U j) (T.isFrame U j) (chartRatio G U j i) (T.value U j i)
    rw [overlapRatio] at he
    exact ⟨fun hx => ((show x ∈ standardOpen G U j ⊓ standardOpen G U i from
      he.symm ▸ (show x ∈ standardOpen G U j ⊓ nonvanishing (s i) from ⟨hj,hx⟩))).2,
      fun hx => ((show x ∈ standardOpen G U j ⊓ nonvanishing (s i) from
      he ▸ (show x ∈ standardOpen G U j ⊓ standardOpen G U i from ⟨hj,hx⟩))).2⟩
  apply SchemeFoundations.SectionDenominators.ampleBasis
  intro x
  obtain ⟨i,hi⟩ := standardCoverTop G hd x
  let e := (SchemeFoundations.LineBundles.tensorUnitLeft L.val).symm
  exact ⟨_,⟨SchemeFoundations.ReesImageIdealTwisting.standardOpenAffine G U i,
    1,Nat.one_pos,e.hom.app ⊤ (s i),
    (nonvanishing_iso L.property (powerIsLineBundle L 1) e _).trans (eq i)⟩,hi⟩

lemma ampleImage [IsAffine S] (I : S.IdealSheafData) [CompactSpace (blowup S I).left]
    (h : IsLineBundle (idealModule (imageIdeal I (blowup S I).hom))) :
    IsAmple (X := (blowup S I).left) ⟨_,h⟩ := by
  obtain ⟨M,hm⟩ := Blowup.charts.1 S I
  suffices ∀ (Z : Over S), Z = relativeProj S M.algebra → ∀ (_ : CompactSpace Z.left)
      (a : IsLineBundle (idealModule (imageIdeal I Z.hom))),
      IsAmple (X := Z.left) ⟨_,a⟩ from this _ hm _ h
  rintro _ rfl _ a
  obtain ⟨G⟩ := SchemeFoundations.RelativeProj.gluing S M.algebra
  obtain ⟨T,_⟩ := Blowup.exceptional.2.1 M G
  exact ampleTwisting G (SchemeFoundations.SmoothCenterExceptionalDivisor.reesGeneratedInDegreeOne M)
    ⟨_,a⟩ T
end Positivity

section Assembly
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealModule)
open AmpleLemmas
open SchemeFoundations.IntegralSchemeNormalization
variable {A : Model k Δ} {B : Model k Θ} {p : A.X.left ⟶ B.X.left}
  {c : Character N} {m : Fin r → chartMonoid σ}

lemma ampleOnRange {X Z : Scheme.{u}} (L : LineBundle X) (u : Z ⟶ X) [IsOpenImmersion u]
    (f : Z ⟶ (modification k m).left) [IsFinite f] (hr : 0 < r)
    (W : X.Opens) (hw : W = u.opensRange)
    (e : (Scheme.Modules.pullback u).obj L.val ≅ (Scheme.Modules.pullback f).obj
      (idealModule (imageIdeal (idealSheaf k m) (modification k m).hom))) :
    ∃ hc : CompactSpace W.toScheme, @IsAmple _ hc (restriction L W) := by
  let J := imageIdeal (idealSheaf k m) (modification k m).hom
  have hJ := SchemeFoundations.SmoothCenterBlowupCharts.idealModuleLineBundle J
    (Blowup.exceptional.1 _ _)
  let K : LineBundle (modification k m).left := ⟨_,hJ⟩
  have proper : IsProper (modification k m).hom := by
    obtain ⟨n,i,hi,eq⟩ := projectiveBlowup k m hr
    have := SchemeFoundations.ProperProjectiveSpace.isProper (chartSpec k σ) n
    exact eq ▸ (inferInstanceAs (IsProper (i ≫ (projectiveSpace (chartSpec k σ) n).hom)))
  let := QuasiCompact.compactSpace_of_compactSpace (modification k m).hom
  have hK : IsAmple K := ampleImage (idealSheaf k m) hJ
  have he : Set.range W.ι = Set.range u := by rw [Scheme.Opens.range_ι,hw]; rfl
  let j := (IsOpenImmersion.isoOfRangeEq W.ι u he).hom
  have hj : j ≫ u = W.ι := IsOpenImmersion.isoOfRangeEq_hom_fac W.ι u he
  let := QuasiCompact.compactSpace_of_compactSpace (j ≫ f)
  obtain ⟨M,hM,amp,_⟩ := Ample.finite.1 (j ≫ f) K hK
  let iso : (restriction L W).val ≅ M.val :=
    (Scheme.Modules.restrictFunctorIsoPullback W.ι).app L.val ≪≫
    eqToIso (congrArg (fun g => (Scheme.Modules.pullback g).obj L.val) hj.symm) ≪≫
    ((Scheme.Modules.pullbackComp j u).app L.val).symm ≪≫
    (Scheme.Modules.pullback j).mapIso e ≪≫ (Scheme.Modules.pullbackComp j f).app K.val ≪≫
    eqToIso hM.symm
  exact ⟨_,(ampleIso (M := restriction L W) (L := M) iso).mpr amp⟩

lemma relativeFromComparison (L : LineBundle A.X.left)
    (cmp : ∀ σ (s : σ ∈ Θ), ∃ (r : ℕ) (a : Fin r → Character N) (c : Character N)
        (m : Fin r → chartMonoid σ), Presents Δ σ h a ∧
        (∀ i, (m i).val = a i + c) ∧ Comparison A B p L σ s m) :
    IsRelativelyAmple p L := by
  intro y
  obtain ⟨σ,s,hy⟩ := B.covers y
  have := B.immersion σ s
  obtain ⟨r,a,c,m,ha,_,I,hI,hZ,e,hf,_,⟨iso⟩,_⟩ := cmp σ s
  obtain ⟨i,_⟩ := (ha.1 0 (ToricCharts.zero_sub (B.fan.2.1.2.1 σ s).1
    (Set.mem_singleton _))).2
  have hi : I = idealSheaf k m :=
    Scheme.IdealSheafData.ext_of_isAffine (hI.trans (idealSheaf_top k m).symm)
  subst I
  let W := p ⁻¹ᵁ (B.j σ s).opensRange
  obtain ⟨hc,amp⟩ := ampleOnRange (m := m) L (pullback.fst p (B.j σ s))
    (e.hom ≫ fromNormalization _) (Nat.zero_le i.val |>.trans_lt i.isLt) W
    (Scheme.Hom.opensRange_pullbackFst ..).symm iso
  exact ⟨⟨_,isAffineOpen_opensRange (B.j σ s)⟩,hy,hc,(restriction L W).property,amp⟩

lemma comparison (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (s : σ ∈ Θ) (ha : Presents Δ σ h a) (hm : ∀ i, (m i).val = a i + c)
    (L : LineBundle A.X.left) (f : pullback p (B.j σ s) ⟶ (modification k m).left)
    (hf : f ≫ (modification k m).hom = pullback.snd p (B.j σ s))
    (iso : Nonempty ((Scheme.Modules.pullback (pullback.fst p (B.j σ s))).obj L.val ≅
      (Scheme.Modules.pullback f).obj
        (idealModule (imageIdeal (idealSheaf k m) (modification k m).hom)))) :
    Comparison A B p L σ s m := by
  obtain ⟨hz,e,he⟩ := normalizedLift hp s ha hm f hf
  have := finiteLift hp s ha hm f hf
  have hs := B.fan.2.1.2.1 σ s
  obtain ⟨i,_⟩ := (ha.1 0 (ToricCharts.zero_sub hs.1 (Set.mem_singleton _))).2
  refine ⟨idealSheaf k m,idealSheaf_top k m,hz,e,?_⟩
  change IsFinite (e.hom ≫ fromNormalization _) ∧ _
  rw [he]
  exact ⟨inferInstance,hf,iso,hf ▸ projectiveFinite B.fan.1 hs
    (Nat.zero_le i.val |>.trans_lt i.isLt) f⟩
end Assembly
section Divisors
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealModule)
open Specs.SchemeFoundations.SurfaceDivisorIntersection (RepresentsEffective)
open SchemeFoundations.CartierAndWeilDivisors (pullbackCartier pullbackCartier_equation
  pullAssociatedHom)
open private pullAssociatedHom_isIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private uniquely_represents_effective effective_negative_module pullback_effective_on_integral
  equation_map_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PointBlowupIntersectionFormulas

lemma associatedPull {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] (u : Y ⟶ X) [IsDominant u] (D : CartierDiv X) :
    Nonempty ((Scheme.Modules.pullback u).obj (associatedModule D) ≅
      associatedModule (pullbackCartier u D)) := by
  have := pullAssociatedHom_isIso u D
  exact ⟨asIso (pullAssociatedHom u D)⟩

lemma principalShift {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (D : CartierDiv X) (b : X.functionFieldˣ) :
    Nonempty (associatedModule D ≅
      associatedModule (D + principalCartierHom X (Additive.ofMul b))) := by
  let P := principalCartierHom X (Additive.ofMul b)
  let L (E : CartierDiv X) : LineBundle X := ⟨_,associatedLine X E⟩
  have he : SchemeFoundations.CartierPicard.toPic X D =
      SchemeFoundations.CartierPicard.toPic X (D + P) := by
    have h : P ∈ (SchemeFoundations.CartierPicard.toPic X).ker := by
      rw [SchemeFoundations.CartierPicard.toPic_ker]
      exact ⟨_,rfl⟩
    rw [map_add,AddMonoidHom.mem_ker.mp h,add_zero]
  exact Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso X)
    (a := L D) (b := L (D + P)) (congrArg Additive.toMul he)

lemma idealPullDivisor {X Y Z : Scheme.{u}} [AlgebraicGeometry.IsIntegral Z]
    [AlgebraicGeometry.IsIntegral Y] (I : X.IdealSheafData)
    (π : Z ⟶ X) (hπ : IsEffectiveCartier (imageIdeal I π))
    (f : Y ⟶ Z) [IsDominant f] (q : Y ⟶ X) (hf : f ≫ π = q) :
    ∃ (he : IsEffectiveCartier (imageIdeal I q)) (E : CartierDiv Y),
      RepresentsEffective ⟨_,he⟩ E ∧
      Nonempty ((Scheme.Modules.pullback f).obj (idealModule (imageIdeal I π)) ≅
        associatedModule (-E)) := by
  subst q
  let J : EffectiveCartier Z := ⟨_,hπ⟩
  obtain ⟨D,hD,_⟩ := uniquely_represents_effective J
  obtain ⟨α⟩ := effective_negative_module J hD
  obtain ⟨he,hE⟩ := pullback_effective_on_integral f J hD
  obtain ⟨β⟩ := associatedPull f (-D)
  rw [map_neg] at β
  have e : imageIdeal I (f ≫ π) = imageIdeal J.val f :=
    Scheme.IdealSheafData.comap_comp ..
  rw [e]
  exact ⟨he,pullbackCartier f D,hE,⟨(Scheme.Modules.pullback f).mapIso α ≪≫ β⟩⟩

set_option backward.isDefEq.respectTransparency false in
lemma changeCoordinates {X Y : Scheme.{u}} {R : CommRingCat.{u}}
    (u : Y ⟶ X) (j : Spec R ⟶ Y) [IsOpenImmersion j]
    (l : Spec R ⟶ X) [IsOpenImmersion l] (e : j ≫ u = l)
    (le : j.opensRange ≤ u ⁻¹ᵁ l.opensRange) (a : R) :
    u.appLE _ _ le ((coordinates l _ rfl).inv a) = (coordinates j _ rfl).inv a := by
  subst l
  have w : u.appLE _ _ le ≫ (coordinates j _ rfl).hom =
      (coordinates (j ≫ u) _ rfl).hom := by
    simp only [coordinates,Iso.trans_hom,asIso_hom,Scheme.Hom.appLE_comp_appLE_assoc]
  have eq : (coordinates (j ≫ u) _ rfl).inv ≫ u.appLE _ _ le =
      (coordinates j _ rfl).inv := by
    rw [← cancel_mono (coordinates j _ rfl).hom,Category.assoc,w,Iso.inv_hom_id,Iso.inv_hom_id]
  exact ConcreteCategory.congr_hom eq a

variable (A : Model k Δ)
local instance : AlgebraicGeometry.IsIntegral A.X.left := A.integral
local instance (τ) (t : τ ∈ Δ) : IsOpenImmersion (A.j τ t) := A.immersion τ t

set_option backward.isDefEq.respectTransparency false in
lemma pulledCharacter {Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral Y]
    (u : Y ⟶ A.X.left) [IsDominant u] (t : τ ∈ Δ)
    (j : chartSpec k τ ⟶ Y) [IsOpenImmersion j] (e : j ≫ u = A.j τ t)
    (x : j.opensRange) [Nonempty j.opensRange] (z : chartMonoid τ) :
    functionFieldPullback u (rational A (chi k z.val)) =
      Y.germToFunctionField j.opensRange ((coordinates j _ rfl).inv (single z (1:k))) := by
  have le : j.opensRange ≤ u ⁻¹ᵁ (A.j τ t).opensRange := by
    rintro _ ⟨v,rfl⟩
    exact ⟨v,congrArg (fun g : chartSpec k τ ⟶ A.X.left => g v) e.symm⟩
  let y : (A.j τ t).opensRange := ⟨u x.val,le x.property⟩
  let : Nonempty (A.j τ t).opensRange := ⟨y⟩
  let r := (coordinates (A.j τ t) _ rfl).inv (single z (1:k))
  have hr : A.X.left.germToFunctionField _ r = rational A (chi k z.val) := by
    rw [← A.X.left.algebraMap_germ_eq_germToFunctionField y.property]
    have h := rationalOnChart A t _ rfl (single z (1:k)) y
    rw [inclusion_single] at h
    exact h
  rw [← hr]
  exact (equation_map_app u le x.property r).trans
    (congrArg (Y.germToFunctionField j.opensRange)
      (changeCoordinates u j _ e le (single z (1:k))))

variable {A} {B : Model k Θ} {p : A.X.left ⟶ B.X.left}
  {c : Character N} {m : Fin r → chartMonoid σ}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
lemma identifyEquations (sub : Subdivides Δ Θ) (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (s : σ ∈ Θ) (ha : Presents Δ σ h a) (hm : ∀ i, (m i).val = a i + c)
    (D : CartierDiv A.X.left) (hd : ∀ τ (t : τ ∈ Δ), ∃ b, Piece h τ b ∧
        HasEquation D (A.j τ t).opensRange (rationalUnit A b)⁻¹)
    [AlgebraicGeometry.IsIntegral (pullback p (B.j σ s))] [IsDominant (pullback.fst p (B.j σ s))]
    (E : CartierDiv (pullback p (B.j σ s)))
    (he : IsEffectiveCartier (imageIdeal (idealSheaf k m) (pullback.snd p (B.j σ s))))
    (hE : RepresentsEffective ⟨_,he⟩ E) :
    let u := pullback.fst p (B.j σ s)
    let w := Units.map (functionFieldPullback u).toMonoidHom (rationalUnit A c)⁻¹
    (-E) = pullbackCartier u D + principalCartierHom _ (Additive.ofMul w) := by
  intro u w
  let Y := pullback p (B.j σ s)
  let q := pullback.snd p (B.j σ s)
  apply Additive.toMul.injective
  apply Subtype.ext
  funext x
  obtain ⟨τ,t,i,j,ho,ju,jq,hx⟩ := pullbackCover sub hp s x.val
  obtain ⟨b,hb,hbD⟩ := hd τ t
  obtain ⟨z,hz,gen⟩ := localGenerator (k := k) t i ha hm hb
  let V : Y.affineOpens := ⟨j.opensRange,isAffineOpen_opensRange j⟩
  let : Nonempty V.val := ⟨⟨_,hx⟩⟩
  let F := (coordinates j j.opensRange rfl).commRingCatIsoToRingEquiv
  let a' : Γ(Y,V.val) := F.symm (single z (1:k))
  have hreg : a' ∈ Γ(Y,V.val)⁰ := by
    apply mem_nonZeroDivisors_of_injective F.injective
    have := ToricCharts.chartDomain A.toAtlas t
    rw [show F a' = _ from F.apply_symm_apply _,mem_nonZeroDivisors_iff_ne_zero]
    exact single_ne_zero.mpr one_ne_zero
  have hgen : (imageIdeal (idealSheaf k m) q).ideal V = Ideal.span {a'} := by
    apply F.idealComapOrderIso.symm.injective
    change Ideal.map F.toRingHom _ = Ideal.map F.toRingHom _
    rw [imageOnChart _ j i jq m,gen,Ideal.map_span,Set.image_singleton]
    exact congrArg (fun a => Ideal.span {a}) (F.apply_symm_apply _).symm
  have hx' : u x.val ∈ (A.j τ t).opensRange := by
    obtain ⟨v,hv⟩ := hx
    exact ⟨v,(congrArg (fun g : chartSpec k τ ⟶ A.X.left => g v) ju.symm).trans
      (congrArg u hv)⟩
  let φ := Units.map (functionFieldPullback u).toMonoidHom
  have G : E.toMul.val x = equationClass x.val (φ (rationalUnit A (b+c))) := by
    refine (hE V a' hreg hgen ⟨x.val,hx⟩).trans (congrArg (equationClass x.val) ?_)
    apply Units.ext
    rw [← hz]
    exact (pulledCharacter A u t j ju ⟨_,hx⟩ z).symm
  have H : (pullbackCartier u D).toMul.val x =
      equationClass x.val (φ (rationalUnit A b)⁻¹) :=
    pullbackCartier_equation u D _ _ hbD ⟨x.val,hx'⟩
  have add : rationalUnit A (b+c) = rationalUnit A b * rationalUnit A c := by
    apply Units.ext
    change rational A (chi k (b+c)) = rational A (chi k b) * rational A (chi k c)
    rw [chi_add,map_mul]
  change (E.toMul.val x)⁻¹ =
    (pullbackCartier u D).toMul.val x * equationClass x.val (φ (rationalUnit A c)⁻¹)
  rw [G,H,add,← map_inv,← map_mul,← map_mul,← map_inv,mul_inv]


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
lemma compareSupport (sub : Subdivides Δ Θ) (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (s : σ ∈ Θ) (ha : Presents Δ σ h a) (hm : ∀ i, (m i).val = a i + c)
    (D : CartierDiv A.X.left) (hd : ∀ τ (t : τ ∈ Δ), ∃ b, Piece h τ b ∧
        HasEquation D (A.j τ t).opensRange (rationalUnit A b)⁻¹) :
    Comparison A B p ⟨associatedModule D,associatedLine _ D⟩ σ s m := by
  let Y := pullback p (B.j σ s)
  let u := pullback.fst p (B.j σ s)
  let q := pullback.snd p (B.j σ s)
  obtain ⟨f,hf,_⟩ := blowupLift sub hp s ha hm
  obtain ⟨hz,_⟩ := normalizedLift hp s ha hm f hf
  have := B.immersion σ s
  let z : Set (RealSpace N) := {0}
  let i : z ⊆ σ := ToricCharts.zero_sub (B.fan.2.1.2.1 σ s).1
  let t := pullback.lift (A.j z A.fan.2.2) (faceMap k i)
    (refinementMap hp A.fan.2.2 s i)
  have : Nonempty Y := Nonempty.map t
    (inferInstanceAs (Nonempty (PrimeSpectrum (chartRing k z))))
  have : AlgebraicGeometry.IsIntegral Y := isIntegral_of_isOpenImmersion u
  have : IsDominant u := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace u
    u.isOpenEmbedding.isOpenMap⟩
  have : IsDominant f := ⟨(surjectiveLift hp s ha hm f hf).denseRange⟩
  obtain ⟨he,E,hE,⟨β⟩⟩ := idealPullDivisor (idealSheaf k m) (modification k m).hom
    (Blowup.exceptional.1 _ _) f q hf
  have hEq := identifyEquations sub hp s ha hm D hd E he hE
  obtain ⟨α⟩ := associatedPull u D
  obtain ⟨γ⟩ := principalShift (pullbackCartier u D)
    (Units.map (functionFieldPullback u).toMonoidHom (rationalUnit A c)⁻¹)
  exact comparison hp s ha hm _ f hf
    ⟨α ≪≫ γ ≪≫ eqToIso (congrArg associatedModule hEq.symm) ≪≫ β.symm⟩

end Divisors

theorem bundle : SupportSpec.bundle.{u} := by
  intro k N _ _ Δ Θ A B p sub hp h H
  have := A.integral
  obtain ⟨D,fr,hd⟩ := frames A sub H
  refine ⟨_,fr,?_⟩
  suffices cmp : ∀ σ (s : σ ∈ Θ), ∃ (r : ℕ) (a : Fin r → Character N) (c : Character N)
        (m : Fin r → chartMonoid σ), Presents Δ σ h a ∧
        (∀ i, (m i).val = a i + c) ∧ Comparison A B p
          ⟨associatedModule D,associatedLine _ D⟩ σ s m from
    ⟨relativeFromComparison _ cmp,cmp⟩
  intro σ s
  obtain ⟨r,a,ha⟩ := H σ s
  obtain ⟨c,m,hm⟩ := commonShift B.fan.1 (B.fan.2.1.2.1 σ s) a
  exact ⟨r,a,c,m,ha,hm,compareSupport sub hp s ha hm D hd⟩

end GeoVolumeTwo.SupportBundle
