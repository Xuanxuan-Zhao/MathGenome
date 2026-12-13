import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PolytopeProj
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Veronese
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricCartier
import Mathlib.Order.WellQuasiOrder
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricCharts

noncomputable section
namespace GeoVolumeTwo.PolytopeProj
open Toric Polytope ConeDual
universe u
variable {N : Type u} [AddCommGroup N] (P : Poly N)

lemma minimizing (x : RealSpace N) : ∃ v : Vertex P, x ∈ normal P v := by
  obtain ⟨v,hv,h⟩ := P.vertices.exists_min_image (fun m => extendCharacter N m x) P.inhabited
  exact ⟨⟨v,hv⟩,fun w => h _ w.property⟩

lemma rational (v : Vertex P) : RationalPolyhedral (normal P v) := by
  classical
  have ht : Generated (toReal N) Set.univ := by
    obtain ⟨hf,hr⟩ := P.lattice
    let b := Module.Free.chooseBasis ℤ N
    apply generatedTop _ b
    intro x
    have he (i) : toReal N (b i) = (b.baseChange ℝ) i := by rw [Module.Basis.baseChange_apply]; rfl
    exact ⟨_,by simp_rw [he]; exact (b.baseChange ℝ).sum_repr x⟩
  have aux (s : Finset (Vertex P)) : Generated (toReal N)
      {x | ∀ w ∈ s, extendCharacter N v.val x ≤ extendCharacter N w.val x} := by
    induction s using Finset.induction_on with
    | empty => simpa using ht
    | @insert a s _ ih =>
      have h := ih.clip (extendCharacter N (a.val - v.val))
        (fun y => (a.val - v.val) y) (fun y => pairing_lattice _ y)
      simpa [map_sub,sub_nonneg,Set.ofPred_and,Set.inter_comm,and_comm] using h
  have h : Generated (toReal N) (normal P v) := by
    simpa [normal] using aux Finset.univ
  exact h

lemma pointed (v : Vertex P) : StronglyConvex (normal P v) := by
  intro x hx hn
  have h (w : Vertex P) : extendCharacter N v.val x = extendCharacter N w.val x :=
    le_antisymm (hx w) (by simpa using hn w)
  exact P.full x fun a ha b hb => (h ⟨a,ha⟩).symm.trans (h ⟨b,hb⟩)

lemma diffMem (v w : Vertex P) : w.val - v.val ∈ chartMonoid (normal P v) := by
  intro x hx
  simpa [pairing,sub_nonneg] using (show 0 ≤ extendCharacter N w.val x -
    extendCharacter N v.val x from sub_nonneg.mpr (hx w))

lemma diffZero (v w : Vertex P) (x : RealSpace N) (hx : x ∈ normal P v) :
    extendCharacter N (w.val - v.val) x = 0 ↔ x ∈ normal P v ∩ normal P w := by
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  exact ⟨fun he => ⟨hx,fun a => he.le.trans (hx a)⟩,fun h => le_antisymm (h.2 v) (hx w)⟩

theorem overlaps : Polytope.overlaps.{u} := by
  intro N _ P k _ v w
  exact ⟨⟨_,diffMem P v w⟩,rfl,ToricCharts.exposed k (rational P v)
    Set.inter_subset_left _ (diffZero P v w)⟩

lemma normalFaceInter (v w : Vertex P) :
    FaceOf (normal P v ∩ normal P w) (normal P v) := by
  refine ⟨_,diffMem P v w,Set.ext fun x => ?_⟩
  exact ⟨fun h => ⟨h.1,(diffZero P v w x h.1).mpr h⟩,
    fun h => (diffZero P v w x h.1).mp h.2⟩

lemma localCriterion (m : Character N) (n : ℕ) :
    (m,n) ∈ cone P ↔ ∀ w : Vertex P, m - n • w.val ∈ chartMonoid (normal P w) := by
  constructor
  · intro h w x hx
    change 0 ≤ extendCharacter N (m - n • w.val) x
    rw [map_sub,map_nsmul,LinearMap.sub_apply,LinearMap.smul_apply,nsmul_eq_mul,sub_nonneg]
    exact h x _ hx
  intro h x r hr
  obtain ⟨w,hw⟩ := minimizing P x
  have hh : 0 ≤ extendCharacter N (m - n • w.val) x := h w x hw
  rw [map_sub,map_nsmul,LinearMap.sub_apply,LinearMap.smul_apply,nsmul_eq_mul,sub_nonneg] at hh
  exact (mul_le_mul_of_nonneg_left (hr w) (Nat.cast_nonneg n)).trans hh

theorem tangent : Polytope.tangent.{u} := by
  intro N _ P v m
  constructor
  · intro hm
    have shift (w : Vertex P) : ∃ n : ℕ, m + n • (v.val - w.val) ∈ chartMonoid (normal P w) :=
      Gordan.shift (rational P w) (diffMem P w v) m fun x hx he =>
        hm x ((diffZero P w v x hx).mp he).2
    choose n hn using shift
    let d := Finset.univ.sup n
    refine ⟨d,(localCriterion P _ _).mpr fun w => ?_⟩
    have h : n w ≤ d := Finset.le_sup (f := n) (Finset.mem_univ w)
    have t := (chartMonoid (normal P w)).add_mem (hn w)
      ((chartMonoid (normal P w)).nsmul_mem (diffMem P w v) (d - n w))
    rw [add_assoc,← add_smul,Nat.add_sub_of_le h,smul_sub,← add_sub_assoc] at t
    exact t
  rintro ⟨n,hn⟩
  simpa using (localCriterion P _ _).mp hn v

variable {σ τ ρ : Set (RealSpace N)}

lemma finiteFaces (hs : RationalPolyhedral σ) : {τ | FaceOf τ σ}.Finite := by
  classical
  obtain ⟨r,w,rfl⟩ := hs
  let v := toReal N ∘ w
  let C := Comb v
  have hc := combCone v
  have sub {A B : Set (RealSpace N)} (ha : FaceOf A C) (hb : FaceOf B C)
      (he : v ⁻¹' A = v ⁻¹' B) : A ⊆ B := by
    have hd := (genPrimal (faceGen (show RationalPolyhedral C from ⟨r,w,rfl⟩) hb)).closed
    intro x hx
    suffices h : x ∈ C ∧ (x ∈ A → x ∈ B) from h.2 hx
    refine combInd (v := v) (p := fun y => y ∈ C ∧ (y ∈ A → y ∈ B))
      ⟨hc.zero,fun _ => hd.zero⟩ ?_ ?_ ?_ (faceSub ha hx)
    · rintro a b ⟨a₁,a₂⟩ ⟨b₁,b₂⟩
      exact ⟨hc.add a₁ b₁,fun h => hd.add (a₂ (faceAdd ha a₁ b₁ h))
        (b₂ (faceAdd ha b₁ a₁ (add_comm a b ▸ h)))⟩
    · rintro t a ht ⟨a₁,a₂⟩
      refine ⟨hc.scale ht a₁,fun h => ?_⟩
      rcases ht.eq_or_lt with h0|hp
      · simpa [← h0] using hd.zero
      apply hd.scale ht
      apply a₂
      have hm := (genPrimal (faceGen (show RationalPolyhedral C from ⟨r,w,rfl⟩) ha)).closed
      simpa [inv_smul_smul₀ hp.ne'] using hm.scale (inv_nonneg.mpr ht) h
    · exact fun i => ⟨combMem v i,fun h => (Set.ext_iff.mp he i).mp h⟩
  apply Set.Finite.of_finite_image (f := fun A => v ⁻¹' A) (Set.toFinite _)
  exact fun _ ha _ hb e => Set.Subset.antisymm (sub ha hb e) (sub hb ha e.symm)

lemma restrictFace (i : τ ⊆ σ) (h : FaceOf ρ σ) : FaceOf (τ ∩ ρ) τ := by
  obtain ⟨f,hf,rfl⟩ := h
  exact ⟨f,fun x hx => hf x (i hx),Set.ext fun _ =>
    ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,i h.1,h.2⟩⟩⟩

lemma transFace (hl : IsLattice N) (hs : RationalPolyhedral σ)
    (ht : FaceOf τ σ) (hr : FaceOf ρ τ) : FaceOf ρ σ := by
  obtain ⟨ht',e,he,ez,ep⟩ := expose hl hs ht
  obtain ⟨_,m,hm,mz,mp⟩ := expose hl ht' hr
  obtain ⟨n,hn⟩ := Gordan.shift hs he m (fun x hx h =>
    hm x (by_contra fun ht => (ep x ⟨hx,ht⟩).ne' h))
  let f := m + n • e
  refine ⟨extendCharacter N (f + e),(chartMonoid σ).add_mem hn he,Set.ext fun x => ?_⟩
  change x ∈ ρ ↔ x ∈ σ ∧ extendCharacter N (m + n • e + e) x = 0
  rw [map_add,map_add,map_nsmul,LinearMap.add_apply,LinearMap.add_apply,
    LinearMap.smul_apply,nsmul_eq_mul]
  constructor
  · intro hx
    exact ⟨faceSub ht (faceSub hr hx),by simp [ez x (faceSub hr hx),mz x hx]⟩
  rintro ⟨hx,h⟩
  have a : 0 ≤ extendCharacter N (m + n • e) x := hn x hx
  rw [map_add,map_nsmul,LinearMap.add_apply,LinearMap.smul_apply,nsmul_eq_mul] at a
  have b : x ∈ τ := by_contra fun h' => by linarith [ep x ⟨hx,h'⟩]
  rw [ez x b,mul_zero,add_zero,add_zero] at h
  exact by_contra fun h' => (mp x ⟨b,h'⟩).ne' h

lemma interFace (v w : Vertex P) (ht : FaceOf τ (normal P v)) (hr : FaceOf ρ (normal P w)) :
    FaceOf (τ ∩ ρ) τ := by
  have a := restrictFace (faceSub ht) (normalFaceInter P v w)
  have b := restrictFace (show τ ∩ (normal P v ∩ normal P w) ⊆ normal P w from
    fun _ h => h.2.2) hr
  have e := transFace P.lattice (faceGen (rational P v) ht) a b
  rw [show τ ∩ (normal P v ∩ normal P w) ∩ ρ = τ ∩ ρ from
    Set.ext fun _ => ⟨fun h => ⟨h.1.1,h.2⟩, fun h =>
      ⟨⟨h.1,faceSub ht h.1,faceSub hr h.2⟩,h.2⟩⟩] at e
  exact e

theorem fanTheorem : Polytope.fanTheorem.{u} := by
  intro N _ P
  refine ⟨⟨P.lattice,⟨?_,?_,?_,?_⟩,?_⟩,Set.eq_univ_of_forall fun x => ?_⟩
  · have h := Set.finite_iUnion (fun v : Vertex P => finiteFaces (rational P v))
    exact h.subset fun _ ⟨v,hv⟩ => Set.mem_iUnion.mpr ⟨v,hv⟩
  · rintro σ ⟨v,hv⟩
    exact ⟨faceGen (rational P v) hv,fun x hx hn => pointed P v x (faceSub hv hx) (faceSub hv hn)⟩
  · rintro σ ⟨v,hv⟩ τ ht
    exact ⟨v,transFace P.lattice (rational P v) hv ht⟩
  · rintro σ ⟨v,hv⟩ τ ⟨w,hw⟩
    exact ⟨interFace P v w hv hw,by rw [Set.inter_comm]; exact interFace P w v hw hv⟩
  · obtain ⟨v,hv⟩ := minimizing P 0
    obtain ⟨m,hm,he⟩ := positiveModLines P.lattice (rational P v)
    refine ⟨v,_,hm,Set.ext fun x => ⟨?_,fun h => pointed P v x h.1 (he x h.1 h.2)⟩⟩
    rintro (rfl : x = 0)
    exact ⟨hv,map_zero _⟩
  · obtain ⟨v,hv⟩ := minimizing P x
    exact ⟨_,⟨v,selfFace _⟩,hv⟩

/-- A vertex simultaneously attaining equality in every tight inequality. -/
lemma tightVertex (m : Character N) (n : ℕ) (hp : 0 < n) (h : (m,n) ∈ cone P) :
    ∃ v : Vertex P, ∀ w : Vertex P, ∀ x ∈ normal P w,
      extendCharacter N (m - n • w.val) x = 0 →
        0 ≤ extendCharacter N (w.val - v.val) x := by
  classical
  by_contra! bad
  choose w x hx he hn using bad
  have eq (i) : extendCharacter N m (x i) = (n : ℝ) * extendCharacter N (w i).val (x i) := by
    simpa [sub_eq_zero,nsmul_eq_mul] using he i
  have strict (i) : extendCharacter N (w i).val (x i) < extendCharacter N i.val (x i) := by
    simpa [sub_neg] using hn i
  let r := ∑ i, extendCharacter N (w i).val (x i)
  obtain ⟨v,hv⟩ := minimizing P (∑ i, x i)
  have hl : r < extendCharacter N v.val (∑ i, x i) := by
    rw [map_sum]
    exact Finset.sum_lt_sum (fun i _ => hx i v) ⟨v,Finset.mem_univ _,strict v⟩
  have hu : (n : ℝ) * extendCharacter N v.val (∑ i, x i) ≤ extendCharacter N m (∑ i, x i) :=
    h _ _ hv
  rw [map_sum (extendCharacter N m)] at hu
  simp_rw [eq,← Finset.mul_sum] at hu
  exact (not_lt_of_ge hu) (mul_lt_mul_of_pos_left hl (by exact_mod_cast hp))

lemma powerDiv (a : cone P) (ha : 0 < degree P a) :
    ∃ (v : Vertex P) (b : cone P) (d : ℕ), 0 < d ∧ d • a = liftVertex P v + b := by
  classical
  let m := a.val.1
  let n := a.val.2
  have hn : 0 < n := ha
  have h : (m,n) ∈ cone P := a.property
  obtain ⟨v,hv⟩ := tightVertex P m n hn h
  have shift (w : Vertex P) : ∃ d : ℕ, w.val - v.val + d • (m - n • w.val) ∈
      chartMonoid (normal P w) :=
    Gordan.shift (rational P w) ((localCriterion P m n).mp h w) _ (hv w)
  choose d hd using shift
  let D := Finset.univ.sup d + 1
  have hD : 0 < D := Nat.succ_pos _
  have hDn : 1 ≤ D * n := Nat.mul_pos hD hn
  have hb : (D • m - v.val, D * n - 1) ∈ cone P := by
    apply (localCriterion P _ _).mpr
    intro w
    have hle : d w ≤ D := (Finset.le_sup (f := d) (Finset.mem_univ w)).trans (Nat.le_succ _)
    have t := (chartMonoid (normal P w)).add_mem (hd w)
      ((chartMonoid (normal P w)).nsmul_mem ((localCriterion P m n).mp h w) (D - d w))
    rw [add_assoc,← add_smul,Nat.add_sub_of_le hle,smul_sub,← mul_smul] at t
    rw [← Nat.sub_add_cancel hDn,add_smul (D * n - 1) 1,one_smul] at t
    convert t using 1
    abel
  refine ⟨v,⟨_,hb⟩,D,hD,Subtype.ext (Prod.ext ?_ ?_)⟩
  · change D • m = v.val + (D • m - v.val)
    abel
  · change D • n = 1 + (D * n - 1)
    rw [smul_eq_mul,Nat.add_sub_of_le hDn]

open AlgebraicGeometry AddMonoidAlgebra

theorem cover : Polytope.cover.{u} := by
  intro N _ P k _
  let I := {a : cone P // 0 < degree P a} × k
  let f : I → RingP P k := fun i => single i.1.val i.2
  have gen : Algebra.adjoin (gr P k 0) (Set.range f) = ⊤ := by
    apply top_unique
    intro p htop
    clear htop
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | single a c =>
      rcases Nat.eq_zero_or_pos (degree P a) with h|h
      · have hm : single a c ∈ gr P k 0 := by
          rw [← h]
          exact single_mem_gradeBy (degree P) a c
        exact (Algebra.adjoin (gr P k 0) (Set.range f)).algebraMap_mem ⟨_,hm⟩
      exact Algebra.subset_adjoin ⟨(⟨a,h⟩,c),rfl⟩
  apply top_unique
  rw [← Proj.iSup_basicOpen_eq_top' (gr P k) f
    (fun i => ⟨_,single_mem_gradeBy (degree P) i.1.val i.2⟩) gen]
  apply iSup_le
  rintro ⟨⟨a,ha⟩,c⟩
  obtain ⟨v,b,d,hd,e⟩ := powerDiv P a ha
  refine le_trans ?_ (le_iSup (fun v => Proj.basicOpen (gr P k) (z P k v)) v)
  rw [← Proj.basicOpen_pow _ _ d hd]
  apply Proj.basicOpen_mono
  refine ⟨single b (c ^ d),?_⟩
  change single a c ^ d = single (liftVertex P v) (1:k) * _
  rw [single_pow,e,single_mul_single,one_mul]

open HomogeneousLocalization
variable (k : Type u) [Field k] (v : Vertex P)

def translate : cone P →+ chartMonoid (normal P v) where
  toFun a := ⟨a.val.1 - a.val.2 • v.val,
    (localCriterion P _ _).mp a.property v⟩
  map_zero' := Subtype.ext (by change (0 : Character N) - (0 : ℕ) • v.val = 0; simp)
  map_add' a b := Subtype.ext (by
    change a.val.1 + b.val.1 - (a.val.2 + b.val.2) • v.val =
      (a.val.1 - a.val.2 • v.val) + (b.val.1 - b.val.2 • v.val)
    rw [add_smul]
    abel)

def dehom : RingP P k →+* chartRing k (normal P v) :=
  mapDomainRingHom k (translate P v)

lemma dehom_z : dehom P k v (z P k v) = 1 := by
  change mapDomain (translate P v) (single (liftVertex P v) (1:k)) = 1
  rw [mapDomain_single,show translate P v (liftVertex P v) = 0 from
    Subtype.ext (by change v.val - (1 : ℕ) • v.val = 0; simp)]
  rfl

lemma dehom_unit (s : Submonoid.powers (z P k v)) : IsUnit (dehom P k v s.val) := by
  obtain ⟨_,n,rfl⟩ := s
  simp [dehom_z]

def chartMap : localRing P k v →+* chartRing k (normal P v) :=
  (IsLocalization.lift (S := Localization.Away (z P k v)) (dehom_unit P k v)).comp
    (algebraMap _ _)

lemma chartMap_mk (n : ℕ) (x : RingP P k) (h : x ∈ gr P k (n • (1 : ℕ))) :
    chartMap P k v (Away.mk (gr P k) (hz P k v) n x h) = dehom P k v x := by
  unfold chartMap
  rw [RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,Away.val_mk,
    Localization.mk_eq_mk',IsLocalization.lift_mk'_spec]
  simp [dehom_z]

lemma chartInjective : Function.Injective (chartMap P k v) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n,y,hy,rfl⟩ := Away.mk_surjective (gr P k) (hz P k v) x
  rw [chartMap_mk] at hx
  have hi : Set.InjOn (translate P v) ((degree P) ⁻¹' {n • (1 : ℕ)}) := by
    intro a ha b hb he
    have hd : a.val.2 = b.val.2 := Eq.trans (show degree P a = _ from ha)
      (show degree P b = _ from hb).symm
    have e : a.val.1 - a.val.2 • v.val = b.val.1 - b.val.2 • v.val :=
      congrArg Subtype.val he
    rw [hd] at e
    exact Subtype.ext (Prod.ext (by simpa using e) hd)
  have he : y = 0 := by
    apply AddMonoidAlgebra.coeff_injective
    apply Finsupp.mapDomain_injOn _ hi hy (by simp)
    change (dehom P k v y).coeff = (dehom P k v 0).coeff
    rw [hx,map_zero]
  subst y
  apply val_injective
  simp [Localization.mk_zero]

lemma chartSurjective : Function.Surjective (chartMap P k v) := by
  intro p
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | single m c =>
    obtain ⟨n,hn⟩ := (tangent P v m.val).mp m.property
    let a : cone P := ⟨_,hn⟩
    have ha : single a c ∈ gr P k (n • (1 : ℕ)) := by
      rw [smul_eq_mul,mul_one]
      exact single_mem_gradeBy (degree P) a c
    refine ⟨Away.mk (gr P k) (hz P k v) n (single a c) ha,?_⟩
    rw [chartMap_mk]
    change mapDomain (translate P v) (single a c) = _
    rw [mapDomain_single,show translate P v a = m from Subtype.ext (add_sub_cancel_right _ _)]

def chartEquiv : localRing P k v ≃+* chartRing k (normal P v) :=
  RingEquiv.ofBijective (chartMap P k v) ⟨chartInjective P k v,chartSurjective P k v⟩

lemma compatible : CompatibleChart P k v (chartEquiv P k v) := by
  intro a c
  refine ⟨translate P v a,rfl,?_⟩
  change chartMap P k v _ = _
  rw [chartMap_mk]
  change mapDomain (translate P v) (single a c) = _
  rw [mapDomain_single]

theorem charts : Polytope.charts.{u} :=
  fun P k _ v => ⟨_,compatible P k v⟩

open CategoryTheory
variable (w : Vertex P)

def vertexIso : chartSpec k (normal P v) ≅ Spec (CommRingCat.of (localRing P k v)) :=
  Scheme.Spec.mapIso (chartEquiv P k v).toCommRingCatIso.op

def vertexMap : chartSpec k (normal P v) ⟶ Proj (gr P k) :=
  (vertexIso P k v).hom ≫ Proj.awayι _ _ (hz P k v) Nat.one_pos

instance : IsOpenImmersion (vertexMap P k v) := by unfold vertexMap; infer_instance

lemma vertexRange : (vertexMap P k v).opensRange = Proj.basicOpen (gr P k) (z P k v) := by
  unfold vertexMap
  rw [Scheme.Hom.opensRange_comp_of_isIso,Proj.opensRange_awayι]

def evalFace (i : σ ⊆ normal P v) : RingP P k →+* chartRing k σ :=
  (restrictRing k i).toRingHom.comp (dehom P k v)

lemma evalSingle (i : σ ⊆ normal P v) (a : cone P) (c : k) :
    evalFace P k v i (single a c) =
      single (⟨a.val.1 - a.val.2 • v.val,
        fun x hx => (translate P v a).property x (i hx)⟩ : chartMonoid σ) c := by
  simp only [evalFace,restrictRing,dehom,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,mapDomainAlgHom_apply,mapDomainRingHom_apply,mapDomain_single]
  rfl

lemma evalChange (i : σ ⊆ normal P v) (j : σ ⊆ normal P w) (n : ℕ)
    (y : RingP P k) (hy : y ∈ gr P k (n • (1 : ℕ))) :
    evalFace P k v i y = evalFace P k w j y * evalFace P k v i (z P k w) ^ n := by
  rw [smul_eq_mul,mul_one] at hy
  have h : y = ∑ a ∈ y.coeff.support, single a (y.coeff a) := (sum_coeff_single y).symm
  conv => lhs; rw [h,map_sum]
  conv => rhs; lhs; rw [h,map_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have hd : a.val.2 = n := hy a ha
  subst n
  unfold z
  rw [evalSingle,evalSingle,evalSingle,single_pow,one_pow,single_mul_single,mul_one]
  congr 1
  apply Subtype.ext
  change a.val.1 - a.val.2 • v.val =
    a.val.1 - a.val.2 • w.val + a.val.2 • (w.val - (1 : ℕ) • v.val)
  rw [one_smul,smul_sub]
  abel

lemma evalUnit (i : σ ⊆ normal P v) (j : σ ⊆ normal P w) :
    IsUnit (evalFace P k v i (z P k v * z P k w)) := by
  have h (u : Vertex P) (l : σ ⊆ normal P u) : evalFace P k u l (z P k u) = 1 := by
    rw [evalFace,RingHom.comp_apply,dehom_z,map_one]
  have e := evalChange P k v w i j 1 (z P k v) (by simpa using hz P k v)
  rw [h,pow_one] at e
  rw [map_mul,h,one_mul]
  exact isUnit_iff_exists_inv.mpr ⟨_,(mul_comm _ _).trans e.symm⟩

lemma agree (i : σ ⊆ normal P v) (j : σ ⊆ normal P w) :
    faceMap k i ≫ vertexMap P k v = faceMap k j ≫ vertexMap P k w := by
  let x := z P k v * z P k w
  let F := evalFace P k v i
  have hu (s : Submonoid.powers x) : IsUnit (F s.val) := by
    obtain ⟨_,n,rfl⟩ := s
    change IsUnit (F (x ^ n))
    rw [map_pow]
    exact (evalUnit P k v w i j).pow n
  let G : Away (gr P k) x →+* chartRing k σ :=
    (IsLocalization.lift (S := Localization.Away x) hu).comp (algebraMap _ _)
  have fac (a b : Vertex P) (l : σ ⊆ normal P a) (e : x = z P k a * z P k b) :
      faceMap k l ≫ vertexMap P k a = Spec.map (CommRingCat.ofHom G) ≫
        Proj.awayι (gr P k) x (e ▸ SetLike.mul_mem_graded (hz P k a) (hz P k b))
          (show 0 < 1 + 1 by decide) := by
    rw [← Proj.SpecMap_awayMap_awayι (gr P k) (hz P k a) Nat.one_pos (hz P k b) e]
    unfold vertexMap faceMap
    rw [← Category.assoc,← Category.assoc]
    apply congrArg (· ≫ _)
    change _ ≫ Spec.map (CommRingCat.ofHom (chartEquiv P k a).toRingHom) = _
    rw [← Spec.map_comp,← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    obtain ⟨n,y,hy,rfl⟩ := Away.mk_surjective _ (hz P k a) t
    change (restrictRing k l).toRingHom (chartMap P k a _) =
      G (awayMap (gr P k) (hz P k b) e _)
    rw [chartMap_mk,awayMap_mk]
    unfold G
    rw [RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,Away.val_mk,
      Localization.mk_eq_mk',eq_comm,IsLocalization.lift_mk'_spec]
    change F (y * z P k b ^ n) = F (x ^ n) * evalFace P k a l y
    rw [e,map_mul,map_pow,map_pow,map_mul,mul_pow]
    unfold F
    rw [evalChange P k v a i l n y hy]
    ac_rfl
  exact (fac v w i rfl).trans (fac w v j (mul_comm _ _)).symm

abbrev leftFace : chartSpec k (normal P v ∩ normal P w) ⟶ chartSpec k (normal P v) :=
  faceMap k Set.inter_subset_left
abbrev rightFace : chartSpec k (normal P v ∩ normal P w) ⟶ chartSpec k (normal P w) :=
  faceMap k Set.inter_subset_right

instance leftOpen : IsOpenImmersion (leftFace P k v w) :=
  (ToricCharts.exposed k (rational P v) Set.inter_subset_left ⟨_,diffMem P v w⟩
    (diffZero P v w)).1

lemma vertexPreimage : (vertexMap P k v ⁻¹ᵁ (vertexMap P k w).opensRange).carrier =
    Set.range (leftFace P k v w) := by
  rw [vertexRange,vertexMap,Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ (hz P k v) Nat.one_pos (hz P k w) Nat.one_pos,
    show Set.range (leftFace P k v w) = _ from
      (ToricCharts.exposed k (rational P v) Set.inter_subset_left ⟨_,diffMem P v w⟩
        (diffZero P v w)).2]
  change (PrimeSpectrum.basicOpen (chartMap P k v
    (Away.isLocalizationElem (hz P k v) (hz P k w)))).carrier = _
  unfold Away.isLocalizationElem
  rw [chartMap_mk,pow_one]
  change (PrimeSpectrum.basicOpen (mapDomain (translate P v)
    (single (liftVertex P w) (1:k)))).carrier = _
  rw [mapDomain_single,show translate P v (liftVertex P w) = ⟨_,diffMem P v w⟩ from
    Subtype.ext (by change w.val - (1 : ℕ) • v.val = _; rw [one_smul])]
  rfl

open CategoryTheory.Limits

structure VertexAtlas (X : Scheme.{u}) where
  j : ∀ v : Vertex P, chartSpec k (normal P v) ⟶ X
  immersion : ∀ v, IsOpenImmersion (j v)
  covers : ∀ x : X, ∃ v, x ∈ Set.range (j v)
  compat : ∀ v w, leftFace P k v w ≫ j v = rightFace P k v w ≫ j w
  meet : ∀ v w, ∀ x, j v x ∈ Set.range (j w) → x ∈ Set.range (leftFace P k v w)

attribute [local instance] VertexAtlas.immersion

def projAtlas : VertexAtlas P k (Proj (gr P k)) where
  j := vertexMap P k
  immersion _ := inferInstance
  covers x := by
    have h : x ∈ ⨆ v : Vertex P, Proj.basicOpen (gr P k) (z P k v) := by
      rw [cover P k]; trivial
    obtain ⟨v,hv⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    exact ⟨v,show x ∈ (vertexMap P k v).opensRange by rwa [vertexRange]⟩
  compat v w := agree P k v w _ _
  meet v w x h := by rwa [← vertexPreimage]

lemma normalMem : normal P v ∈ fan P := ⟨v,selfFace _⟩

def modelAtlas (A : Model k (fan P)) : VertexAtlas P k A.X.left where
  j v := A.j _ (normalMem P v)
  immersion v := A.immersion _ _
  covers x := by
    obtain ⟨σ,h,y,rfl⟩ := A.covers x
    obtain ⟨v,hv⟩ := h
    exact ⟨v,faceMap k (faceSub hv) y,by
      rw [← Scheme.Hom.comp_apply,A.restrict _ _ _ ⟨v,hv⟩]⟩
  compat v w := by
    have h := ToricCharts.common A.fan (normalMem P v) (normalMem P w)
    exact (A.restrict _ (normalMem P v) _ h _).trans (A.restrict _ (normalMem P w) _ h _).symm
  meet v w x hx := by
    have h := ToricCharts.common A.fan (normalMem P v) (normalMem P w)
    have he : A.j _ (normalMem P v) x ∈ Set.range (A.j _ h) := by
      rw [← A.overlap _ (normalMem P v) _ (normalMem P w)]
      exact ⟨⟨x,rfl⟩,hx⟩
    obtain ⟨y,hy⟩ := he
    have := A.immersion _ (normalMem P v)
    exact ⟨y,(A.j _ (normalMem P v)).isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, leftFace,A.restrict _ _ _ h]; exact hy)⟩

namespace VertexAtlas
variable {P k} {X Y : Scheme.{u}} (A : VertexAtlas P k X) (B : VertexAtlas P k Y)

def opens : X.OpenCover where
  I₀ := Vertex P
  X v := chartSpec k (normal P v)
  f := A.j
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨A.covers,A.immersion⟩

set_option backward.isDefEq.respectTransparency false in
lemma glue : ∃ f : X ⟶ Y, ∀ v, A.j v ≫ f = B.j v := by
  have h (v w : Vertex P) : pullback.fst (A.j v) (A.j w) ≫ B.j v =
      pullback.snd (A.j v) (A.j w) ≫ B.j w := by
    let a := pullback.fst (A.j v) (A.j w)
    let b := pullback.snd (A.j v) (A.j w)
    have e : Set.range a ⊆ Set.range (leftFace P k v w) := by
      rintro _ ⟨x,rfl⟩
      apply A.meet
      exact ⟨b x,by rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply]; unfold b a; rw [pullback.condition]⟩
    let d := IsOpenImmersion.lift (leftFace P k v w) a e
    have hd : d ≫ leftFace P k v w = a := IsOpenImmersion.lift_fac _ _ _
    have hd' : d ≫ rightFace P k v w = b := by
      apply (cancel_mono (A.j w)).mp
      rw [Category.assoc,← A.compat,← Category.assoc,hd]
      exact pullback.condition
    change a ≫ _ = b ≫ _
    rw [← hd,← hd',Category.assoc,Category.assoc,B.compat]
  exact ⟨A.opens.glueMorphisms B.j h,fun v => A.opens.ι_glueMorphisms B.j h v⟩

lemma identify : ∃ i : X ≅ Y, ∀ v, A.j v ≫ i.hom = B.j v := by
  obtain ⟨f,hf⟩ := A.glue B
  obtain ⟨g,hg⟩ := B.glue A
  refine ⟨⟨f,g,?_,?_⟩,hf⟩
  · apply A.opens.hom_ext
    intro v
    change A.j v ≫ f ≫ g = A.j v ≫ 𝟙 _
    rw [← Category.assoc,hf v,hg v,Category.comp_id]
  · apply B.opens.hom_ext
    intro v
    change B.j v ≫ g ≫ f = B.j v ≫ 𝟙 _
    rw [← Category.assoc,hg v,hf v,Category.comp_id]
end VertexAtlas

lemma degreeZero (a : cone P) (h : degree P a = 0) : a = 0 := by
  have hl (x : RealSpace N) : 0 ≤ extendCharacter N a.val.1 x := by
    obtain ⟨v,hv⟩ := minimizing P x
    have e := a.property x _ hv
    change a.val.2 = 0 at h
    simpa [h] using e
  refine Subtype.ext (Prod.ext ?_ h)
  change a.val.1 = (0 : Character N)
  ext y
  have e : extendCharacter N a.val.1 (toReal N y) = 0 :=
    le_antisymm (by simpa using hl (-toReal N y)) (hl _)
  change pairing _ _ = 0 at e
  simpa using e

def baseMap : k →+* gr P k 0 where
  toFun c := ⟨algebraMap k (RingP P k) c,single_mem_gradeBy (degree P) 0 c⟩
  map_zero' := Subtype.ext (map_zero (algebraMap k (RingP P k)))
  map_one' := Subtype.ext (map_one (algebraMap k (RingP P k)))
  map_add' a b := Subtype.ext (map_add (algebraMap k (RingP P k)) a b)
  map_mul' a b := Subtype.ext (map_mul (algebraMap k (RingP P k)) a b)

lemma baseBijective : Function.Bijective (baseMap P k) := by
  classical
  constructor
  · intro a b h
    have e : single (0 : cone P) a = single 0 b := congrArg Subtype.val h
    simpa using congrArg (fun f : RingP P k => f.coeff 0) e
  intro x
  refine ⟨x.val.coeff 0,Subtype.ext ?_⟩
  change single (0 : cone P) (x.val.coeff 0) = x.val
  ext a
  by_cases h : a = 0
  · simp [h]
  have ht : a ∉ x.val.coeff.support := fun ha => h (degreeZero P a (x.property a ha))
  simp [h,Finsupp.notMem_support_iff.mp ht]

def baseIso := RingEquiv.ofBijective (baseMap P k) (baseBijective P k)

lemma vertexBase : vertexMap P k v ≫ Proj.toSpecZero (gr P k) ≫
    Spec.map (CommRingCat.ofHom (baseIso P k).toRingHom) = (chartOver k (normal P v)).hom := by
  unfold vertexMap
  rw [Category.assoc,Proj.awayι_toSpecZero_assoc]
  change Spec.map (CommRingCat.ofHom (chartEquiv P k v).toRingHom) ≫ _ = Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change chartMap P k v (fromZeroRingHom (gr P k) _ (baseMap P k c)) =
    single (0 : chartMonoid (normal P v)) c
  have h : single (0 : cone P) c ∈ gr P k (0 • (1 : ℕ)) := by
    rw [zero_smul]; exact single_mem_gradeBy (degree P) 0 c
  have e : fromZeroRingHom (gr P k) (.powers (z P k v)) (baseMap P k c) =
      Away.mk (gr P k) (hz P k v) 0 (single 0 c) h := by
    apply val_injective
    rw [Away.val_mk]
    change Localization.mk (single 0 c) (1 : Submonoid.powers (z P k v)) = _
    simp; rfl
  rw [e,chartMap_mk]
  change mapDomain (translate P v) (single 0 c) = _
  rw [mapDomain_single,map_zero]

theorem comparison : Polytope.comparison.{u} := by
  intro N _ P k _
  obtain ⟨A⟩ := ToricCharts.construction k (fanTheorem P).1
  obtain ⟨i,hi⟩ := (modelAtlas P k A).identify (projAtlas P k)
  refine ⟨A,i,⟨baseIso P k,fun _ => rfl,?_⟩,fun v =>
    ⟨normalMem P v,chartEquiv P k v,compatible P k v,hi v⟩⟩
  apply (modelAtlas P k A).opens.hom_ext
  intro v
  change (modelAtlas P k A).j v ≫ i.hom ≫ _ = (modelAtlas P k A).j v ≫ A.X.hom
  rw [← Category.assoc,hi v]
  exact (vertexBase P k v).trans (A.over _ (normalMem P v)).symm

open SchemeFoundations.DivisorSpecs
attribute [local instance] Model.integral Model.locNoeth Atlas.immersion

lemma rayData : ∃ a : FanRay (fan P) → ℤ,
    (∀ r, IsLeast (Set.range fun v : Vertex P => v.val r.val) (-a r)) ∧
    ∀ v : Vertex P, MatchesRays a (normal P v) (-v.val) := by
  classical
  have h (r : FanRay (fan P)) : ∃ z, IsLeast (Set.range fun v : Vertex P => v.val r.val) z := by
    obtain ⟨m,hm,he⟩ := P.vertices.exists_min_image (fun v => v r.val) P.inhabited
    exact ⟨_,⟨⟨m,hm⟩,rfl⟩,by rintro _ ⟨w,rfl⟩; exact he _ w.property⟩
  choose z hz using h
  refine ⟨fun r => -z r,fun r => by simpa using hz r,fun v r hr => ?_⟩
  have hx : toReal N r.val ∈ normal P v := hr ⟨1,zero_le_one,(one_smul _ _).symm⟩
  have hv : IsLeast (Set.range fun w : Vertex P => w.val r.val) (v.val r.val) := by
    refine ⟨⟨v,rfl⟩,?_⟩
    rintro _ ⟨w,rfl⟩
    have e : pairing (extendCharacter N v.val) (toReal N r.val) ≤
        pairing (extendCharacter N w.val) (toReal N r.val) := hx w
    simpa using e
  exact congrArg Neg.neg (hv.unique (hz r))

lemma divisor (A : Model k (fan P)) : ∃ C : CartierDiv A.X.left,
    (∀ v : Vertex P, ∃ (h : normal P v ∈ fan P) (f : A.X.left.functionFieldˣ),
      f.val = laurentGerm A (chi k (-v.val)) ∧ HasEquation C ((A.j _ h) ''ᵁ ⊤) f) ∧
    ∀ p, RayCenters A p → RayOrders A p → ∀ D, BoundaryMap A p D →
    ∀ w, ComputesWeil (X := A.X.left) w →
    ∃ a, w C = D a ∧ ∀ r : FanRay (fan P),
      IsLeast (Set.range fun v : Vertex P => v.val r.val) (-a r) := by
  obtain ⟨a,ha,hm⟩ := rayData P
  obtain ⟨p,hp,ho,D,hd,_⟩ := ToricWeil.classes A
  obtain ⟨w,hw,_⟩ := Divisors.comparison A.X.left (ToricCartier.normal A)
  obtain ⟨C,hC⟩ := (ToricCartier.criterion A p hp ho D hd w hw a).mpr (by
    rintro σ ⟨v,hv⟩
    exact ⟨-v.val,fun r hr => hm v r (hr.trans (faceSub hv))⟩)
  have hf := (ToricCartier.frames A p hp ho D hd w hw C a hC).2
  refine ⟨C,fun v => ⟨normalMem P v,hf _ (normalMem P v) _ (hm v)⟩,?_⟩
  intro q hq hq' E he u hu
  refine ⟨a,Subtype.ext ?_,ha⟩
  ext x
  obtain ⟨v,z,hz⟩ := (modelAtlas P k A).covers x
  obtain ⟨f,ef,hf'⟩ := hf _ (normalMem P v) _ (hm v)
  let y : (A.j _ (normalMem P v)) ''ᵁ ⊤ := ⟨x,z,trivial,hz⟩
  exact (hu C _ f hf' y).trans (ef ▸ ToricCartier.orders hq hq' he (normalMem P v) (hm v) y)

/-- Dickson applied to degree and all slacks on integral normal generators. -/
lemma coneWqo : WellQuasiOrdered (fun a b : cone P => ∃ c, b = a + c) := by
  classical
  choose r g hg using (fun v => rational P v)
  let I := Σ v : Vertex P, Fin (r v)
  let slack (a : cone P) (i : I) := (translate P i.1 a).val (g i.1 i.2)
  have nonneg (a : cone P) (i : I) : 0 ≤ slack a i := by
    have hx : toReal N (g i.1 i.2) ∈ normal P i.1 := by
      rw [hg]
      exact combMem (toReal N ∘ g i.1) i.2
    have h := (translate P i.1 a).property _ hx
    simpa [slack] using h
  let code (a : cone P) := (degree P a,fun i : I => (slack a i).toNat)
  intro f
  obtain ⟨l,t,hlt,h⟩ := wellQuasiOrdered_le (code ∘ f)
  refine ⟨l,t,hlt,?_⟩
  let a := f l
  let b := f t
  have hd : a.val.2 ≤ b.val.2 := h.1
  let m := b.val.1 - a.val.1
  let n := b.val.2 - a.val.2
  have hc : (m,n) ∈ cone P := by
    apply (localCriterion P m n).mpr
    intro v
    change extendCharacter N (m - n • v.val) ∈ dualCone (normal P v)
    rw [hg]
    change _ ∈ dualCone (Comb (toReal N ∘ g v))
    rw [dualComb]
    intro i
    change 0 ≤ pairing _ (toReal N (g v i))
    rw [pairing_lattice]
    have ht : (slack a ⟨v,i⟩).toNat ≤ (slack b ⟨v,i⟩).toNat := h.2 ⟨v,i⟩
    have hn := nonneg a ⟨v,i⟩
    have hn' := nonneg b ⟨v,i⟩
    have hs : slack a ⟨v,i⟩ ≤ slack b ⟨v,i⟩ := by omega
    change (a.val.1 - a.val.2 • v.val) (g v i) ≤ (b.val.1 - b.val.2 • v.val) (g v i) at hs
    have e : b.val.2 • v.val = a.val.2 • v.val + n • v.val := by
      rw [← add_smul,Nat.add_sub_of_le hd]
    rw [e] at hs
    simp only [m,LinearMap.sub_apply,LinearMap.add_apply] at hs ⊢
    apply Int.cast_nonneg
    linarith only [hs]
  refine ⟨⟨_,hc⟩,Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact (add_sub_cancel _ _).symm
  · exact (Nat.add_sub_of_le hd).symm

lemma coneFg : AddMonoid.FG (cone P) := by
  let S : Set (cone P) := {a | a ≠ 0 ∧ ∀ b c, a = b + c → b = 0 ∨ c = 0}
  apply AddMonoid.fg_iff.mpr
  refine ⟨S,top_unique ?_,IsAntichain.finite_of_wellQuasiOrdered ?_ (coneWqo P)⟩
  · intro a _
    suffices h : ∀ n, ∀ a : cone P, degree P a = n → a ∈ AddSubmonoid.closure S from h _ _ rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha
      by_cases h : a = 0
      · exact h ▸ zero_mem _
      by_cases hs : a ∈ S
      · exact AddSubmonoid.subset_closure hs
      have h' : ¬ ∀ b c, a = b + c → b = 0 ∨ c = 0 := fun e => hs ⟨h,e⟩
      push Not at h'
      obtain ⟨b,c,rfl,hb,hc⟩ := h'
      have h₁ := mt (degreeZero P b) hb
      have h₂ := mt (degreeZero P c) hc
      rw [map_add] at ha
      exact add_mem (ih _ (show degree P b < n by omega) b rfl)
        (ih _ (show degree P c < n by omega) c rfl)
  · rintro a ha b hb h ⟨c,rfl⟩
    have e := (hb.2 _ _ rfl).resolve_left ha.1
    exact h (by rw [e,add_zero])

lemma finiteType : Algebra.FiniteType (gr P k 0) (RingP P k) := by
  apply RingHom.finiteType_algebraMap.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := baseMap P k)
  change (algebraMap k (RingP P k)).FiniteType
  exact RingHom.finiteType_algebraMap.mpr (AddMonoidAlgebra.finiteType_iff_fg.mpr (coneFg P))

open Specs.GeoVolumeTwo.Veronese (Twist Standard)

lemma projectivity : ClassicallyProjective (Proj.toSpecZero (gr P k)) ∧
    ∃ d : ℕ, 0 < d ∧ Standard (gr P k) d ∧
      ∃ M : LineBundle (Proj (gr P k)), Twist (gr P k) d M ∧
        IsVeryAmple (Proj.toSpecZero (gr P k)) M := by
  obtain ⟨d,hd,hs⟩ := Veronese.generation (gr P k) (finiteType P k)
  obtain ⟨V⟩ := Veronese.existence (gr P k) d hd
  obtain ⟨e,he⟩ := Veronese.comparison (gr P k) d hd V
  obtain ⟨h,M,_,hm,_,hv,_⟩ := Veronese.embedding (gr P k) (finiteType P k) d hd hs V e he
  exact ⟨h,d,hd,hs,M,hm,hv⟩

namespace TwistConstruction
open SchemeFoundations.ProjTwistingLine
open Specs.SchemeFoundations.ProjTwistingLine (ratio restrictModule)
open Specs.SchemeFoundations.ProjTwistingLine renaming restrictRing → resR
open private ratio_self pair_ratios restrictRing_comp restrictRing_mul res_absoluteRatio
  LineCocycle.smul_restrict_frame restrictModule_refl
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
variable {R : Type u} [CommRing R] (A : ℕ → AddSubgroup R) [GradedRing A]
abbrev U (f : A 1) := Proj.basicOpen A f.val
def coeff (f g : A 1) : Γ(Proj A,U A f) :=
  Proj.awayToSection A f.val (ratio A f.property g.property)

lemma self (f : A 1) : coeff A f f = 1 := by
  rw [coeff,ratio_self]
  exact map_one (Proj.awayToSection A f.val).hom

lemma chain (f g h : A 1) {W : (Proj A).Opens} (hf : W ≤ U A f) (hg : W ≤ U A g) :
    resR hf (coeff A f g) * resR hg (coeff A g h) =
    resR hf (coeff A f h) := by
  let V := Proj.basicOpen A (f.val * g.val)
  have i : V ≤ U A f := Proj.basicOpen_mono A _ _ ⟨_,rfl⟩
  have j : V ≤ U A g := Proj.basicOpen_mono A _ _ ⟨_,mul_comm _ _⟩
  have e : W ≤ V := by rw [show V = _ from Proj.basicOpen_mul A f.val g.val]; exact le_inf hf hg
  have a : resR i (coeff A f g) * resR j (coeff A g h) =
      resR i (coeff A f h) := by
    unfold coeff
    rw [res_absoluteRatio A f.property g.property g.property rfl,
      res_absoluteRatio A g.property h.property f.property (mul_comm _ _),
      res_absoluteRatio A f.property h.property g.property rfl,mul_comm]
    exact (map_mul (Proj.awayToSection A (f.val * g.val)).hom _ _).symm.trans
      (congrArg _ (pair_ratios A f.property g.property h.property))
  have b := congrArg (resR e) a
  rwa [restrictRing_mul,restrictRing_comp,restrictRing_comp,restrictRing_comp] at b

def cocycle : LineCocycle (U A) where
  coefficient i j := resR inf_le_left (coeff A i j)
  self i := by
    rw [self]
    exact map_one _
  cocycle i j l W hi hj hl := by
    rw [restrictRing_comp,restrictRing_comp,restrictRing_comp]
    exact chain A i j l hi hj

set_option backward.isDefEq.respectTransparency false in
def global (g : A 1) : Γ((cocycle A).sheaf,⊤) :=
  ⟨fun f => resR inf_le_right (coeff A f g), by
    intro i j
    change resR inf_le_left (resR _ (coeff A i g)) =
      resR _ (resR _ (coeff A i j)) *
        resR inf_le_right (resR _ (coeff A j g))
    rw [restrictRing_comp,restrictRing_comp,restrictRing_comp]
    exact (chain A i j g _ _).symm⟩

set_option backward.isDefEq.respectTransparency false in
lemma formula (f g : A 1) :
    restrictModule (le_top : U A f ≤ ⊤) (global A g) =
    coeff A f g • (cocycle A).frame f := by
  have e := LineCocycle.smul_restrict_frame (cocycle A) f le_rfl (coeff A f g)
  rw [restrictModule_refl] at e
  rw [e]
  apply Subtype.ext
  funext i
  change resR _ (resR _ (coeff A i g)) =
    resR _ (resR _ (coeff A i f)) * resR inf_le_left (coeff A f g)
  rw [restrictRing_comp,restrictRing_comp]
  exact (chain A i f g _ _).symm

lemma existsTwist (h : (⨆ f, U A f) = ⊤) : ∃ L, Twist A 1 L := by
  refine ⟨⟨_,(cocycle A).isLineBundle h⟩,h,global A,fun f => ?_⟩
  have e := formula A f f
  rw [self,one_smul] at e
  constructor
  · rw [e]
    exact (cocycle A).isFrame f
  intro g
  rw [e]
  exact formula A f g
end TwistConstruction

open private Framed pullFramed from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Veronese
open SchemeFoundations.LineBundleSpecs (sectionMap tensorPower tensorSection nonvanishing unit)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open Specs.SchemeFoundations.RepresentableProjectivePoints (Tuple)
open SchemeFoundations.LineBundles (powerIsLineBundle restrictSection_tensorSection)
open private tensor_frame tensorSection_smul isIso_sectionMap_iff
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private tuple_iso_of_frames coefficient_spec_restrict coefficient_injective
  frame_le_nonvanishing generates_of_cover
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

section
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} {I : Type u} {U : I → X.Opens}
  {c : ∀ i : I, I → Γ(X,U i)}

lemma framedIso [Finite I] [Nonempty I] (h : (⨆ i, U i) = ⊤)
    {L M : LineBundle X} (a : Framed L.val U c) (b : Framed M.val U c) :
    Nonempty (L.val ≅ M.val) := by
  classical
  obtain ⟨n,e⟩ : ∃ n, Nonempty (Fin (n+1) ≃ I) := by
    let := Fintype.ofFinite I
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
    exact ⟨n,⟨(Fintype.equivFinOfCardEq hn).symm⟩⟩
  let r := e.some
  let V := fun i => U (r i)
  have hv : (⨆ i, V i) = ⊤ := (r.surjective.iSup_comp U).trans h
  have build (T : LineBundle X) (t : Framed T.val U c) :
      ∃ q : Tuple X n, q.line = T ∧
      (∀ i, V i ≤ nonvanishing (q.sectionAt i)) ∧
      ∀ i j, restrictModule (le_top : V i ≤ ⊤) (q.sectionAt j) =
        c (r i) (r j) • restrictModule (le_top : V i ≤ ⊤) (q.sectionAt i) := by
    obtain ⟨s,hs⟩ := t
    have hu (i) : V i ≤ nonvanishing (s (r i)) :=
      frame_le_nonvanishing le_top _ (hs _).1
    exact ⟨⟨T,s ∘ r,generates_of_cover T _ (top_unique (hv.ge.trans (iSup_mono hu)))⟩,
      rfl,hu,fun i j => (hs _).2 _⟩
  obtain ⟨q,rfl,hq,eq⟩ := build L a
  obtain ⟨p,rfl,hp,ep⟩ := build M b
  obtain ⟨iso,_⟩ := tuple_iso_of_frames q p V hq hp hv (fun i j => c (r i) (r j))
    (fun i j => coefficient_injective q i (hq i)
      ((coefficient_spec_restrict q i j (hq i)).trans (eq i j)))
    (fun i j => coefficient_injective p i (hp i)
      ((coefficient_spec_restrict p i j (hp i)).trans (ep i j)))
  exact ⟨iso⟩

lemma powerFrames {M : X.Modules} (h : Framed M U c) (n : ℕ) :
    Framed (tensorPower M n) U (fun i j => c i j ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun _ => (1 : Γ(X,⊤)),fun i => ⟨?_,fun j => by dsimp only; rw [pow_zero,one_smul]⟩⟩
    apply (isIso_sectionMap_iff _).mpr
    intro W hW
    let f := X.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op
    let g := X.presheaf.map (homOfLE hW).op
    change Function.Bijective (fun r : Γ(X,W) => r * g.hom (f.hom 1))
    simp only [map_one,mul_one]
    exact Function.bijective_id
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := h
    refine ⟨fun i => tensorSection _ _ ⊤ (s i) (t i),fun i => ?_⟩
    have e (j) : restrictModule (le_top : U i ≤ ⊤) (tensorSection _ _ ⊤ (s j) (t j)) =
        tensorSection _ _ (U i) (restrictModule le_top (s j)) (restrictModule le_top (t j)) :=
      restrictSection_tensorSection _ _ _
    constructor
    · rw [e]
      exact tensor_frame (hs i).1 (ht i).1
    intro j
    rw [e,e,(hs i).2 j,(ht i).2 j]
    dsimp only
    rw [pow_succ]
    exact tensorSection_smul _ _ _ _ _
end

abbrev vertexOpen := Proj.basicOpen (gr P k) (z P k v)
abbrev vertexSection : gr P k 1 := ⟨_,hz P k v⟩
abbrev ratios (v w : Vertex P) := TwistConstruction.coeff (gr P k)
  (vertexSection P k v) (vertexSection P k w)

lemma twistOne : ∃ L, Twist (gr P k) 1 L := by
  apply TwistConstruction.existsTwist
  exact top_unique ((cover P k).ge.trans (iSup_le fun v =>
    le_iSup (TwistConstruction.U (gr P k)) (vertexSection P k v)))

set_option maxHeartbeats 800000 in
lemma twistFrames {L} (h : Twist (gr P k) 1 L) :
    Framed L.val (vertexOpen P k) (ratios P k) := by
  obtain ⟨_,s,hs⟩ := h
  exact ⟨fun v => s (vertexSection P k v), fun v =>
    ⟨(hs (vertexSection P k v)).1,fun w => (hs (vertexSection P k v)).2 (vertexSection P k w)⟩⟩

end GeoVolumeTwo.PolytopeProj
end

noncomputable section
namespace GeoVolumeTwo.PolytopeProj
open Toric Polytope CategoryTheory AlgebraicGeometry HomogeneousLocalization AddMonoidAlgebra
open private Framed pullFramed from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Veronese
open SchemeFoundations.LineBundleSpecs (sectionMap tensorPower)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open Specs.GeoVolumeTwo.Veronese (Twist Standard)
open SchemeFoundations.DivisorSpecs
attribute [local instance] Model.integral Model.locNoeth Atlas.immersion
universe u
variable {N : Type u} [AddCommGroup N] (P : Poly N) (k : Type u) [Field k] (v w : Vertex P)

namespace TwistConstruction
open Specs.SchemeFoundations.ProjTwistingLine renaming restrictRing → resR
open private restrictModule_comp restrictModule_smul res_absoluteRatio
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
variable {R : Type u} [CommRing R] (A : ℕ → AddSubgroup R) [GradedRing A]

def powElt (d : ℕ) (f : A 1) : A d :=
  ⟨f.val ^ d,by simpa using SetLike.pow_mem_graded d f.property⟩

lemma powRatio (d : ℕ) (hd : 0 < d) (f g : A 1) :
    resR (Proj.basicOpen_pow A f.val d hd).le (coeff A f g ^ d) =
    Proj.awayToSection A (f.val ^ d) (Away.mk A (powElt A d f).property 1 (g.val ^ d)
      (by simpa using SetLike.pow_mem_graded d g.property)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have eq := pow_succ' f.val m
  have hg := SetLike.pow_mem_graded m f.property
  have h := res_absoluteRatio A f.property g.property hg eq
  rw [show ∀ (Y : Scheme.{u}) (V W : Y.Opens) (h : V ≤ W) (a : Γ(Y,W)) (d : ℕ),
      resR h (a ^ d) = resR h a ^ d from fun Y V W h a d =>
        map_pow (Y.presheaf.map (homOfLE h).op).hom a d]
  rw [coeff,h]
  erw [← map_pow (Proj.awayToSection A _).hom]
  apply congrArg
  apply val_injective
  unfold Specs.SchemeFoundations.ProjTwistingLine.ratio
  erw [val_pow,awayMap_mk,Away.val_mk,Away.val_mk,Localization.mk_eq_mk',← IsLocalization.mk'_pow]
  rw [IsLocalization.mk'_eq_iff_eq]
  congr 1
  simp [mul_pow,pow_add]
  ring

lemma twistD {I : Type u} (f : I → A 1) (d : ℕ) (hd : 0 < d)
    {M} (h : Twist A d M) :
    Framed M.val (fun i => U A (f i)) (fun i j => coeff A (f i) (f j) ^ d) := by
  obtain ⟨_,s,hs⟩ := h
  let t := fun i => powElt A d (f i)
  refine ⟨fun i => s (t i),fun i => ?_⟩
  have e : Proj.basicOpen A (t i).val = U A (f i) := Proj.basicOpen_pow _ _ _ hd
  constructor
  · exact (show ∀ W : (Proj A).Opens, W = U A (f i) → IsIso (sectionMap (restrictModule (le_top : W ≤ ⊤) (s (t i)))) → IsIso (sectionMap (restrictModule (le_top : U A (f i) ≤ ⊤) (s (t i)))) from fun _ eq h => eq ▸ h) _ e (hs (t i)).1
  intro j
  have he := powRatio A d hd (f i) (f j)
  have hh := (hs (t i)).2 (t j)
  have transport {X : Scheme.{u}} {B : X.Modules} {W V : X.Opens} (e : W = V)
      (a : Γ(X,V)) (b : Γ(X,W)) (s t : Γ(B,⊤)) (he : resR e.le a = b)
      (h : restrictModule (le_top : W ≤ ⊤) t = b • restrictModule le_top s) :
      restrictModule (le_top : V ≤ ⊤) t = a • restrictModule le_top s := by
    subst W
    have ha : resR (le_refl V) a = a := by simp [Specs.SchemeFoundations.ProjTwistingLine.restrictRing]
    rw [ha] at he; rwa [he]
  exact transport e _ _ _ _ he hh
end TwistConstruction

lemma powerIso {L M : LineBundle (Proj (gr P k))} {d : ℕ}
    (hd : 0 < d) (hL : Twist (gr P k) 1 L) (hM : Twist (gr P k) d M) :
    Nonempty (tensorPower L.val d ≅ M.val) := by
  have : Nonempty (Vertex P) := by obtain ⟨x,hx⟩ := P.inhabited; exact ⟨⟨x,hx⟩⟩
  let T : LineBundle (Proj (gr P k)) := ⟨tensorPower L.val d,
    SchemeFoundations.LineBundles.powerIsLineBundle _ _ L.property (Int.ofNat d)⟩
  exact framedIso (L := T) (M := M) (cover P k) (powerFrames (twistFrames P k hL) d)
    (TwistConstruction.twistD (gr P k) (vertexSection P k) d hd hM)

open ToricWeil
open Opposite
open SchemeFoundations.CartierAndWeilDivisors (fractionalFrame)
open private normalizeChart whole from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Veronese
variable (A : Model k (fan P)) (i : A.X.left ≅ Proj (gr P k))

abbrev chartV (v : Vertex P) := chartU (A.j _ (normalMem P v))
abbrev chartRatio (v w : Vertex P) : Γ(A.X.left,chartV P k A v) :=
  chartSec (A.j _ (normalMem P v)) (single (⟨_,diffMem P v w⟩ : chartMonoid (normal P v)) (1:k))

open private appLE_same from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
lemma pullRatio (h : Identifies P k A i) (v : Vertex P) :
    ∃ e : i.hom ⁻¹ᵁ vertexOpen P k v = chartV P k A v,
      ∀ w, i.hom.appLE _ _ e.ge (ratios P k v w) = chartRatio P k A v w := by
  obtain ⟨hv,b,hb,eq⟩ := h.2 v
  let j := A.j _ hv
  let a := Proj.awayι (gr P k) _ (hz P k v) Nat.one_pos
  let l := Scheme.Spec.mapIso b.toCommRingCatIso.op
  change j ≫ i.hom = l.hom ≫ a at eq
  have ha : a.opensRange = vertexOpen P k v := Proj.opensRange_awayι ..
  have e : i.hom ⁻¹ᵁ vertexOpen P k v = chartU j := by
    have heq : (j ≫ i.hom).opensRange = (l.hom ≫ a).opensRange :=
      TopologicalSpace.Opens.ext (congrArg (fun f : chartSpec k (normal P v) ⟶ Proj (gr P k) =>
        Set.range (fun t => f t)) eq)
    rw [← ha,← Scheme.Hom.opensRange_comp_of_isIso l.hom,← heq,
      Scheme.Hom.opensRange_comp,i.hom.preimage_image_eq,chartU,Scheme.Hom.image_top_eq_opensRange]
  refine ⟨e,fun w => ?_⟩
  have he : Proj.awayToSection (gr P k) (z P k v) ≫ i.hom.appLE _ _ e.ge =
      CommRingCat.ofHom b.toRingHom ≫ chartSec j := by
    apply (cancel_mono (j.appIso ⊤).hom).mp
    rw [Category.assoc,Category.assoc,chartSec,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    have ht := normalizeChart _ (hz P k v) Nat.one_pos (whole a ha)
    rw [Scheme.Hom.appIso_hom',Scheme.Hom.appLE_comp_appLE]
    have hh : i.hom.appLE _ _ e.ge ≫ (j.appIso ⊤).hom =
        a.appLE _ _ (whole a ha) ≫ l.hom.appTop := by
      unfold Scheme.Hom.appTop
      erw [Scheme.Hom.appIso_hom',Scheme.Hom.app_eq_appLE l.hom,Scheme.Hom.appLE_comp_appLE,Scheme.Hom.appLE_comp_appLE]
      exact appLE_same eq _ _ _ _
    rw [Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom b.toRingHom)]
    rw [← ht,Category.assoc]
    congr 1
    exact (by rw [Scheme.Hom.appIso_hom',Scheme.Hom.appLE_comp_appLE] at hh; exact hh)
  obtain ⟨m,hm,hm'⟩ := hb (liftVertex P w) 1
  have em : m = ⟨_,diffMem P v w⟩ := Subtype.ext
    (hm.trans (by change w.val - (1 : ℕ) • v.val = _; rw [one_smul]))
  subst m
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) _).trans
    (congrArg (chartSec j) hm')

lemma pulled {L} (hL : Twist (gr P k) 1 L) (h : Identifies P k A i) :
    Framed ((modulePullback i.hom).obj L.val) (chartV P k A) (chartRatio P k A) := by
  choose e he using pullRatio P k A i h
  exact pullFramed i.hom id (twistFrames P k hL) e he

lemma coverV : (⨆ v, chartV P k A v) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨v,z,hz⟩ := (modelAtlas P k A).covers x
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨v,z,trivial,hz⟩

lemma fieldRatio (v w : Vertex P) (x : chartV P k A v) :
    sectionInField x (chartRatio P k A v w) =
      laurentGerm A (chi k (w.val - v.val)) := by
  have : Nonempty (chartV P k A v) := ⟨x⟩
  unfold sectionInField
  rw [RingHom.comp_apply,A.X.left.algebraMap_germ_eq_germToFunctionField x.property]
  unfold chartRatio
  erw [ToricCartier.chartGerm]
  simp [inclusion,chi]

lemma inverseEq (v : Vertex P) (f : A.X.left.functionFieldˣ)
    (hf : f.val = laurentGerm A (chi k (-v.val))) :
    (↑f⁻¹ : A.X.left.functionField) = laurentGerm A (chi k v.val) := by
  apply mul_left_cancel₀ f.ne_zero
  rw [Units.mul_inv,hf,← map_mul,← chi_add,neg_add_cancel,chi_zero,map_one]

open private fractional_stalk_of_representative from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

lemma divisorFrames (C : CartierDiv A.X.left)
    (hC : ∀ v : Vertex P, ∃ (h : normal P v ∈ fan P) (f : A.X.left.functionFieldˣ),
      f.val = laurentGerm A (chi k (-v.val)) ∧ HasEquation C ((A.j _ h) ''ᵁ ⊤) f) :
    Framed (associatedModule C) (chartV P k A) (chartRatio P k A) := by
  have mem (w : Vertex P) (x : A.X.left) :
      InFractionalStalk C x (laurentGerm A (chi k w.val)) := by
    obtain ⟨v,z,hz⟩ := (modelAtlas P k A).covers x
    let y : chartV P k A v := ⟨x,z,trivial,hz⟩
    obtain ⟨_,f,hf,he⟩ := hC v
    have t := fractional_stalk_of_representative C x f (he y).symm
      (A.X.left.presheaf.germ _ x y.property (chartRatio P k A v w))
    change InFractionalStalk C x ((↑f⁻¹ : A.X.left.functionField) *
      sectionInField y (chartRatio P k A v w)) at t
    rwa [inverseEq P k A v f hf,fieldRatio,← map_mul,← chi_add,add_sub_cancel] at t
  let s (v : Vertex P) : FractionalSection C ⊤ :=
    ⟨⟨fun _ => laurentGerm A (chi k v.val),IsLocallyConstant.const _⟩,fun x => mem v x.val⟩
  let F := toAssociatedModule C
  refine ⟨fun v => F.app (op ⊤) (s v),fun v => ?_⟩
  let U := chartV P k A v
  let j : U ⟶ ⊤ := homOfLE le_top
  let t (w : Vertex P) : FractionalSection C U := (fractionalPresheaf C).map j.op (s w)
  have res (w : Vertex P) : restrictModule (M := associatedModule C) (le_top : U ≤ ⊤)
      (F.app (op ⊤) (s w)) = F.app (op U) (t w) :=
    (PresheafOfModules.naturality_apply F j.op (s w)).symm
  constructor
  · obtain ⟨_,f,hf,he⟩ := hC v
    obtain ⟨b,hb,hi⟩ := fractionalFrame A.X.left C U f he
    have eq : t v = b := by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      exact ((hb x).trans (inverseEq P k A v f hf)).symm
    rw [res,eq]
    exact hi
  intro w
  let r : A.X.left.ringCatSheaf.obj.obj (op U) := chartRatio P k A v w
  have sm := (F.app (op U)).hom.map_smul r (t v)
  rw [res,res]
  refine Eq.trans ?_ sm
  apply congrArg (F.app (op U))
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change laurentGerm A (chi k w.val) = sectionInField x (chartRatio P k A v w) *
    laurentGerm A (chi k v.val)
  rw [fieldRatio,← map_mul,← chi_add,sub_add_cancel]

theorem polarization : Polytope.polarization.{u} := by
  intro N _ P k _ A i h
  obtain ⟨L,hL⟩ := twistOne P k
  obtain ⟨hp,d,hd,hs,M,hM,hv⟩ := projectivity P k
  obtain ⟨C,hC,hcoeff⟩ := divisor P k A
  refine ⟨L,hL,hp,⟨d,hd,hs,M,hM,powerIso P k hd hL hM,hv⟩,C,?_,hC,hcoeff⟩
  have : Nonempty (Vertex P) := by obtain ⟨x,hx⟩ := P.inhabited; exact ⟨⟨x,hx⟩⟩
  exact framedIso (L := SchemeFoundations.LineBundles.pullbackLineBundle i.hom L)
    (M := ⟨_,Divisors.associatedLine A.X.left C⟩) (coverV P k A)
    (pulled P k A i hL h) (divisorFrames P k A C hC)
end GeoVolumeTwo.PolytopeProj
