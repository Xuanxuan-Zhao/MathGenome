import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SectionCone
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PolytopeProj
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricProper
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricCartier
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BIR04
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

noncomputable section
open AlgebraicGeometry CategoryTheory SchemeFoundations.DivisorSpecs Order
open SchemeFoundations.CartierAndWeilDivisors (pullbackCartier pullbackCartier_equation)
universe u
namespace GeoVolumeTwo.BIR04
open Toric Polytope Birational AmpleModel ToricWeil
attribute [local instance] Model.integral Model.locNoeth Atlas.immersion
variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
  {Δ : Set (Set (RealSpace N))} {A : Model k Δ} {P : Poly N}
  {a : FanRay Δ → ℚ} {q : ℕ}

lemma separate (hl : IsLattice N) {S : Set (RealDual N)} (hs : S.Finite)
    {m : RealDual N} (hm : m ∉ convexHull ℝ S) :
    ∃ x : RealSpace N, ∃ r : ℝ, m x < r ∧ ∀ w ∈ S, r < w x := by
  obtain ⟨hf,hr⟩ := hl
  have : FiniteDimensional ℝ (RealSpace N) :=
    Module.Finite.of_basis ((Module.Free.chooseBasis ℤ N).baseChange ℝ)
  let e := (Module.finBasis ℝ (RealDual N)).equivFun
  let := NormedAddCommGroup.induced _ _ e e.injective
  let := NormedSpace.induced ℝ _ _ e
  obtain ⟨f,r,h,h'⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ S)
    (hs.isClosed_convexHull ℝ) hm
  refine ⟨(Module.evalEquiv ℝ (RealSpace N)).symm f.toLinearMap,r,?_,?_⟩
  · rw [Module.apply_evalEquiv_symm_apply]
    exact h
  intro w hw
  rw [Module.apply_evalEquiv_symm_apply]
  exact h' w (subset_convexHull ℝ S hw)

abbrev hull (s : Finset (Character N)) :=
  convexHull ℝ (extendCharacter N '' (s : Set (Character N)))

lemma bound {s : Finset (Character N)} {x : RealSpace N} {r : ℝ}
    (h : ∀ v ∈ s, r ≤ extendCharacter N v x) {m} (hm : m ∈ hull s) : r ≤ m x := by
  exact convexHull_min (by rintro _ ⟨v,hv,rfl⟩; exact h v hv)
    (convex_halfSpace_ge (LinearMap.applyₗ (R := ℝ) (M := RealSpace N) (M₂ := ℝ) x).isLinear r) hm

lemma vertices (hl : IsLattice N) (hp : (SectionCone.poly a).Nonempty)
    (hf : SectionCone.full (SectionCone.poly a)) (hq : 0 < q)
    {S : Set (Character N)} (hs : S.Finite)
    (he : (fun x => (q : ℝ) • x) '' SectionCone.poly a = convexHull ℝ (extendCharacter N '' S)) :
    ∃ P : Poly N, (fun x => (q : ℝ) • x) '' SectionCone.poly a = hull P.vertices := by
  classical
  let T := hs.toFinset
  let B := T.powerset.filter fun s => hull s = hull T
  obtain ⟨s,hs',hmin⟩ := B.exists_min_image Finset.card
    ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),rfl⟩⟩
  obtain ⟨hst,eq⟩ := Finset.mem_filter.mp hs'
  have H : (fun x => (q : ℝ) • x) '' SectionCone.poly a = hull s := by
    rw [eq]; simpa [hull,T] using he
  have ne : s.Nonempty := by
    by_contra! h
    have h' := hp.image (fun x => (q : ℝ) • x)
    rw [H,h] at h'
    simp [hull] at h'
  refine ⟨⟨hl,s,ne,?_,?_⟩,H⟩
  · intro v hv
    have hn : extendCharacter N v ∉ hull (s.erase v) := by
      intro hm
      apply (Finset.card_erase_lt_of_mem hv).not_ge
      apply hmin
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp hst)),?_⟩
      rw [← eq]
      refine Set.Subset.antisymm (convexHull_mono (Set.image_mono
        (Finset.coe_subset.mpr (Finset.erase_subset _ _)))) ?_
      apply convexHull_min _ (convex_convexHull _ _)
      rintro _ ⟨w,hw,rfl⟩
      by_cases h : w = v
      · exact h.symm ▸ hm
      exact subset_convexHull _ _ ⟨w,Finset.mem_erase.mpr ⟨h,hw⟩,rfl⟩
    obtain ⟨x,_,hx,hx'⟩ := separate hl ((s.erase v).finite_toSet.image _) hn
    exact ⟨x,fun w hw h => hx.trans (hx' _ ⟨w,Finset.mem_erase.mpr ⟨h,hw⟩,rfl⟩)⟩
  · intro x hx
    obtain ⟨v,hv⟩ := ne
    let c := extendCharacter N v x
    apply hf x (c / q)
    intro m hm
    have hm' : (q : ℝ) • m ∈ hull s := H ▸ Set.mem_image_of_mem _ hm
    have lo := bound (s := s) (x := x) (r := c) (fun w hw => (hx v hv w hw).le) hm'
    have hi := bound (s := s) (x := -x) (r := -c)
      (fun w hw => by rw [map_neg]; exact neg_le_neg (hx w hw v hv).le) hm'
    rw [map_neg,neg_le_neg_iff] at hi
    rw [eq_div_iff (by positivity : (q : ℝ) ≠ 0),mul_comm]
    exact le_antisymm hi lo

/-- On undoing the dilation, the same cones are precisely the minimizing
cones at the corresponding points of the original divisor polytope. -/
lemma scaling (hq : 0 < q)
    (he : (fun x => (q : ℝ) • x) '' SectionCone.poly a = hull P.vertices)
    (v : Vertex P) :
    ∃ m ∈ SectionCone.poly a, (q : ℝ) • m = extendCharacter N v.val ∧
      normal P v = {x | ∀ l ∈ SectionCone.poly a, m x ≤ l x} := by
  have hv : extendCharacter N v.val ∈ hull P.vertices :=
    subset_convexHull _ _ ⟨_,v.property,rfl⟩
  rw [← he] at hv
  obtain ⟨m,hm,em⟩ := hv
  refine ⟨m,hm,em,Set.ext fun x => ⟨?_,?_⟩⟩
  · intro hx l hl
    have hl' : (q : ℝ) • l ∈ hull P.vertices := he ▸ Set.mem_image_of_mem _ hl
    have b := bound (s := P.vertices) (x := x) (r := extendCharacter N v.val x)
      (fun w hw => hx ⟨w,hw⟩) hl'
    rw [← em,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at b
    exact le_of_mul_le_mul_left b (by positivity)
  · intro hx w
    have hw : extendCharacter N w.val ∈ hull P.vertices :=
      subset_convexHull _ _ ⟨_,w.property,rfl⟩
    rw [← he] at hw
    obtain ⟨l,hl,el⟩ := hw
    rw [← em,← el,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hx l hl) (by positivity)

lemma slice (P : Poly N) (m : Character N) (n : ℕ) :
    (m,n) ∈ cone P ↔ extendCharacter N m ∈ (fun x => (n : ℝ) • x) '' hull P.vertices := by
  constructor
  · intro h
    by_cases hn : n = 0
    · subst n
      have em : m = 0 := congrArg (fun t : cone P => t.val.1)
        (PolytopeProj.degreeZero P ⟨(m,0),h⟩ rfl)
      obtain ⟨w,hw⟩ := P.inhabited
      exact ⟨_,subset_convexHull _ _ ⟨w,hw,rfl⟩,by simp [em]⟩
    have pos : (0 : ℝ) < n := by positivity
    refine ⟨(n : ℝ)⁻¹ • extendCharacter N m,?_,smul_inv_smul₀ pos.ne' _⟩
    by_contra bad
    obtain ⟨x,r,hx,hr⟩ := separate P.lattice (P.vertices.finite_toSet.image _) bad
    rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_lt_iff₀ pos] at hx
    exact hx.not_ge (h x r fun v => (hr _ ⟨v.val,v.property,rfl⟩).le)
  · rintro ⟨w,hw,he⟩ x r h
    change (n : ℝ) * r ≤ extendCharacter N m x
    rw [← he,LinearMap.smul_apply,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (bound (fun v hv => h ⟨v,hv⟩) hw) (by positivity)

open SectionCone (pair coord_inj coord_pair coordinates)
variable {σ : Set (RealSpace (N × ℤ))}

def ConeMatch (P : Poly N) (σ : Set (RealSpace (N × ℤ))) : Prop :=
  ∀ t : Character (N × ℤ), t ∈ chartMonoid σ ↔
    ∃ (m : Character N) (n : ℕ), t = pair m n ∧ (m,n) ∈ cone P

lemma matchCone (he : (fun x => (q : ℝ) • x) '' SectionCone.poly a = hull P.vertices)
    (hs : ∀ t : Character (N × ℤ), t ∈ chartMonoid σ ↔
        ∃ (m : Character N) (n : ℕ), t = pair m n ∧
          extendCharacter N m ∈ (fun x => ((n : ℝ) * q) • x) '' SectionCone.poly a) :
    ConeMatch P σ := by
  intro t
  simp only [hs,slice,← he,Set.image_image,smul_smul]

lemma ringIso (k : Type u) [Field k] (h : ConeMatch P σ) :
    ∃ e : RingP P k ≃ₐ[k] MonoidRing k (chartMonoid σ),
      ∀ (t : cone P) (c : k), ∃ ht : pair t.val.1 t.val.2 ∈ chartMonoid σ,
        e (.single t c) = .single ⟨pair t.val.1 t.val.2,ht⟩ c := by
  let f : cone P → chartMonoid σ := fun t =>
    ⟨_,(h _).mpr ⟨t.val.1,t.val.2,rfl,t.property⟩⟩
  have ef (t : cone P) : coordinates σ (f t) = ((t.val.2 : ℤ),t.val.1) := coord_pair _ _ _
  have inj : Function.Injective f := by
    intro s t e
    have eq := congrArg (coordinates σ) e
    rw [ef,ef,Prod.mk.injEq] at eq
    exact Subtype.ext (Prod.ext eq.2 (by exact_mod_cast eq.1))
  have sur : Function.Surjective f := by
    rintro ⟨t,ht⟩
    obtain ⟨m,n,rfl,hm⟩ := (h t).mp ht
    exact ⟨⟨_,hm⟩,rfl⟩
  let e : cone P ≃+ chartMonoid σ :=
    { Equiv.ofBijective f ⟨inj,sur⟩ with
      map_add' := by
        intro s t
        change f (s+t) = f s + f t
        apply coord_inj
        rw [map_add,ef,ef,ef]
        exact Prod.ext (Nat.cast_add _ _) rfl }
  exact ⟨AddMonoidAlgebra.domCongr k k e,fun t c =>
    ⟨(f t).property,AddMonoidAlgebra.domCongr_single e t c⟩⟩

variable {p : FanRay Δ ≃ BoundaryPrime A}
  {w : CartierDiv A.X.left →+ WeilDiv A.X.left}
  {C F : CartierDiv A.X.left} {Y : Model k (fan P)} {H : CartierDiv Y.X.left}
  {f : A.X.left ⟶ Y.X.left}

def Equations (Y : Model k (fan P)) (H : CartierDiv Y.X.left) : Prop :=
  ∀ v : Vertex P, ∃ (h : normal P v ∈ fan P) (b : Y.X.left.functionFieldˣ),
    b.val = laurentGerm Y (chi k (-v.val)) ∧ HasEquation H ((Y.j _ h) ''ᵁ ⊤) b

lemma pullOrder [IsDominant f] (hf : Induced A Y (RingHom.id k) LinearMap.id f)
    (hw : ComputesWeil w) (he : Equations Y H) (v : Vertex P)
    (x : A.X.left) (hx : f x ∈ Set.range (Y.j _ (PolytopeProj.normalMem P v))) :
    weilCoefficient (w (pullbackCartier f H)) x =
      Scheme.ord (laurentGerm A (chi k (-v.val))) x := by
  obtain ⟨h,b,hb,eq⟩ := he v
  obtain ⟨z,hz⟩ := hx
  have h' := hw _ _ _ (pullbackCartier_equation f H _ _ eq) ⟨x,z,trivial,hz⟩
  change weilCoefficient (w (pullbackCartier f H)) x =
    Scheme.ord (functionFieldPullback f b.val) x at h'
  rwa [hb,ToricCartier.pullLaurent hf] at h'

lemma rayMin [IsDominant f] (hf : Induced A Y (RingHom.id k) LinearMap.id f)
    (hc : RayCenters A p) (ho : RayOrders A p)
    (hw : ComputesWeil w) (he : Equations Y H) (r : FanRay Δ) :
    IsLeast (Set.range fun v : Vertex P => v.val r.val)
        (-weilCoefficient (w (pullbackCartier f H)) (p r).val) := by
  obtain ⟨τ,⟨v,hv⟩,ht⟩ := hf.1 _ r.property.2
  rw [realMap,LinearMap.baseChange_id] at ht
  have sub : ray r.val ⊆ normal P v := fun _ hx => ConeDual.faceSub hv (ht hx)
  have hm : Set.MapsTo (realMap (LinearMap.id : N →ₗ[ℤ] N)) (ray r.val) (normal P v) := by
    rw [realMap,LinearMap.baseChange_id]
    exact fun _ hx => sub hx
  obtain ⟨g,_,hg⟩ := hf.2.2.1 _ r.property.2 _ (PolytopeProj.normalMem P v) hm
  obtain ⟨z,hz⟩ := (hc r _ r.property.2).mpr (Set.Subset.refl _)
  have hx : f (p r).val ∈ Set.range (Y.j _ (PolytopeProj.normalMem P v)) := by
    rw [← hz]
    exact ⟨_,congrArg (fun l : chartSpec k (ray r.val) ⟶ Y.X.left => l z) hg.symm⟩
  rw [pullOrder hf hw he v _ hx,Laurent.orderUnique
    (ho r _ (chi_isUnit k (-v.val)).ne_zero) (chi_order r.val (-v.val)),
    LinearMap.neg_apply,neg_neg]
  refine ⟨⟨v,rfl⟩,?_⟩
  rintro _ ⟨u,rfl⟩
  have h : toReal N r.val ∈ normal P v := sub ⟨1,zero_le_one,(one_smul _ _).symm⟩
  have e : pairing (extendCharacter N v.val) (toReal N r.val) ≤
      pairing (extendCharacter N u.val) (toReal N r.val) := h u
  simpa using e

lemma pairMem (h : ConeMatch P σ) {m : Character N} {n : ℕ}
    (hm : pair m n ∈ chartMonoid σ) : (m,n) ∈ cone P := by
  obtain ⟨l,b,eq,hl⟩ := (h _).mp hm
  have ht : pair l b ∈ chartMonoid σ := eq ▸ hm
  have e := congrArg (coordinates σ)
    (show (⟨_,hm⟩ : chartMonoid σ) = ⟨_,ht⟩ from Subtype.ext eq)
  rw [coord_pair,coord_pair,Prod.mk.injEq] at e
  rw [e.2,show n = b by exact_mod_cast e.1]
  exact hl

lemma vertexSection (h : ConeMatch P σ) (hs : SectionCone.realizes A C σ) (v : Vertex P) :
    sectionValue A C (laurentGerm A (chi k v.val)) := by
  rw [sectionValue,← one_smul ℕ C,hs.2]
  refine ⟨_,rfl,?_⟩
  intro m hm
  have e : m = v.val := by
    by_contra hn
    simp [chi,AddMonoidAlgebra.coeff_single,hn] at hm
  subst m
  exact (h _).mpr ⟨_,1,rfl,(liftVertex P v).property⟩

lemma regularSection (hw : ComputesWeil w) {b : A.X.left.functionField} (hb : b ≠ 0) :
    sectionValue A C b ↔ ∀ x : A.X.left, coheight x = 1 →
      0 ≤ Scheme.ord b x + weilCoefficient (w C) x := by
  rw [sectionValue,Divisors.sectionCriterion _ (ToricCartier.normal A) w hw,or_iff_right hb]
  exact ⟨fun h x => h ⟨x,trivial⟩,fun h x => h x.val⟩

lemma coeffPower (w : CartierDiv A.X.left →+ WeilDiv A.X.left)
    (C : CartierDiv A.X.left) (x : A.X.left) (n : ℕ) :
    weilCoefficient (w (n • C)) x = n * weilCoefficient (w C) x := by
  rw [map_nsmul]
  exact nsmul_eq_mul _ _

lemma sectionPower (hw : ComputesWeil w) {b : A.X.left.functionField} (hb : b ≠ 0)
    (h : sectionValue A C b) (n : ℕ) : sectionValue A (n • C) (b^n) := by
  apply (regularSection hw (pow_ne_zero n hb)).mpr
  intro x hx
  rw [ToricCartier.ord_pow x b hb,coeffPower,← mul_add]
  exact mul_nonneg (by positivity) ((regularSection hw hb).mp h x hx)

def RayMinimum (P : Poly N) (p : FanRay Δ ≃ BoundaryPrime A)
    (w : CartierDiv A.X.left →+ WeilDiv A.X.left) (F : CartierDiv A.X.left) : Prop :=
  ∀ r, IsLeast (Set.range fun v : Vertex P => v.val (r : FanRay Δ).val)
        (-weilCoefficient (w F) (p r).val)

lemma leastOrder (ho : RayOrders A p) (hw : ComputesWeil w)
    (h : ConeMatch P σ) (hs : SectionCone.realizes A C σ)
    (hr : RayMinimum P p w F) (ht : ∀ x ∈ Set.range A.embedding.left,
        weilCoefficient (w C) x = 0 ∧ weilCoefficient (w F) x = 0)
    (x : A.X.left) (hx : coheight x = 1) :
    (∃ v : Vertex P, Scheme.ord (laurentGerm A (chi k v.val)) x = -weilCoefficient (w F) x) ∧
    ∀ (n : ℕ) (b : A.X.left.functionField), b ≠ 0 → sectionValue A (n • C) b →
      n * (-weilCoefficient (w F) x) ≤ Scheme.ord b x := by
  by_cases tx : x ∈ Set.range A.embedding.left
  · obtain ⟨v,hv⟩ := P.inhabited
    obtain ⟨ec,ef⟩ := ht x tx
    rw [ef,neg_zero]
    refine ⟨⟨⟨v,hv⟩,unit_zero A (chi_isUnit k v) tx⟩,?_⟩
    intro n b hb hsec
    have hh := (regularSection hw hb).mp hsec x hx
    rwa [coeffPower,ec,mul_zero,add_zero,← mul_zero (n : ℤ)] at hh
  obtain ⟨r,er⟩ := p.surjective ⟨x,hx,tx⟩
  have ex : (p r).val = x := congrArg Subtype.val er
  rw [← ex]
  obtain ⟨⟨v,hv⟩,low⟩ := hr r
  refine ⟨⟨v,?_⟩,?_⟩
  · exact (Laurent.orderUnique (ho r _ (chi_isUnit k v.val).ne_zero)
      (chi_order r.val v.val)).trans hv
  intro n b hb hsec
  obtain ⟨g,rfl,hg⟩ := (hs.2 n b).mp hsec
  obtain ⟨m,hm,em⟩ := (ho r g (fun e => hb (e ▸ map_zero _))).1
  rw [← em]
  have hm' := pairMem h (hg m hm)
  have e : (n : ℝ) * ((-weilCoefficient (w F) (p r).val : ℤ) : ℝ) ≤
      pairing (extendCharacter N m) (toReal N r.val) := by
    apply hm' (toReal N r.val)
    intro u
    change _ ≤ pairing (extendCharacter N u.val) (toReal N r.val)
    rw [pairing_lattice]
    exact_mod_cast low (show u.val r.val ∈ Set.range (fun l : Vertex P => l.val r.val)
      from ⟨u,rfl⟩)
  rw [pairing_lattice] at e
  change _ ≤ m r.val
  exact_mod_cast e

lemma fixedPart (hw : ComputesWeil w) (h : ConeMatch P σ) (hs : SectionCone.realizes A C σ)
    (ha : ∀ x : A.X.left, coheight x = 1 →
      (∃ v : Vertex P, Scheme.ord (laurentGerm A (chi k v.val)) x = -weilCoefficient (w F) x) ∧
      ∀ (n : ℕ) (b : A.X.left.functionField), b ≠ 0 → sectionValue A (n • C) b →
        n * (-weilCoefficient (w F) x) ≤ Scheme.ord b x) :
    (∀ x : A.X.left, coheight x = 1 → 0 ≤ weilCoefficient (w (C-F)) x) ∧
    fixed A P C (C-F) w := by
  have sub (x : A.X.left) : weilCoefficient (w (C-F)) x =
      weilCoefficient (w C) x - weilCoefficient (w F) x := by rw [map_sub]; rfl
  have nz (v : Vertex P) := ((chi_isUnit k v.val).map (laurentGerm A)).ne_zero
  constructor
  · intro x hx
    obtain ⟨v,hv⟩ := (ha x hx).1
    have l := (regularSection hw (nz v)).mp (vertexSection h hs v) x hx
    rwa [hv,add_comm,← sub_eq_add_neg,← sub] at l
  intro n _ x hx
  obtain ⟨⟨v,hv⟩,low⟩ := ha x hx
  have hpow := sectionPower hw (nz v) (vertexSection h hs v) n
  have eq : Scheme.ord (laurentGerm A (chi k v.val) ^ n) x + weilCoefficient (w (n • C)) x =
      n * weilCoefficient (w (C-F)) x := by
    rw [ToricCartier.ord_pow _ _ (nz v),hv,coeffPower,sub,mul_neg,mul_sub,sub_eq_neg_add]
  refine ⟨⟨⟨_,⟨pow_ne_zero n (nz v),hpow⟩,eq⟩,?_⟩,v,pow_ne_zero n (nz v),hpow,eq⟩
  rintro _ ⟨b,⟨hb,hb'⟩,rfl⟩
  dsimp only
  rw [sub,coeffPower,mul_sub,sub_eq_neg_add,← mul_neg]
  exact add_le_add_left (low n b hb hb') _

lemma decompose (hc : RayCenters A p) (ho : RayOrders A p)
    {D : QDiv A.X.left} (hi : SectionCone.invariant A p D a)
    (hq : CartierMultiple D q C) (h : ConeMatch P σ) (hs : SectionCone.realizes A C σ)
    (he : Equations Y H) : decomposition A P a q p C Y H := by
  intro sub
  have comp : Compatible (LinearMap.id : N →ₗ[ℤ] N) Δ (fan P) := by
    intro τ ht
    obtain ⟨ρ,hr,i⟩ := sub.1 _ ht
    refine ⟨ρ,hr,?_⟩
    rw [realMap,LinearMap.baseChange_id]
    exact fun _ hx => i hx
  obtain ⟨f,hf,_⟩ := ToricCharts.maps A Y (RingHom.id k) LinearMap.id comp
  have dom := ToricCartier.dominant hf
  obtain ⟨proper,tor⟩ := ToricProper.subdivision A Y sub f hf
  let F := pullbackCartier f H
  obtain ⟨w,hw,_⟩ := Divisors.comparison A.X.left (ToricCartier.normal A)
  have hr : RayMinimum P p w F := rayMin hf hc ho hw he
  have ht : ∀ x ∈ Set.range A.embedding.left,
      weilCoefficient (w C) x = 0 ∧ weilCoefficient (w F) x = 0 := by
    intro x tx
    have := finite_rays A.fan
    obtain ⟨B,hB⟩ := boundaryMap_exists p
    obtain ⟨d,ed,_⟩ := SectionCone.coefficients hi hB hw hq
    rw [ed]
    refine ⟨vanishes hB d tx,?_⟩
    obtain ⟨v,hv⟩ := P.inhabited
    have ty : f x ∈ Set.range Y.embedding.left := by
      rw [← tor]
      obtain ⟨z,rfl⟩ := tx
      exact ⟨z,rfl⟩
    obtain ⟨z,_,hz⟩ := ToricCartier.torus_in Y (PolytopeProj.normalMem P ⟨v,hv⟩) ty
    exact (pullOrder hf hw he ⟨v,hv⟩ x ⟨z,hz⟩).trans (unit_zero A (chi_isUnit k _) tx)
  obtain ⟨eff,fix⟩ := fixedPart hw h hs (leastOrder ho hw h hs hr ht)
  refine ⟨f,dom,hf,proper,tor,F,C-F,w,hw,pullbackCartier_equation f H,
    (add_sub_cancel F C).symm,hr,?_,?_,fix⟩
  · intro r
    obtain ⟨U,hu,b,hb⟩ := SchemeFoundations.CartierAndWeilDivisors.exists_equation C (p r).val
    have e := hq.2 U b hb ⟨_,hu⟩ (p r).property.1
    rw [← hw C U b hb ⟨_,hu⟩] at e
    change (q : ℚ) * D.val (p r).val = (weilCoefficient (w C) (p r).val : ℚ) at e
    rw [hi.1] at e
    rw [map_sub]
    change ((weilCoefficient (w C) (p r).val - weilCoefficient (w F) (p r).val : ℤ) : ℚ) = _
    rw [Int.cast_sub,← e,Int.cast_neg,sub_eq_add_neg]
  intro x hx
  refine ⟨eff x hx,fun tx => ?_⟩
  rw [map_sub]
  change weilCoefficient (w C) x - weilCoefficient (w F) x = 0
  rw [(ht x tx).1,(ht x tx).2,sub_zero]

theorem ampleModel : AmpleModel.result.{u} := by
  intro k _ N _ Δ A proper p hc ho D a hi hD hp hf
  obtain ⟨_,q₀,h₀,hall⟩ := SectionCone.sectionCone A proper p hc ho D a hi hD hp hf
  refine ⟨q₀,h₀,?_⟩
  intro q hq hd
  obtain ⟨C,hC,⟨S,hS,eq⟩,σ,_,hσ,hs,im,dom,norm,fg⟩ := hall q hq hd
  obtain ⟨P,hP⟩ := vertices A.fan.1 hp hf hq hS eq
  have matchP := matchCone hP hσ
  obtain ⟨Y,i,hiY⟩ := PolytopeProj.comparison P k
  obtain ⟨L,tw,proj,va,H,hH,he,_⟩ := PolytopeProj.polarization P k Y i hiY
  exact ⟨C,hC,P,hP,scaling hq hP,⟨σ,im,dom,norm,fg,ringIso k matchP⟩,Y,i,hiY,L,tw,proj,va,H,hH,he,
    decompose hc ho hi hC matchP hs he⟩

end GeoVolumeTwo.BIR04
