import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricSmooth
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricCharts

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace GeoVolumeTwo.ToricSmooth
open Toric ToricSmoothSpec
open private testGenerators from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TOR01
universe u
variable {N : Type u} [AddCommGroup N] {σ : Set (RealSpace N)}

lemma vanishing (m : Character N) (h : ∀ x ∈ σ, extendCharacter N m x = 0) :
    restriction σ m = 0 := by
  have hs : Submodule.span ℝ σ ≤ LinearMap.ker (extendCharacter N m) :=
    Submodule.span_le.mpr fun x hx => h x hx
  ext x
  have e : pairing (extendCharacter N m) (toReal N x.val) = 0 := hs x.property
  rw [pairing_lattice] at e
  change m x.val = 0
  exact_mod_cast e

lemma genSpan {r : ℕ} (w : Fin r → N) (i : Fin r) : w i ∈ spanLattice (positiveSpan w) :=
  Submodule.subset_span (s := positiveSpan w) (ConeDual.combMem (toReal N ∘ w) i)

lemma sharp (hs : RationalPolyhedral σ) (x y : transverse σ) (h : x + y = 0) :
    x = 0 := by
  obtain ⟨r,w,rfl⟩ := hs
  rcases x with ⟨_,m,hm,rfl⟩
  rcases y with ⟨_,n,hn,rfl⟩
  have hm' : m ∈ chartMonoid (positiveSpan w) := hm
  have hn' := (testGenerators w n).mp hn
  have neg : -m ∈ chartMonoid (positiveSpan w) := by
    apply (testGenerators w _).mpr
    intro i
    have e : m (w i) + n (w i) = 0 :=
      LinearMap.congr_fun (congrArg Subtype.val h) ⟨_,genSpan w i⟩
    rw [LinearMap.neg_apply, neg_eq_of_add_eq_zero_right e]
    exact hn' i
  apply Subtype.ext
  apply vanishing m
  intro x hx
  have e : 0 ≤ extendCharacter N (-m) x := neg x hx
  rw [map_neg,LinearMap.neg_apply] at e
  exact le_antisymm (neg_nonneg.mp e) (hm' x hx)

theorem splitting : ToricSmoothSpec.splitting.{u} := by
  intro N _ hl σ hs
  have hq := ConeDual.quotientLattice hl σ
  have := hq.2
  refine ⟨hq,sharp hs.1,?_⟩
  let q := (spanLattice σ).mkQ
  obtain ⟨s,he⟩ := q.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (spanLattice σ).mkQ_surjective)
  have secq (x) : q (s x) = x := LinearMap.congr_fun he x
  let f : chartMonoid σ →+ (transverse σ × Character (N ⧸ spanLattice σ)) :=
    { toFun := fun m => (⟨restriction σ m.val, m.val,m.property,rfl⟩,m.val.comp s)
      map_zero' := by ext <;> rfl
      map_add' := by intros; ext <;> rfl }
  suffices Function.Bijective f from ⟨AddEquiv.ofBijective f this,fun _ => rfl⟩
  constructor
  · intro a b hab
    have h₁ : restriction σ a.val = restriction σ b.val := congrArg (fun z => z.1.val) hab
    have h₂ : a.val.comp s = b.val.comp s := congrArg Prod.snd hab
    apply Subtype.ext
    ext x
    have hx : x - s (q x) ∈ spanLattice σ := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change q _ = 0
      rw [map_sub,secq,sub_self]
    have eq : a.val (x - s (q x)) = b.val (x - s (q x)) :=
      LinearMap.congr_fun h₁ ⟨_,hx⟩
    rw [map_sub,map_sub,show a.val (s (q x)) = b.val (s (q x)) from
      LinearMap.congr_fun h₂ (q x)] at eq
    exact sub_left_injective.eq_iff.mp eq
  · rintro ⟨⟨_,m,hm,rfl⟩,g⟩
    let l := m + (g - m.comp s).comp q
    have agree (x : N) (hx : x ∈ spanLattice σ) : l x = m x := by
      have hz : q x = 0 := by
        change Submodule.Quotient.mk x = (0 : N ⧸ spanLattice σ)
        rwa [Submodule.Quotient.mk_eq_zero]
      simp [l,hz]
    have mem : l ∈ chartMonoid σ := by
      obtain ⟨r,w,hw⟩ := hs.1
      change m ∈ chartMonoid σ at hm
      rw [hw,testGenerators] at hm ⊢
      intro i
      rw [agree _ (hw.symm ▸ genSpan w i)]
      exact hm i
    refine ⟨⟨l,mem⟩,Prod.ext (Subtype.ext ?_) ?_⟩
    · change restriction σ l = restriction σ m
      ext x
      exact agree _ x.property
    · change l.comp s = g
      ext x
      simp [l,secq]

lemma fan_of_chart (hc : ToricSmoothSpec.chart.{u}) : ToricSmoothSpec.fan.{u} := by
  intro k _ N _ Δ A
  have h (σ) (hs : σ ∈ Δ) := hc k A.fan.1 (A.fan.2.1.2.1 _ hs)
  constructor
  · intro H σ hs
    have := A.immersion σ hs
    apply (h σ hs).mp
    rw [← A.over σ hs]
    infer_instance
  · intro H
    let U := ToricCharts.atlasCover A
    have : ∀ i, IsAffine (U.X i) := fun i => inferInstanceAs (IsAffine (chartSpec k i.val))
    apply HasRingHomProperty.of_source_openCover (P := @Smooth) U
    intro i
    apply (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp
    change Smooth (A.j _ i.property ≫ _)
    rw [A.over]
    exact (h _ i.property).mpr (H _ i.property)

def regularEquiv {n r s : ℕ} (b : Module.Basis (Fin n) ℤ N)
    (e : Fin r ⊕ Fin s ≃ Fin n) :
    chartMonoid (positiveSpan (fun j => b (e (.inl j)))) ≃+
      ((Fin r → ℕ) × (Fin s → ℤ)) := by
  let w := fun j => b (e (.inl j))
  let S := chartMonoid (positiveSpan w)
  have pos (m : S) (j) : 0 ≤ m.val (w j) := (testGenerators w _).mp m.property j
  let f : S →+ ((Fin r → ℕ) × (Fin s → ℤ)) :=
    { toFun := fun m => (fun j => (m.val (w j)).toNat,fun j => m.val (b (e (.inr j))))
      map_zero' := rfl
      map_add' := by
        intro a c
        refine Prod.ext (funext fun j => ?_) rfl
        exact Int.toNat_add (pos a j) (pos c j) }
  apply AddEquiv.ofBijective f
  constructor
  · intro a c h
    apply Subtype.ext
    apply b.ext
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl j =>
      have eq : (a.val (w j)).toNat = (c.val (w j)).toNat :=
        congrFun (congrArg Prod.fst h) j
      exact (Int.toNat_of_nonneg (pos a j)).symm.trans
        ((congrArg Int.ofNat eq).trans (Int.toNat_of_nonneg (pos c j)))
    | inr j => exact congrFun (congrArg Prod.snd h) j
  · rintro ⟨x,y⟩
    let g : Fin n → ℤ := fun i => Sum.elim (fun j => (x j : ℤ)) y (e.symm i)
    let m : Character N := b.constr ℤ g
    have hm (j) : m (w j) = x j := by simp [m,w,g]
    have mem : m ∈ S := (testGenerators w m).mpr fun j => by rw [hm]; simp
    refine ⟨⟨m,mem⟩,Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
    · change (m (w j)).toNat = x j
      simp [hm]
    · change m (b (e (.inr j))) = y j
      simp [m,g]

theorem coordinates : ToricSmoothSpec.coordinates.{u} := by
  classical
  rintro k _ N _ hl σ hs ⟨n,r,b,i,rfl⟩
  let T := {j : Fin n // j ∉ Set.range i}
  let s := Fintype.card T
  let e : Fin r ⊕ Fin s ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective i i.injective) (Fintype.equivFin T).symm).trans
      (Equiv.sumCompl (· ∈ Set.range i))
  refine ⟨r,s,?_,⟨AddMonoidAlgebra.domCongr k k (regularEquiv b e)⟩⟩
  rw [Module.finrank_eq_card_basis b, ← Fintype.card_congr e]
  simp

open AddMonoidAlgebra
section
variable {S : Type u} [AddCommMonoid S] (k : Type u) [Field k]

def cf (a : S) : AddMonoidAlgebra k S →ₗ[k] k where
  toFun f := f.coeff a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [AddCommMonoid S] in
lemma cf_single (a b : S) [DecidableEq S] :
    cf k a (single b 1) = if b = a then 1 else 0 := by
  exact Finsupp.single_apply

def origin (h : ∀ a b : S, a + b = 0 → a = 0) : AddMonoidAlgebra k S →ₐ[k] k :=
  AlgHom.ofLinearMap (cf k 0) (by exact Finsupp.single_eq_same) (by
    classical
    intro x y
    induction x using AddMonoidAlgebra.induction_on with
    | add x z hx hz => rw [add_mul,map_add,map_add,hx,hz,add_mul]
    | smul r x hx => rw [smul_mul_assoc,map_smul,map_smul,hx,smul_mul_assoc]
    | of a =>
      induction y using AddMonoidAlgebra.induction_on with
      | add x z hx hz => rw [mul_add,map_add,map_add,hx,hz,mul_add]
      | smul r x hx => rw [mul_smul_comm,map_smul,map_smul,hx,mul_smul_comm]
      | of b =>
        change cf k 0 (single a 1 * single b 1) = cf k 0 (single a 1) * cf k 0 (single b 1)
        rw [single_mul_single,one_mul,cf_single,cf_single,cf_single]
        by_cases ha : a = 0
        · simp [ha]
        simp [ha,mt (h a b) ha])

lemma kill_square (I : Ideal (AddMonoidAlgebra k S))
    (mem : ∀ f, f ∈ I ↔ f.coeff 0 = 0) {a : S} (ha : Atom a)
    (f : AddMonoidAlgebra k S) (hf : f ∈ I ^ 2) : cf k a f = 0 := by
  classical
  rw [pow_two] at hf
  refine Submodule.mul_induction_on (C := fun z => cf k a z = 0) hf ?_ ?_
  swap
  · intro x y hx hy; rw [map_add,hx,hy,add_zero]
  · intro x hx y hy
    change (x*y).coeff a = 0
    rw [coeff_mul]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    dsimp only
    split
    next e =>
      rcases ha.2 i j e with rfl|rfl
      · rw [(mem _).mp hx,zero_mul]
      · rw [(mem _).mp hy,mul_zero]
    rfl

lemma atom_basis (I : Ideal (AddMonoidAlgebra k S))
    (mem : ∀ f, f ∈ I ↔ f.coeff 0 = 0) :
    ∃ b : Module.Basis {a : S // Atom a} k I.Cotangent,
      ∀ a, ∃ x : I, x.val = single a.val 1 ∧ b a = I.toCotangent x := by
  classical
  have mon (a : S) (ha : a ≠ 0) : single a (1 : k) ∈ I :=
    (mem _).mpr (by simp [ha])
  let X : {a : S // Atom a} → I := fun a => ⟨_,mon a a.property.1⟩
  let q := I.toCotangent.restrictScalars k
  let v := fun a => q (X a)
  have li : LinearIndependent k v := by
    rw [linearIndependent_iff']
    intro t g h i hi
    have eq : q (∑ j ∈ t, g j • X j) = 0 := by rw [map_sum]; simpa [v] using h
    have hz := kill_square k I mem i.property _ ((I.toCotangent_eq_zero _).mp eq)
    change cf k i.val ((I.subtype.restrictScalars k) (∑ j ∈ t, g j • X j)) = 0 at hz
    rw [map_sum,map_sum,Finset.sum_eq_single_of_mem i hi] at hz
    · rw [map_smul,map_smul] at hz
      change g i • cf k i.val (single i.val 1) = 0 at hz
      simpa [cf_single] using hz
    · intro j _ hji
      rw [map_smul,map_smul]
      change g j • cf k i.val (single j.val 1) = 0
      simp [cf_single,show j.val ≠ i.val from mt Subtype.ext hji]
  have sp : ⊤ ≤ Submodule.span k (Set.range v) := by
    let R := AddMonoidAlgebra k S
    let p := (LinearMap.id (R := k) (M := R)) - (Algebra.linearMap k R).comp (cf k (0 : S))
    have pm (f) : p f ∈ I := by
      apply (mem _).mpr
      change cf k 0 (f - algebraMap k (AddMonoidAlgebra k S) (cf k 0 f)) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr Finsupp.single_eq_same.symm
    let d : R →ₗ[k] I := p.codRestrict (I.restrictScalars k) pm
    have fixed (x : I) : d x = x := by
      apply Subtype.ext
      change x.val - algebraMap k R (cf k 0 x.val) = x.val
      rw [show cf k 0 x.val = 0 from (mem _).mp x.property,map_zero,sub_zero]
    intro z _
    obtain ⟨x,rfl⟩ := I.toCotangent_surjective z
    change q x ∈ _
    rw [← fixed x]
    generalize (x : AddMonoidAlgebra k S) = f
    induction f using AddMonoidAlgebra.induction_on with
    | add a b ha hb => rw [map_add,map_add]; exact Submodule.add_mem _ ha hb
    | smul r a ha => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ ha
    | of a =>
      change q (d (single a 1)) ∈ _
      by_cases ha : a = 0
      · subst a
        have dz : d (single 0 1) = 0 := by
          apply Subtype.ext
          change single 0 1 - algebraMap k R (cf k 0 (single 0 1)) = (0 : AddMonoidAlgebra k S)
          simp only [cf_single,↓reduceIte,map_one]
          exact sub_self _
        rw [dz,map_zero]
        exact Submodule.zero_mem _
      let y : I := ⟨_,mon a ha⟩
      change q (d y) ∈ _
      rw [fixed]
      by_cases hat : Atom a
      · exact Submodule.subset_span ⟨⟨a,hat⟩,rfl⟩
      have de : ¬ ∀ x y, x+y = a → x = 0 ∨ y = 0 := fun h => hat ⟨ha,h⟩
      push Not at de
      obtain ⟨b,c,e,hb,hc⟩ := de
      have hz : q y = 0 := by
        apply (I.toCotangent_eq_zero _).mpr
        rw [pow_two]
        change single a 1 ∈ I * I
        simpa [single_mul_single,e] using Ideal.mul_mem_mul (mon b hb) (mon c hc)
      rw [hz]
      exact Submodule.zero_mem _
  exact ⟨Module.Basis.mk li sp,fun a => ⟨X a,rfl,Module.Basis.mk_apply _ _ _⟩⟩
end

theorem cotangent : ToricSmoothSpec.cotangent.{u} := by
  intro k _ N _ hl σ hs
  let f := origin k (sharp hs.1)
  have surj : Function.Surjective f := fun x => ⟨algebraMap k _ x,f.commutes x⟩
  exact ⟨RingHom.ker f,RingHom.ker_isMaximal_of_surjective f surj,
    fun _ => Iff.rfl,atom_basis k _ (fun _ => Iff.rfl)⟩

lemma chart_smooth_iff (k : Type u) [Field k] (σ : Set (RealSpace N)) :
    Smooth (chartOver k σ).hom ↔ Algebra.Smooth k (chartRing k σ) := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (chartRing k σ)))) ↔ _
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap

lemma full_smooth (k : Type u) [Field k] {n : ℕ} (b : Module.Basis (Fin n) ℤ N) :
    Smooth (chartOver k (positiveSpan b)).hom := by
  rw [chart_smooth_iff]
  let e : chartMonoid (positiveSpan b) ≃+ (Fin n → ℕ) :=
    (regularEquiv b (Equiv.sumEmpty _ (Fin 0))).trans AddEquiv.prodUnique
  let f : (Fin n →₀ ℕ) ≃+ (Fin n → ℕ) :=
    { Finsupp.equivFunOnFinite with map_add' := fun _ _ => rfl }
  let g : MvPolynomial (Fin n) k ≃ₐ[k] chartRing k (positiveSpan b) :=
    domCongr k k (f.trans e.symm)
  exact Algebra.Smooth.of_equiv g

lemma regular_smooth (k : Type u) [Field k] (h : Regular σ) :
    Smooth (chartOver k σ).hom := by
  classical
  obtain ⟨n,r,b,i,rfl⟩ := h
  let w := fun j => b (i j)
  let m : Character N := b.constr ℤ (fun j => if j ∈ Set.range i then (0 : ℤ) else 1)
  have hm (j) : m (b j) = if j ∈ Set.range i then 0 else 1 := by exact b.constr_basis ℤ _ _
  have hm' : m ∈ chartMonoid (positiveSpan b) := by
    apply (testGenerators _ _).mpr
    intro j
    rw [hm]
    split <;> simp
  have sub : positiveSpan w ⊆ positiveSpan b :=
    ConeDual.combSubset (v := toReal N ∘ w) (ConeDual.combCone (toReal N ∘ b))
      fun j => ConeDual.combMem _ (i j)
  have he (j) : extendCharacter N m (toReal N (b j)) =
      if j ∈ Set.range i then 0 else 1 := by
    change pairing _ _ = _
    rw [pairing_lattice,hm]
    split <;> simp
  have cut (x) (hx : x ∈ positiveSpan b) :
      extendCharacter N m x = 0 ↔ x ∈ positiveSpan w := by
    constructor
    · obtain ⟨a,ha,rfl⟩ := hx
      intro hz
      simp only [map_sum,map_smul,he,smul_eq_mul] at hz
      have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (ha j) (show (0 : ℝ) ≤ if j ∈ Set.range i then 0 else 1 by
          split <;> simp))).mp hz
      apply (ConeDual.combCone (toReal N ∘ w)).sum
      intro j hj
      by_cases hj' : j ∈ Set.range i
      · obtain ⟨l,rfl⟩ := hj'
        exact (ConeDual.combCone (toReal N ∘ w)).scale (ha _) (ConeDual.combMem _ l)
      · have ha' : a j = 0 := by simpa [hj'] using hz' j hj
        rw [ha',zero_smul]
        exact (ConeDual.combCone _).zero
    · rintro ⟨a,ha,rfl⟩
      simp [w,map_sum,he]
  have op := (ToricCharts.exposed k ⟨n,b,rfl⟩ sub ⟨m,hm'⟩ cut).1
  have := full_smooth k b
  rw [← ToricCharts.faceMap_over k sub]
  infer_instance

lemma transverse_smooth (k : Type u) [Field k] (hl : IsLattice N) (hs : IsCone σ)
    (h : Smooth (chartOver k σ).hom) :
    Algebra.FormallySmooth k (MonoidRing k (transverse σ)) := by
  obtain ⟨e,_⟩ := (splitting hl hs).2.2
  have := (chart_smooth_iff k σ).mp h
  let S := transverse σ
  let M := Character (N ⧸ spanLattice σ)
  let E := domCongr k k e
  have : Algebra.FormallySmooth k (AddMonoidAlgebra k (S × M)) :=
    Algebra.FormallySmooth.of_equiv E
  let p := mapDomainAlgHom k k (AddMonoidHom.fst S M)
  let i := mapDomainAlgHom k k (AddMonoidHom.inl S M)
  have pi : p.comp i = AlgHom.id k _ := by
    ext x
    simp [p,i]
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI f
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_lift I ⟨2,hI⟩ (f.comp p)
  exact ⟨g.comp i,by rw [← AlgHom.comp_assoc,hg,AlgHom.comp_assoc,pi,AlgHom.comp_id]⟩

section
variable {S : Type u} [AddCommMonoid S] [IsCancelAdd S] (k : Type u) [Field k]
  (h : ∀ a b : S, a + b = 0 → a = 0)

omit [IsCancelAdd S] in
lemma atom_leibniz {a : S} (ha : Atom a) (x y : AddMonoidAlgebra k S) :
    cf k a (x*y) = cf k 0 x * cf k a y + cf k 0 y * cf k a x := by
  classical
  induction x using AddMonoidAlgebra.induction_on with
  | add x z hx hz => simp only [add_mul,map_add,hx,hz,mul_add]; abel
  | smul r x hx => rw [smul_mul_assoc,map_smul,map_smul,map_smul,hx,smul_add,
      smul_mul_assoc,mul_smul_comm]
  | of i =>
    induction y using AddMonoidAlgebra.induction_on with
    | add x z hx hz => simp only [mul_add,map_add,hx,hz,add_mul]; abel
    | smul r x hx => rw [mul_smul_comm,map_smul,map_smul,map_smul,hx,smul_add,
        smul_mul_assoc,mul_smul_comm]
    | of j =>
      change cf k a (single i 1 * single j 1) =
        cf k 0 (single i 1) * cf k a (single j 1) + cf k 0 (single j 1) * cf k a (single i 1)
      rw [single_mul_single,one_mul]
      by_cases hi : i = 0
      · simp [hi,cf_single,Ne.symm ha.1]
      by_cases hj : j = 0
      · simp [hj,cf_single,Ne.symm ha.1]
      have ne : i+j ≠ a := fun e => (ha.2 _ _ e).elim hi hj
      simp [cf_single,hi,hj,ne]

include h in
omit [IsCancelAdd S] in
lemma lift_atom [Algebra.FormallySmooth k (AddMonoidAlgebra k S)] {a : S} (ha : Atom a) :
    ∃ D : Derivation k (AddMonoidAlgebra k S) (AddMonoidAlgebra k S),
      ∀ x, cf k 0 (D x) = cf k a x := by
  let R := AddMonoidAlgebra k S
  let f := origin k h
  let _ : Module R k := Module.compHom k f.toRingHom
  let d : Derivation k R k :=
    { cf k a with
      map_one_eq_zero' := by
        classical
        change cf k a (single 0 1) = 0
        simp [cf_single,Ne.symm ha.1]
      leibniz' := atom_leibniz k ha }
  let p : R →ₗ[R] k :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun x y => map_mul f x y }
  have surj : Function.Surjective p := fun x => ⟨algebraMap k R x,f.commutes x⟩
  obtain ⟨l,hl⟩ := Module.projective_lifting_property p d.liftKaehlerDifferential surj
  refine ⟨l.compDer (KaehlerDifferential.D k R),fun x => ?_⟩
  exact (LinearMap.congr_fun hl _).trans (d.liftKaehlerDifferential_comp_D x)

include h in
/-- Lift the coefficient derivation at the origin and take the diagonal coefficient
of χᵃD. The Leibniz rule makes this coefficient additive on the monoid. -/
lemma atom_coordinate [Algebra.FormallySmooth k (AddMonoidAlgebra k S)]
    {a : S} (ha : Atom a) [DecidableEq S] :
    ∃ f : S →+ k, ∀ b, Atom b → f b = if b = a then 1 else 0 := by
  obtain ⟨D,hD⟩ := lift_atom k h ha
  let X (b : S) := single b (1 : k)
  let F (b : S) := (X a * D (X b)).coeff b
  have add (x y) : F (x+y) = F x + F y := by
    have eq : X (x+y) = X x * X y := by simp [X,single_mul_single]
    unfold F
    rw [eq,D.leibniz,smul_eq_mul,smul_eq_mul,mul_add,mul_left_comm (X a) (X x),
      mul_left_comm (X a) (X y),coeff_add,Finsupp.add_apply]
    rw [show (X x * (X a * D (X y))).coeff (x+y) = (X a * D (X y)).coeff y from
      (coeff_single_mul_add _ _ _ _).trans (one_mul _),add_comm x y,
      show (X y * (X a * D (X x))).coeff (y+x) = (X a * D (X x)).coeff x from
      (coeff_single_mul_add _ _ _ _).trans (one_mul _),add_comm]
  refine ⟨⟨⟨F,by change (X a * D 1).coeff 0 = 0; simp⟩,add⟩,?_⟩
  intro b hb
  change (single a 1 * D (X b)).coeff b = _
  by_cases he : b = a
  · subst b
    have eq := coeff_single_mul_add (D (X a)) 1 a 0
    rw [add_zero,one_mul] at eq
    rw [eq]
    exact (hD _).trans (cf_single k a a)
  · simp only [he,↓reduceIte]
    apply coeff_single_mul_of_forall_add_ne
    intro d e
    have hd := (hb.2 _ _ e).resolve_left ha.1
    exact he (by simpa [hd] using e.symm)
end

lemma extend_add {M G : Type u} [AddCommGroup M] [AddCommGroup G] {S : AddSubmonoid M}
    (gen : ∀ m : M, ∃ a ∈ S, ∃ b ∈ S, m = a - b) (f : S →+ G) :
    ∃ F : M →+ G, ∀ x : S, F x.val = f x := by
  choose a ha b hb he using gen
  let g (x : M) := f ⟨a x,ha x⟩ - f ⟨b x,hb x⟩
  have spec (x : M) (c d : S) (e : x = c.val - d.val) : g x = f c - f d := by
    have h : (⟨a x,ha x⟩ : S) + d = c + ⟨b x,hb x⟩ :=
      Subtype.ext (sub_eq_sub_iff_add_eq_add.mp ((he x).symm.trans e))
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [← map_add,← map_add,h]
  have lift (x : S) : g x.val = f x := by
    simpa using spec x.val x 0 (by simp)
  refine ⟨⟨⟨g,(lift 0).trans (map_zero f)⟩,?_⟩,lift⟩
  intro x y
  change g (x+y) = g x + g y
  rw [show g (x+y) = _ from spec (x+y) (⟨a x,ha x⟩ + ⟨a y,ha y⟩)
    (⟨b x,hb x⟩ + ⟨b y,hb y⟩) (by
      change x+y = a x + a y - (b x + b y)
      rw [add_sub_add_comm,← he,← he]),map_add,map_add,add_sub_add_comm]

/-- In positive characteristic every coefficient of a relation is divisible by
the characteristic. Torsion freeness lets us divide and descend. -/
lemma integral_independence {ι M : Type u} [AddCommGroup M] [Module.IsTorsionFree ℤ M]
    (k : Type u) [Field k] (v : ι → M)
    (sep : ∀ i, ∃ f : M →+ k, f (v i) = 1 ∧ ∀ j, j ≠ i → f (v j) = 0) :
    LinearIndependent ℤ v := by
  classical
  rw [linearIndependent_iff']
  intro s g h i hi
  let p := ringChar k
  have dvd (g : ι → ℤ) (h : ∑ j ∈ s, g j • v j = 0) (j) (hj : j ∈ s) :
      (p : ℤ) ∣ g j := by
    obtain ⟨f,hf,hf'⟩ := sep j
    apply (CharP.intCast_eq_zero_iff k p _).mp
    have e := congrArg f h
    rw [map_sum,map_zero,Finset.sum_eq_single_of_mem j hj] at e
    · simpa [map_zsmul,hf,zsmul_eq_mul] using e
    · intro l _ hl
      rw [map_zsmul,hf' l hl,smul_zero]
  rcases CharP.char_is_prime_or_zero k p with hp|hp
  case inr => simpa [hp] using dvd g h i hi
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  generalize hn : (g i).natAbs = n
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    let b := fun j => g j / (p : ℤ)
    have eq (j) (hj : j ∈ s) : (p : ℤ) * b j = g j :=
      Int.mul_ediv_cancel' (dvd g h j hj)
    have hb : ∑ j ∈ s, b j • v j = 0 := by
      apply (smul_eq_zero.mp (show (p : ℤ) • (∑ j ∈ s, b j • v j) = 0 from ?_)).resolve_left p0
      rw [Finset.smul_sum,← h]
      exact Finset.sum_congr rfl fun j hj => by rw [← mul_smul,eq j hj]
    rw [← eq i hi] at hn ⊢
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hn
    by_cases hz : b i = 0
    · rw [hz,mul_zero]
    have lt : (b i).natAbs < n := by
      rw [← hn]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hz) hp.one_lt
    rw [ih _ lt b hb rfl,mul_zero]

lemma atom_induction (hs : RationalPolyhedral σ) (P : transverse σ → Prop)
    (zero : P 0) (atom : ∀ a, Atom a → P a)
    (add : ∀ a b, P a → P b → P (a+b)) (a : transverse σ) : P a := by
  obtain ⟨r,w,rfl⟩ := hs
  let S := transverse (positiveSpan w)
  let W (x : S) (i : Fin r) := x.val ⟨_,genSpan w i⟩
  let d (x : S) := ∑ i, W x i
  have nonneg (x : S) (i) : 0 ≤ W x i := by
    rcases x with ⟨_,m,hm,rfl⟩
    exact (testGenerators w m).mp hm i
  have pos (x : S) (hx : x ≠ 0) : 0 < d x := by
    have nn : 0 ≤ d x := Finset.sum_nonneg fun i _ => nonneg x i
    by_contra! hz
    have e := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun i _ => nonneg x i)).mp (le_antisymm hz nn)
    rcases x with ⟨_,m,hm,rfl⟩
    have neg : -m ∈ chartMonoid (positiveSpan w) := by
      apply (testGenerators w _).mpr
      intro i
      rw [LinearMap.neg_apply,show m (w i) = 0 from e i (Finset.mem_univ _),neg_zero]
    exact hx (sharp ⟨r,w,rfl⟩ _ ⟨_, -m,neg,rfl⟩ (Subtype.ext (by
      change restriction _ m + restriction _ (-m) = 0
      rw [map_neg,add_neg_cancel])))
  generalize hn : (d a).toNat = n
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases ha : a = 0
    · rwa [ha]
    by_cases ht : Atom a
    · exact atom a ht
    have de : ¬ ∀ x y, x+y = a → x = 0 ∨ y = 0 := fun h => ht ⟨ha,h⟩
    push Not at de
    obtain ⟨x,y,rfl,hx,hy⟩ := de
    have eq : d (x+y) = d x + d y := Finset.sum_add_distrib
    have px := pos x hx
    have py := pos y hy
    exact add _ _ (ih _ (show (d x).toNat < n by omega) x rfl)
      (ih _ (show (d y).toNat < n by omega) y rfl)

abbrev Atoms (σ : Set (RealSpace N)) := {a : transverse σ // Atom a}
section
variable {G J : Type u} [AddCommGroup G]
  (e : chartMonoid σ ≃+ (transverse σ × G)) (b : Module.Basis J ℤ G)

def generators : Atoms σ ⊕ J → Character N :=
  Sum.elim (fun a => (e.symm (a.val,0)).val) (fun j => (e.symm (0,b j)).val)

lemma independent (k : Type u) [Field k] (hl : IsLattice N) (hs : IsCone σ)
    (h : Smooth (chartOver k σ).hom) :
    LinearIndependent ℤ (generators e b) := by
  classical
  have := transverse_smooth k hl hs h
  apply integral_independence k
  have gen := (TOR01.monoid hl hs).2.2
  rintro (a|j)
  · obtain ⟨d,hd⟩ := atom_coordinate (S := transverse σ) k (sharp hs.1) a.property
    let f := (d.comp (AddMonoidHom.fst _ G)).comp e.toAddMonoidHom
    obtain ⟨F,hF⟩ := extend_add gen f
    have ev (x : transverse σ) (y : G) : F (e.symm (x,y)).val = d x := by
      rw [hF]
      change d (e (e.symm (x,y))).1 = _
      rw [e.apply_symm_apply]
    refine ⟨F,?_,?_⟩
    · exact (ev _ _).trans (by simp [hd _ a.property])
    · rintro (c|l) ne
      · have nc : c.val ≠ a.val := fun he => ne (congrArg Sum.inl (Subtype.ext he))
        exact (ev _ _).trans (by simp [hd _ c.property,nc])
      · exact (ev _ _).trans (map_zero _)
  · let d := (Int.castRingHom k).toAddMonoidHom.comp (b.coord j).toAddMonoidHom
    let f := (d.comp (AddMonoidHom.snd (transverse σ) G)).comp e.toAddMonoidHom
    obtain ⟨F,hF⟩ := extend_add gen f
    have ev (x : transverse σ) (y : G) : F (e.symm (x,y)).val = d y := by
      rw [hF]
      change d (e (e.symm (x,y))).2 = _
      rw [e.apply_symm_apply]
    refine ⟨F,?_,?_⟩
    · exact (ev _ _).trans (by simp [d])
    · rintro (c|l) ne
      · exact (ev _ _).trans (map_zero _)
      · have nl : l ≠ j := fun he => ne (congrArg Sum.inr he)
        exact (ev _ _).trans (by simp [d,Ne.symm nl])

include b in
lemma monoid_induction (hs : IsCone σ) (P : Character N → Prop)
    (zero : P 0) (atom : ∀ a, P (generators e b (.inl a)))
    (unit : ∀ g : G, P (e.symm (0,g)).val)
    (add : ∀ x y, P x → P y → P (x+y)) (m : chartMonoid σ) : P m.val := by
  obtain ⟨⟨x,y⟩,rfl⟩ := e.symm.surjective m
  have hx : P (e.symm (x,0)).val := by
    apply atom_induction hs.1 (fun z => P (e.symm (z,0)).val) _ _ _ x
    · change P (e.symm 0).val
      rw [map_zero]
      exact zero
    · exact fun a ha => atom ⟨a,ha⟩
    · intro a c ha hc
      have eq : (a+c,(0 : G)) = (a,0) + (c,0) := by simp
      rw [eq,map_add]
      exact add _ _ ha hc
  rw [show (x,y) = (x,0) + (0,y) by simp,map_add]
  exact add _ _ hx (unit y)

lemma span_generators (hl : IsLattice N) (hs : IsCone σ) :
    ⊤ ≤ Submodule.span ℤ (Set.range (generators e b)) := by
  let L := Submodule.span ℤ (Set.range (generators e b))
  let f : G →+ Character N := (chartMonoid σ).subtype.comp
    (e.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _))
  have full : ⊤ ≤ L.comap f.toIntLinearMap := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact show f (b j) ∈ L from Submodule.subset_span ⟨Sum.inr j,rfl⟩
  have inc : ∀ x : chartMonoid σ, x.val ∈ L :=
    monoid_induction e b hs (· ∈ L) L.zero_mem
      (fun a => Submodule.subset_span ⟨Sum.inl a,rfl⟩)
      (fun g => full (Submodule.mem_top (x := g))) (fun _ _ => L.add_mem)
  intro x _
  obtain ⟨a,ha,c,hc,rfl⟩ := (TOR01.monoid hl hs).2.2 x
  exact L.sub_mem (inc ⟨a,ha⟩) (inc ⟨c,hc⟩)
end

lemma cone_antitone (hl : IsLattice N) {τ : Set (RealSpace N)} (ht : RationalPolyhedral τ)
    (h : chartMonoid τ ≤ chartMonoid σ) : σ ⊆ τ := by
  obtain ⟨s,hs⟩ := ConeDual.inequalities hl ht
  intro x hx
  exact (hs x).mpr fun m hm => h (show m ∈ chartMonoid τ from
    fun y hy => (hs y).mp hy m hm) x hx

section
variable {G J : Type u} [AddCommGroup G]
  (e : chartMonoid σ ≃+ (transverse σ × G)) (b : Module.Basis J ℤ G)
  (c : Module.Basis (Atoms σ ⊕ J) ℤ (Character N))
  (hc : ∀ i, c i = generators e b i)
include hc

lemma orthant (hs : IsCone σ) [Fintype (Atoms σ ⊕ J)] (m : Character N) :
    m ∈ chartMonoid σ ↔ ∀ a, 0 ≤ c.repr m (Sum.inl a) := by
  classical
  let f : G →+ Character N := (chartMonoid σ).subtype.comp
    (e.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _))
  constructor
  · intro hm a
    have eq : (c.coord (.inl a)).comp f.toIntLinearMap = 0 := by
      apply b.ext
      intro j
      change c.repr (generators e b (.inr j)) (.inl a) = 0
      rw [← hc]
      simp
    refine monoid_induction e b hs (fun x => 0 ≤ c.repr x (.inl a))
      (by simp) ?_ ?_ ?_ ⟨m,hm⟩
    · intro d
      rw [← hc]
      simp [Finsupp.single_apply]
      split <;> simp
    · intro g
      exact le_of_eq (LinearMap.congr_fun eq g).symm
    · intro x y hx hy
      rw [map_add,Finsupp.add_apply]
      exact add_nonneg hx hy
  · intro h
    rw [← c.sum_repr m]
    apply AddSubmonoid.sum_mem
    rintro (a|j) _
    · rw [hc,← Int.toNat_of_nonneg (h a),natCast_zsmul]
      exact (chartMonoid σ).nsmul_mem (e.symm (a.val,0)).property _
    · rw [hc]
      change _ • f (b j) ∈ _
      rw [← map_zsmul]
      exact (e.symm _).property

lemma basis_regular (hl : IsLattice N) (hs : IsCone σ) : Regular σ := by
  classical
  have := hl.1
  have := hl.2
  have := Module.Finite.finite_basis c
  have : Finite (Atoms σ) := Finite.of_injective
    (Sum.inl : Atoms σ → Atoms σ ⊕ J) Sum.inl_injective
  let _ := Fintype.ofFinite (Atoms σ)
  let _ := Fintype.ofFinite (Atoms σ ⊕ J)
  let d := c.dualBasis.map (Module.evalEquiv ℤ N).symm
  have eval (a : Atoms σ) (m : Character N) : m (d (.inl a)) = c.repr m (.inl a) := by
    have eq := (Module.evalEquiv ℤ N).apply_symm_apply (c.dualBasis (.inl a))
    exact (DFunLike.congr_fun eq m).trans (c.dualBasis_apply _ m)
  let v := Fintype.equivFin (Atoms σ)
  let t := Fintype.equivFin (Atoms σ ⊕ J)
  let i := (v.symm.toEmbedding.trans (Function.Embedding.inl)).trans t.toEmbedding
  refine ⟨_,_,d.reindex t,i,?_⟩
  let w := fun j => d (.inl (v.symm j))
  have hw : (fun j => (d.reindex t) (i j)) = w := by
    funext j
    change (d.reindex t) (t (.inl (v.symm j))) = _
    rw [Module.Basis.reindex_apply,t.symm_apply_apply]
  rw [hw]
  have eq : chartMonoid σ = chartMonoid (positiveSpan w) := by
    ext m
    rw [orthant e b c hc hs m,testGenerators]
    simp only [w,eval]
    exact v.symm.surjective.forall
  exact Set.Subset.antisymm (cone_antitone hl ⟨_,w,rfl⟩ eq.ge)
    (cone_antitone hl hs.1 eq.le)
end

lemma smooth_regular (k : Type u) [Field k] (hl : IsLattice N) (hs : IsCone σ)
    (h : Smooth (chartOver k σ).hom) : Regular σ := by
  classical
  obtain ⟨⟨hf,hr⟩,_,e,_⟩ := splitting hl hs
  let b := (Module.Free.chooseBasis ℤ (N ⧸ spanLattice σ)).dualBasis
  let c := Module.Basis.mk (independent e b k hl hs h) (span_generators e b hl hs)
  exact basis_regular e b c (Module.Basis.mk_apply _ _) hl hs

/-- The transverse cotangent basis has the rank of the saturated span. -/
lemma transverse_rank (k : Type u) [Field k] (hl : IsLattice N) (hs : IsCone σ)
    (h : Smooth (chartOver k σ).hom) :
    Finite (Atoms σ) ∧ Nat.card (Atoms σ) = Module.finrank ℤ (spanLattice σ) := by
  classical
  have := hl.1
  have := hl.2
  obtain ⟨⟨hf,hr⟩,_,e,_⟩ := splitting hl hs
  let q := Module.Free.chooseBasis ℤ (N ⧸ spanLattice σ)
  let b := q.dualBasis
  let c := Module.Basis.mk (independent e b k hl hs h) (span_generators e b hl hs)
  have := Module.Finite.finite_basis c
  have fin : Finite (Atoms σ) := Finite.of_injective
    (Sum.inl : Atoms σ → Atoms σ ⊕ Module.Free.ChooseBasisIndex ℤ (N ⧸ spanLattice σ))
    Sum.inl_injective
  let _ := Fintype.ofFinite (Atoms σ)
  refine ⟨fin,?_⟩
  have eq := (spanLattice σ).finrank_quotient_add_finrank
  rw [Module.finrank_eq_card_basis q,
    Module.finrank_eq_card_basis (c.dualBasis.map (Module.evalEquiv ℤ N).symm),
    Fintype.card_sum,add_comm] at eq
  rw [Nat.card_eq_fintype_card]
  exact (Nat.add_right_cancel eq).symm

theorem chart : ToricSmoothSpec.chart.{u} := by
  intro k _ N _ hl σ hs
  exact ⟨smooth_regular k hl hs,regular_smooth k⟩

theorem fan : ToricSmoothSpec.fan.{u} := fan_of_chart chart
end GeoVolumeTwo.ToricSmooth
