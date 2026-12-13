import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaEnlargement
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
noncomputable section
namespace GeoVolumeTwo.EtaEnlargement

open TopologicalSpace

variable {X : Scheme.{u}} {U V W : X.Opens}

/-- A finite family of common principal opens on an affine intersection. -/
structure Refinement (U V : X.Opens) where
  ι : Type u
  fin : Fintype ι
  left : ι → Γ(X, U)
  right : ι → Γ(X, V)
  agree : ∀ i, X.basicOpen (left i) = X.basicOpen (right i)
  cover : ∀ x ∈ U ⊓ V, ∃ i, x ∈ X.basicOpen (left i)

attribute [instance] Refinement.fin

theorem existsRefinement (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : IsCompact ((U ⊓ V : X.Opens) : Set X)) : Nonempty (Refinement U V) := by
  classical
  choose f g he hm using fun x : ↥(U ⊓ V : X.Opens) =>
    exists_basicOpen_le_affine_inter hU hV x.val x.property
  obtain ⟨t, ht⟩ := h.elim_finite_subcover (fun i => (X.basicOpen (f i) : Set X))
    (fun i => (X.basicOpen (f i)).2) (fun x hx => Set.mem_iUnion_of_mem ⟨x, hx⟩ (hm _))
  refine ⟨⟨t, inferInstance, fun i => f i.val, fun i => g i.val, fun i => he i.val, ?_⟩⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ht hx)
  exact ⟨⟨i, hi⟩, hxi⟩

/-- The same cover witnesses the unit equation on every affine subopen,
including empty subopens and all principal triple refinements. -/
theorem Refinement.unitEquation (P : Refinement U V) (hW : IsAffineOpen W)
    (e : W ≤ U ⊓ V) :
    ∃ c : P.ι → Γ(X, W), ∑ i, c i *
      X.presheaf.map (homOfLE (e.trans inf_le_left)).op (P.left i) = 1 := by
  let v : P.ι → Γ(X, W) := fun i =>
    X.presheaf.map (homOfLE (e.trans inf_le_left)).op (P.left i)
  change ∃ c : P.ι → Γ(X, W), ∑ i, c i * v i = 1
  rw [← Ideal.mem_span_range_iff_exists_fun, ← Ideal.eq_top_iff_one,
    ← hW.self_le_iSup_basicOpen_iff]
  intro x hx
  obtain ⟨i, hi⟩ := P.cover x (e hx)
  refine Opens.mem_iSup.mpr ⟨⟨v i, i, rfl⟩, ?_⟩
  change x ∈ X.basicOpen (v i)
  unfold v
  rw [Scheme.basicOpen_res]
  exact ⟨hx, hi⟩

theorem Refinement.le_inter (P : Refinement U V) (i : P.ι) :
    X.basicOpen (P.left i) ≤ U ⊓ V :=
  le_inf (X.basicOpen_le _) ((P.agree i).le.trans (X.basicOpen_le _))

theorem Refinement.triple_le (P : Refinement U V) (Q : Refinement U W)
    (i : P.ι) (j : Q.ι) :
    X.basicOpen (P.left i * Q.left j) ≤ V ⊓ W := by
  rw [Scheme.basicOpen_mul]
  exact inf_le_inf ((P.le_inter i).trans inf_le_right) ((Q.le_inter j).trans inf_le_right)

theorem Refinement.tripleEquation (P : Refinement U V) (Q : Refinement U W)
    (D : Refinement V W) (hU : IsAffineOpen U) (i : P.ι) (j : Q.ι) :
    ∃ c : D.ι → Γ(X, X.basicOpen (P.left i * Q.left j)), ∑ k, c k *
      X.presheaf.map (homOfLE ((P.triple_le Q i j).trans inf_le_left)).op (D.left k) = 1 :=
  D.unitEquation (hU.basicOpen _) (P.triple_le Q i j)

theorem existsPairData [X.IsSeparated] (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    ∃ P : Refinement U V, ∃ c : P.ι → Γ(X, U ⊓ V), ∑ i, c i *
      X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op (P.left i) = 1 := by
  have h := hU.inf hV
  obtain ⟨P⟩ := existsRefinement hU hV h.isCompact
  exact ⟨P, P.unitEquation h le_rfl⟩

section Coefficients
variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  {s : Set B}

/-- A polynomial expression uses only finitely many coefficients. -/
theorem finiteCoefficients {b : B} (hb : b ∈ Algebra.adjoin R s) :
    ∃ t : Finset R, ∀ C : Subalgebra ℤ B, s ⊆ C →
      (∀ r ∈ t, algebraMap R B r ∈ C) → b ∈ C := by
  classical
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact ⟨∅, fun _ hs _ => hs hx⟩
  | algebraMap r => exact ⟨{r}, fun _ _ h => h r (by simp)⟩
  | add x y _ _ hx hy =>
    obtain ⟨t, ht⟩ := hx
    obtain ⟨u, hu⟩ := hy
    exact ⟨t ∪ u, fun C hs h => C.add_mem
      (ht C hs fun r hr => h r (Finset.mem_union_left _ hr))
      (hu C hs fun r hr => h r (Finset.mem_union_right _ hr))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨t, ht⟩ := hx
    obtain ⟨u, hu⟩ := hy
    exact ⟨t ∪ u, fun C hs h => C.mul_mem
      (ht C hs fun r hr => h r (Finset.mem_union_left _ hr))
      (hu C hs fun r hr => h r (Finset.mem_union_right _ hr))⟩

end Coefficients

section Localization
variable {A B : Type u} [CommRing A] [CommRing B]

/-- Fractions with numerators from the chart form a subring after pulling
back along the localization map of the overlap. -/
def cleared (f : A →+* B) (r : A) : Subring B where
  carrier := {b | ∃ a n, f a = f r ^ (n : ℕ) * b}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  neg_mem' := by
    rintro b ⟨a, n, h⟩
    exact ⟨-a, n, by rw [map_neg, h, mul_neg]⟩
  add_mem' := by
    rintro b c ⟨a, n, ha⟩ ⟨d, m, hd⟩
    refine ⟨r ^ m * a + r ^ n * d, n + m, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ha, hd, pow_add, mul_add]
    congr 1 <;> ac_rfl
  mul_mem' := by
    rintro b c ⟨a, n, ha⟩ ⟨d, m, hd⟩
    exact ⟨a * d, n + m, by rw [map_mul, ha, hd, pow_add]; ac_rfl⟩

/-- Descend a principal chart identification. The original chart map need
only be injective after localization. The generators from the other chart
must have cleared expressions over the smaller chart. -/
theorem descendPrincipal (f : A →+* B) (A₀ : Subalgebra ℤ A) (B₀ : Subalgebra ℤ B)
    (g : A₀ →+* B₀) (comm : ∀ a : A₀, (g a : B) = f a) (r : A₀)
    (hinj : Function.Injective (Localization.awayMap f (r : A)))
    (s : Set B) (hgen : B₀.toSubring ≤ Subring.closure (Set.range (f.comp A₀.val.toRingHom) ∪ s))
    (hexpr : ∀ b ∈ s, ∃ (a : A₀) (n : ℕ), f a = f r ^ n * b) :
    Function.Bijective (Localization.awayMap g r) := by
  constructor
  · apply Localization.awayMap_injective_iff.mpr
    intro a ha
    have hz : f a = 0 := by rw [← comm, ha]; rfl
    obtain ⟨n, hn⟩ := Localization.awayMap_injective_iff.mp hinj _ hz
    exact ⟨n, Subtype.ext hn⟩
  · apply Localization.awayMap_surjective_iff.mpr
    have hle : B₀.toSubring ≤ cleared (f.comp A₀.val.toRingHom) r := by
      refine hgen.trans (Subring.closure_le.mpr ?_)
      rintro b (⟨a, rfl⟩ | hb)
      · exact ⟨a, 0, by simp⟩
      · exact hexpr b hb
    intro b
    obtain ⟨a, n, ha⟩ := hle (show b.val ∈ B₀.toSubring from b.property)
    refine ⟨a, n, Subtype.ext ?_⟩
    change (g a : B) = (g r : B) ^ n * b.val
    rw [comm, comm]
    exact ha

end Localization

/-- Two descriptions of a common localization give an isomorphism on
localizing the comparison map. -/
theorem awayMapBijective {A B L : Type u} [CommRing A] [CommRing B] [CommRing L]
    [Algebra A L] [Algebra B L] (f : A →+* B) (r : A)
    [IsLocalization.Away r L] [IsLocalization.Away (f r) L]
    (h : ∀ a, algebraMap B L (f a) = algebraMap A L a) :
    Function.Bijective (Localization.awayMap f r) := by
  constructor
  · apply Localization.awayMap_injective_iff.mpr
    intro a ha
    have e : algebraMap A L a = algebraMap A L 0 := by rw [← h, ha, map_zero, map_zero]
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq r e
    exact ⟨n, by simpa using hn⟩
  · apply Localization.awayMap_surjective_iff.mpr
    intro b
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r (algebraMap B L b)
    have e : algebraMap B L (f a) = algebraMap B L (f r ^ n * b) := by
      rw [map_mul, map_pow, h, h, mul_comm, ha]
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (f r) e
    exact ⟨r ^ m * a, m+n, by rw [map_mul, map_pow, hm, pow_add, mul_assoc]⟩

theorem restrictionAwayBijective (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ U) (r : Γ(X, U)) (hr : X.basicOpen r ≤ V) :
    Function.Bijective (Localization.awayMap (X.presheaf.map (homOfLE e).op).hom r) := by
  let f := (X.presheaf.map (homOfLE e).op).hom
  let := (X.presheaf.map (homOfLE hr).op).hom.toAlgebra
  have h₁ := hU.isLocalization_basicOpen r
  have h₂ := hV.isLocalization_of_eq_basicOpen (f r) (homOfLE hr) (by
    change X.basicOpen r = X.basicOpen (X.presheaf.map (homOfLE e).op r)
    rw [Scheme.basicOpen_res, inf_eq_right.mpr hr])
  apply awayMapBijective (L := Γ(X, X.basicOpen r)) f r
  intro a
  change X.presheaf.map (homOfLE hr).op (X.presheaf.map (homOfLE e).op a) =
    X.presheaf.map (homOfLE (X.basicOpen_le r)).op a
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

section Charts
variable {R : Type u} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R))

def chartMap (U : X.Opens) : R →+* Γ(X, U) :=
  (f.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

theorem chartMap_finiteType [LocallyOfFiniteType f] (hU : IsAffineOpen U) :
    (chartMap f U).FiniteType :=
  (f.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
    (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2)

structure ChartData where
  charts : Set X.affineOpens
  finite : charts.Finite
  cover : (⊤ : X.Opens) = ⨆ i ∈ charts, i.val
  gens : ∀ i : charts, Finset Γ(X, i.val.val)
  generate : ∀ i : charts, let := (chartMap f i.val.val).toAlgebra
                          Algebra.adjoin R (gens i : Set Γ(X, i.val.val)) = ⊤
  pair : ∀ i j : charts, Refinement i.val.val j.val.val
  coeff : ∀ i j : charts, (pair i j).ι → Γ(X, i.val.val ⊓ j.val.val)
  equation : ∀ i j : charts, ∑ a, coeff i j a *
      X.presheaf.map (homOfLE (inf_le_left : i.val.val ⊓ j.val.val ≤ i.val.val)).op
        ((pair i j).left a) = 1

theorem existsChartData [IsSeparated f] [QuasiCompact f] [LocallyOfFiniteType f] :
    Nonempty (ChartData f) := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from f]
    infer_instance
  obtain ⟨s, hs, he⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens
    (X := X) (U := ⊤) |>.mp isCompact_univ
  choose g hg using fun i : s => (chartMap_finiteType f i.val.property).1
  choose p c hc using fun i j : s => existsPairData i.val.property j.val.property
  exact ⟨⟨s, hs, he, g, hg, p, c, hc⟩⟩

end Charts

theorem pushoutGenerates {R A B P D : CommRingCat.{u}} {f : R ⟶ A} {g : R ⟶ B}
    {i : A ⟶ P} {j : B ⟶ P} (sq : IsPushout f g i j) (q : P ⟶ D)
    (hq : Function.Surjective q) (C : Subring D)
    (hl : ∀ a, q (i a) ∈ C) (hr : ∀ b, q (j b) ∈ C) (d : D) : d ∈ C := by
  let l : A ⟶ CommRingCat.of C := CommRingCat.ofHom ((i ≫ q).hom.codRestrict C hl)
  let r : B ⟶ CommRingCat.of C := CommRingCat.ofHom ((j ≫ q).hom.codRestrict C hr)
  let k : CommRingCat.of C ⟶ D := CommRingCat.ofHom C.subtype
  have lk : l ≫ k = i ≫ q := rfl
  have rk : r ≫ k = j ≫ q := rfl
  have w : f ≫ l = g ≫ r := by
    ext x
    exact congrArg (fun m : R ⟶ P => q (m x)) sq.w
  have h : sq.desc l r w ≫ k = q :=
    sq.hom_ext (by rw [sq.inl_desc_assoc, lk]) (by rw [sq.inr_desc_assoc, rk])
  obtain ⟨p, rfl⟩ := hq d
  rw [← h]
  exact (sq.desc l r w p).property

set_option backward.isDefEq.respectTransparency false in
theorem intersectionGenerates {S : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) [IsSeparated f] (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (C : Subring Γ(X, U ⊓ V))
    (hl : ∀ a, X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a ∈ C)
    (hr : ∀ b, X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b ∈ C)
    (d : Γ(X, U ⊓ V)) : d ∈ C := by
  let p := U.ι ≫ f
  let q := V.ι ≫ f
  let e := (isPullback_opens_inf U V).isoPullback
  let m := e.hom ≫ pullback.mapDesc U.ι V.ι f
  have hm : IsClosedImmersion m := by unfold m; infer_instance
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have sur := (IsClosedImmersion.isAffine_surjective_of_isAffine m).2
  let k := m.appTop ≫ (U ⊓ V : X.Opens).topIso.hom
  have hk : Function.Surjective k :=
    (ConcreteCategory.bijective_of_isIso (U ⊓ V : X.Opens).topIso.hom).2.comp sur
  refine pushoutGenerates (isPushout_appTop_of_isPullback (IsPullback.of_hasPullback p q))
    k hk C ?_ ?_ d
  · intro a
    have h : m ≫ pullback.fst p q = X.homOfLE inf_le_left := by
      simp [m, p, q, pullback.mapDesc, e]
    unfold k
    rw [← CommRingCat.comp_apply, ← Category.assoc, ← Scheme.Hom.comp_appTop, h,
      Scheme.homOfLE_appTop, Scheme.Opens.topIso_hom]
    erw [← Functor.map_comp]
    simpa only [Scheme.Opens.topIso_hom, ← CommRingCat.comp_apply, ← Functor.map_comp]
      using! hl (U.topIso.hom a)
  · intro b
    have h : m ≫ pullback.snd p q = X.homOfLE inf_le_right := by
      simp [m, p, q, pullback.mapDesc, e]
    unfold k
    rw [← CommRingCat.comp_apply, ← Category.assoc, ← Scheme.Hom.comp_appTop, h,
      Scheme.homOfLE_appTop, Scheme.Opens.topIso_hom]
    erw [← Functor.map_comp]
    simpa only [Scheme.Opens.topIso_hom, ← CommRingCat.comp_apply, ← Functor.map_comp]
      using! hr (V.topIso.hom b)


open Filter
namespace ChartData
variable {R : Type u} [CommRing R] {f : X ⟶ Spec (CommRingCat.of R)}
  (D : ChartData f)

abbrev chart (i : D.charts) : X.Opens := i.val.val

def small (t : Finset R) (i : D.charts) : Subalgebra ℤ Γ(X, D.chart i) :=
  Algebra.adjoin ℤ ((D.gens i : Set Γ(X, D.chart i)) ∪ chartMap f (D.chart i) '' (t : Set R))

theorem eventually_small (i : D.charts) (b : Γ(X, D.chart i)) :
    ∀ᶠ t in atTop, b ∈ D.small t i := by
  let := (chartMap f (D.chart i)).toAlgebra
  have hb : b ∈ Algebra.adjoin R (D.gens i : Set Γ(X, D.chart i)) := by
    rw [D.generate i]; trivial
  obtain ⟨s, hs⟩ := finiteCoefficients hb
  filter_upwards [eventually_ge_atTop s] with t ht
  exact hs _ (fun _ h => Algebra.subset_adjoin (.inl h))
    fun r hr => Algebra.subset_adjoin (.inr ⟨r, ht hr, rfl⟩)

abbrev lres (i j : D.charts) :=
  (X.presheaf.map (homOfLE (inf_le_left : D.chart i ⊓ D.chart j ≤ D.chart i)).op).hom

abbrev rres (i j : D.charts) :=
  (X.presheaf.map (homOfLE (inf_le_right : D.chart i ⊓ D.chart j ≤ D.chart j)).op).hom

def overlap (t : Finset R) (i j : D.charts) : Subalgebra ℤ Γ(X, D.chart i ⊓ D.chart j) :=
  Algebra.adjoin ℤ (D.lres i j '' (D.small t i : Set _) ∪ D.rres i j '' (D.small t j : Set _))

theorem eventually_overlap [IsSeparated f] (i j : D.charts) (b : Γ(X, D.chart i ⊓ D.chart j)) :
    ∀ᶠ t in atTop, b ∈ D.overlap t i j := by
  let C : Subring Γ(X, D.chart i ⊓ D.chart j) :=
    { carrier := {x | ∀ᶠ t in atTop, x ∈ D.overlap t i j}
      zero_mem' := Eventually.of_forall fun _ => zero_mem _
      one_mem' := Eventually.of_forall fun _ => one_mem _
      add_mem' := fun hx hy => (Eventually.and hx hy).mono fun _ h => add_mem h.1 h.2
      neg_mem' := fun hx => Eventually.mono hx fun _ h => neg_mem h
      mul_mem' := fun hx hy => (Eventually.and hx hy).mono fun _ h => mul_mem h.1 h.2 }
  refine intersectionGenerates f i.val.property j.val.property C ?_ ?_ b
  · intro a
    exact (D.eventually_small i a).mono fun _ ha =>
      Algebra.subset_adjoin (.inl ⟨a, ha, rfl⟩)
  · intro a
    exact (D.eventually_small j a).mono fun _ ha =>
      Algebra.subset_adjoin (.inr ⟨a, ha, rfl⟩)

abbrev basic (i j : D.charts) (a : (D.pair i j).ι) := (D.pair i j).left a

def PairConditions (t : Finset R) (i j : D.charts) : Prop :=
  ∀ a : (D.pair i j).ι,
    D.basic i j a ∈ D.small t i ∧ D.coeff i j a ∈ D.overlap t i j ∧
    ∀ b : D.gens j, ∃ (x : D.small t i) (n : ℕ),
      D.lres i j x.val = D.lres i j (D.basic i j a) ^ n * D.rres i j b.val

theorem eventually_pair [IsSeparated f] (i j : D.charts) :
    ∀ᶠ t in atTop, D.PairConditions t i j := by
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from f]
    infer_instance
  unfold PairConditions
  apply eventually_all.mpr
  intro a
  refine (D.eventually_small i _).and ((D.eventually_overlap i j _).and ?_)
  apply eventually_all.mpr
  intro b
  have bij := restrictionAwayBijective i.val.property (i.val.property.inf j.val.property)
    inf_le_left _ ((D.pair i j).le_inter a)
  obtain ⟨x, n, hx⟩ := Localization.awayMap_surjective_iff.mp bij.2 (D.rres i j b.val)
  exact (D.eventually_small i x).mono fun _ h => ⟨⟨x,h⟩, n, hx⟩

def Fraction (t : Finset R) (i : D.charts) (r : Γ(X, D.chart i))
    (z : Γ(X, X.basicOpen r)) : Prop :=
  ∃ (n : ℕ) (x : D.small t i), z * algebraMap Γ(X, D.chart i) Γ(X, X.basicOpen r) r ^ n =
    algebraMap Γ(X, D.chart i) Γ(X, X.basicOpen r) x.val

theorem eventually_fraction (i : D.charts) (r : Γ(X, D.chart i))
    (z : Γ(X, X.basicOpen r)) : ∀ᶠ t in atTop, D.Fraction t i r z := by
  have := i.val.property.isLocalization_basicOpen r
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj r z
  exact (D.eventually_small i x).mono fun _ h => ⟨n, ⟨x, h⟩, hx⟩

def TripleConditions (t : Finset R) (i j k : D.charts) : Prop :=
  ∀ (a : (D.pair i j).ι) (b : (D.pair i k).ι),
    let r := D.basic i j a * D.basic i k b
    let h := ((D.pair i j).triple_le (D.pair i k) a b).trans inf_le_left
    ∃ c : (D.pair j k).ι → Γ(X, X.basicOpen r),
      (∑ d, c d * X.presheaf.map (homOfLE h).op (D.basic j k d) = 1) ∧
      ∀ d, D.Fraction t i r (c d)

theorem eventually_triple (i j k : D.charts) :
    ∀ᶠ t in atTop, D.TripleConditions t i j k := by
  unfold TripleConditions
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  obtain ⟨c, hc⟩ := (D.pair i j).tripleEquation (D.pair i k) (D.pair j k) i.val.property a b
  exact (eventually_all.mpr fun d => D.eventually_fraction i _ (c d)).mono
    fun _ h => ⟨c, hc, h⟩

theorem existsCoefficients [IsSeparated f] :
    ∃ t : Finset R, (∀ i j, D.PairConditions t i j) ∧
      (∀ i j k, D.TripleConditions t i j k) := by
  have : Finite D.charts := D.finite.to_subtype
  exact ((eventually_all.mpr fun i => eventually_all.mpr fun j => D.eventually_pair i j).and
    (eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => D.eventually_triple i j k)).exists

theorem res_base (i j : D.charts) (r : R) :
    D.lres i j (chartMap f (D.chart i) r) = D.rres i j (chartMap f (D.chart j) r) := by
  change X.presheaf.map (homOfLE inf_le_left).op
      (f.appLE ⊤ (D.chart i) (by simp) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) =
    X.presheaf.map (homOfLE inf_le_right).op
      (f.appLE ⊤ (D.chart j) (by simp) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))
  erw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  symm
  erw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

def leftMap (t : Finset R) (i j : D.charts) : D.small t i →+* D.overlap t i j :=
  ((D.lres i j).comp (D.small t i).val.toRingHom).codRestrict (D.overlap t i j)
    fun a => Algebra.subset_adjoin (.inl ⟨a.val, a.property, rfl⟩)

theorem overlap_le (t : Finset R) (i j : D.charts) :
    (D.overlap t i j).toSubring ≤ Subring.closure
      (Set.range ((D.lres i j).comp (D.small t i).val.toRingHom) ∪
        D.rres i j '' (D.gens j : Set _)) := by
  let C := Subring.closure
      (Set.range ((D.lres i j).comp (D.small t i).val.toRingHom) ∪
        D.rres i j '' (D.gens j : Set _))
  have hl (a) (ha : a ∈ D.small t i) : D.lres i j a ∈ C :=
    Subring.subset_closure (.inl ⟨⟨a, ha⟩, rfl⟩)
  have hr : (D.small t j).toSubring ≤ C.comap (D.rres i j) := by
    rw [small, Algebra.adjoin_int]
    apply Subring.closure_le.mpr
    rintro b (hb | ⟨r, hr, rfl⟩)
    · exact Subring.subset_closure (.inr ⟨b, hb, rfl⟩)
    · change D.rres i j (chartMap f (D.chart j) r) ∈ C
      rw [← D.res_base]
      exact hl _ (Algebra.subset_adjoin (.inr ⟨r, hr, rfl⟩))
  rw [overlap, Algebra.adjoin_int]
  apply Subring.closure_le.mpr
  rintro b (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · exact hl a ha
  · exact hr ha

theorem leftMap_bijective [IsSeparated f] {t : Finset R} {i j : D.charts}
    (h : D.PairConditions t i j) (a : (D.pair i j).ι) :
    Function.Bijective (Localization.awayMap (D.leftMap t i j) ⟨D.basic i j a, (h a).1⟩) := by
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from f]
    infer_instance
  have bij := restrictionAwayBijective i.val.property (i.val.property.inf j.val.property)
    inf_le_left _ ((D.pair i j).le_inter a)
  refine descendPrincipal (D.lres i j) _ _ _ (fun _ => rfl) _ bij.1 _
    (D.overlap_le t i j) ?_
  rintro _ ⟨b, hb, rfl⟩
  exact (h a).2.2 ⟨b, hb⟩

theorem leftMap_unit {t : Finset R} {i j : D.charts} (h : D.PairConditions t i j) :
    Ideal.span (Set.range fun a => D.leftMap t i j ⟨D.basic i j a, (h a).1⟩) = ⊤ := by
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
  refine ⟨fun a => ⟨D.coeff i j a, (h a).2.1⟩, ?_⟩
  apply Subtype.ext
  change (D.overlap t i j).val _ = (1 : Γ(X, D.chart i ⊓ D.chart j))
  rw [map_sum]
  exact D.equation i j


end ChartData

section OpenCharts
variable {A B : Type u} [CommRing A] [CommRing B]

theorem principalOpenMap (g : A →+* B) (r : A)
    (h : Function.Bijective (Localization.awayMap g r)) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (g r)))) ≫
      Spec.map (CommRingCat.ofHom g)) := by
  have : IsIso (CommRingCat.ofHom (Localization.awayMap g r)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr h
  have e : (algebraMap B (Localization.Away (g r))).comp g =
      (Localization.awayMap g r).comp (algebraMap A (Localization.Away r)) := by
    simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_comp]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, e, CommRingCat.ofHom_comp, Spec.map_comp]
  infer_instance

theorem openMapOfPrincipal {ι : Type*} (g : A →+* B) (r : ι → A)
    (h : Ideal.span (Set.range fun i => g (r i)) = ⊤)
    (hb : ∀ i, Function.Bijective (Localization.awayMap g (r i))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom g)) := by
  let p := Spec.map (CommRingCat.ofHom g)
  let l := fun i => Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (g (r i)))))
  have cov (x : Spec (CommRingCat.of B)) : ∃ i, g (r i) ∉ x.asIdeal := by
    by_contra! hh
    apply x.2.ne_top
    rwa [← top_le_iff, ← h, Ideal.span_le, Set.range_subset_iff]
  have lift (x : Spec (CommRingCat.of B)) (i) (hx : g (r i) ∉ x.asIdeal) :
      x ∈ Set.range (l i) :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away (g (r i))) (g (r i))).ge hx
  apply IsOpenImmersion.of_forall_source_exists
  · intro x y e
    obtain ⟨i, hi⟩ := cov x
    have hy : g (r i) ∉ y.asIdeal := by
      change r i ∉ (p y).asIdeal
      rw [show p y = p x from e.symm]
      exact hi
    obtain ⟨x', rfl⟩ := lift x i hi
    obtain ⟨y', rfl⟩ := lift y i hy
    have : IsOpenImmersion (l i ≫ p) := principalOpenMap g _ (hb i)
    exact congrArg (l i) ((l i ≫ p).isOpenEmbedding.injective e)
  · intro x
    obtain ⟨i, hi⟩ := cov x
    exact ⟨_, l i, inferInstance, lift x i hi, principalOpenMap g _ (hb i)⟩

end OpenCharts

theorem ChartData.leftOpen {R : Type u} [CommRing R] {f : X ⟶ Spec (CommRingCat.of R)}
    [IsSeparated f] (D : ChartData f) {t : Finset R} {i j : D.charts}
    (h : D.PairConditions t i j) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (D.leftMap t i j))) :=
  openMapOfPrincipal _ _ (D.leftMap_unit h) (D.leftMap_bijective h)

section Joint
variable {A B : CommRingCat.{u}} {Y : Scheme.{u}}

theorem mem_appTop_range (m : Spec B ⟶ Y) (p : Y ⟶ Spec A)
    (g : A ⟶ B) (h : m ≫ p = Spec.map g) (a : A) :
    g a ∈ (m.appTop ≫ (Scheme.ΓSpecIso B).hom).hom.range := by
  refine ⟨((Scheme.ΓSpecIso A).inv ≫ p.appTop) a, ?_⟩
  change (m.appTop ≫ (Scheme.ΓSpecIso B).hom)
    (((Scheme.ΓSpecIso A).inv ≫ p.appTop) a) = g a
  rw [← CommRingCat.comp_apply, Category.assoc, ← Category.assoc p.appTop,
    ← Scheme.Hom.comp_appTop, h, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

theorem closedOfJoint [IsAffine Y] (m : Spec B ⟶ Y)
    (gen : ∀ C : Subring B, (∀ (T : CommRingCat.{u}) (p : Y ⟶ Spec T) (g : T ⟶ B),
       m ≫ p = Spec.map g → ∀ a, g a ∈ C) → ∀ b, b ∈ C) : IsClosedImmersion m := by
  apply IsClosedImmersion.of_surjective_of_isAffine
  intro b
  obtain ⟨a, ha⟩ := gen (m.appTop ≫ (Scheme.ΓSpecIso B).hom).hom.range
    (fun _ p g h => mem_appTop_range m p g h) ((Scheme.ΓSpecIso B).hom b)
  exact ⟨a, (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom).1 ha⟩

end Joint

namespace ChartData
variable {R : Type u} [CommRing R] {f : X ⟶ Spec (CommRingCat.of R)}
  (D : ChartData f)

abbrev baseRing (t : Finset R) := Algebra.adjoin ℤ (t : Set R)

theorem small_fg (t : Finset R) (i : D.charts) : (D.small t i).FG :=
  Subalgebra.fg_def.mpr ⟨_, (D.gens i).finite_toSet.union
    (t.finite_toSet.image (chartMap f (D.chart i))), rfl⟩

def baseToSmall (t : Finset R) (i : D.charts) : baseRing t →+* D.small t i := by
  refine ((chartMap f (D.chart i)).comp (baseRing t).val.toRingHom).codRestrict
    (D.small t i) fun r => ?_
  have le : (baseRing t).toSubring ≤ (D.small t i).toSubring.comap (chartMap f (D.chart i)) := by
    rw [baseRing, Algebra.adjoin_int]
    apply Subring.closure_le.mpr
    exact fun r hr => Algebra.subset_adjoin (.inr ⟨r, hr, rfl⟩)
  exact le r.property

theorem small_finiteType (t : Finset R) (i : D.charts) :
    (D.baseToSmall t i).FiniteType := by
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (baseRing t))
  rw [RingHom.ext_int ((D.baseToSmall t i).comp _) (algebraMap ℤ (D.small t i)),
    RingHom.finiteType_algebraMap]
  exact (D.small t i).fg_iff_finiteType.mp (D.small_fg t i)

theorem small_closed (t : Finset R) (i : D.charts) {Y : Scheme.{u}} [IsAffine Y]
    (m : Spec Γ(X, D.chart i) ⟶ Y)
    (p : Y ⟶ Spec (CommRingCat.of (D.small t i)))
    (q : Y ⟶ Spec (CommRingCat.of R))
    (hp : m ≫ p = Spec.map (CommRingCat.ofHom (D.small t i).val.toRingHom))
    (hq : m ≫ q = Spec.map (CommRingCat.ofHom (chartMap f (D.chart i)))) :
    IsClosedImmersion m := by
  apply closedOfJoint
  intro C hc b
  let := (chartMap f (D.chart i)).toAlgebra
  have hb : b ∈ Algebra.adjoin R (D.gens i : Set Γ(X, D.chart i)) := by
    rw [D.generate i]; trivial
  refine Algebra.adjoin_induction (p := fun x _ => x ∈ C)
    ?_ (hc _ q _ hq) (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hb
  exact fun a ha => hc _ p _ hp ⟨a, Algebra.subset_adjoin (.inl ha)⟩

def rightMap (t : Finset R) (i j : D.charts) : D.small t j →+* D.overlap t i j :=
  ((D.rres i j).comp (D.small t j).val.toRingHom).codRestrict (D.overlap t i j)
    fun a => Algebra.subset_adjoin (.inr ⟨a.val, a.property, rfl⟩)

abbrev chartProj (t : Finset R) (i : D.charts) :=
  Spec.map (CommRingCat.ofHom (D.baseToSmall t i))

abbrev baseProj (t : Finset R) :=
  Spec.map (CommRingCat.ofHom (baseRing t).val.toRingHom)

abbrev chartInclusion (t : Finset R) (i : D.charts) :=
  Spec.map (CommRingCat.ofHom (D.small t i).val.toRingHom)

theorem chartProj_finiteType (t : Finset R) (i : D.charts) :
    LocallyOfFiniteType (D.chartProj t i) :=
  HasRingHomProperty.Spec_iff.mpr (D.small_finiteType t i)

def chartEmbedding (t : Finset R) (i : D.charts) :
    Spec Γ(X, D.chart i) ⟶ pullback (D.chartProj t i) (baseProj t) :=
  pullback.lift (D.chartInclusion t i) (Spec.map (CommRingCat.ofHom (chartMap f (D.chart i))))
    (by
      unfold chartInclusion chartProj baseProj
      rw [← Spec.map_comp, ← Spec.map_comp]
      rfl)

theorem chartEmbedding_closed (t : Finset R) (i : D.charts) :
    IsClosedImmersion (D.chartEmbedding t i) :=
  D.small_closed t i _ (pullback.fst _ _) (pullback.snd _ _)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

abbrev leftSpec (t : Finset R) (i j : D.charts) :=
  Spec.map (CommRingCat.ofHom (D.leftMap t i j))

abbrev rightSpec (t : Finset R) (i j : D.charts) :=
  Spec.map (CommRingCat.ofHom (D.rightMap t i j))

theorem pair_comm (t : Finset R) (i j : D.charts) :
    D.leftSpec t i j ≫ D.chartProj t i = D.rightSpec t i j ≫ D.chartProj t j := by
  unfold leftSpec rightSpec chartProj
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext r
  exact D.res_base i j r.val

def pairDiagonal (t : Finset R) (i j : D.charts) :=
  pullback.lift (D.leftSpec t i j) (D.rightSpec t i j) (D.pair_comm t i j)

theorem pairDiagonal_closed (t : Finset R) (i j : D.charts) :
    IsClosedImmersion (D.pairDiagonal t i j) := by
  apply closedOfJoint
  intro C hc b
  let B := D.overlap t i j
  have hle : B.toSubring ≤ C.map B.val.toRingHom := by
    unfold B overlap
    conv_lhs => rw [Algebra.adjoin_int]
    apply Subring.closure_le.mpr
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨D.leftMap t i j ⟨a, ha⟩, hc _ (pullback.fst _ _)
        (CommRingCat.ofHom (D.leftMap t i j)) (pullback.lift_fst _ _ _) ⟨a, ha⟩, rfl⟩
    · exact ⟨D.rightMap t i j ⟨a, ha⟩, hc _ (pullback.snd _ _)
        (CommRingCat.ofHom (D.rightMap t i j)) (pullback.lift_snd _ _ _) ⟨a, ha⟩, rfl⟩
  obtain ⟨a, ha, he⟩ := hle (show b.val ∈ B.toSubring from b.property)
  exact (show a = b from Subtype.ext he) ▸ ha

abbrev revRes (i j : D.charts) :=
  (X.presheaf.map (homOfLE (show D.chart i ⊓ D.chart j ≤ D.chart j ⊓ D.chart i from
    (inf_comm _ _).le)).op).hom

theorem rev_left (i j : D.charts) (a : Γ(X, D.chart j)) :
    D.revRes i j (D.lres j i a) = D.rres i j a := by
  unfold revRes lres rres
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp]
  rfl

theorem rev_right (i j : D.charts) (a : Γ(X, D.chart i)) :
    D.revRes i j (D.rres j i a) = D.lres i j a := by
  unfold revRes lres rres
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp]
  rfl

def revMap (t : Finset R) (i j : D.charts) : D.overlap t j i →+* D.overlap t i j := by
  refine ((D.revRes i j).comp (D.overlap t j i).val.toRingHom).codRestrict
    (D.overlap t i j) fun a => ?_
  have le : (D.overlap t j i).toSubring ≤ (D.overlap t i j).toSubring.comap (D.revRes i j) := by
    conv_lhs => rw [overlap, Algebra.adjoin_int]
    apply Subring.closure_le.mpr
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · change D.revRes i j (D.lres j i x) ∈ D.overlap t i j
      rw [D.rev_left]
      exact Algebra.subset_adjoin (.inr ⟨x, hx, rfl⟩)
    · change D.revRes i j (D.rres j i x) ∈ D.overlap t i j
      rw [D.rev_right]
      exact Algebra.subset_adjoin (.inl ⟨x, hx, rfl⟩)
  exact le a.property

abbrev swap (t : Finset R) (i j : D.charts) :=
  Spec.map (CommRingCat.ofHom (D.revMap t i j))

@[reassoc]
theorem swap_left (t : Finset R) (i j : D.charts) :
    D.swap t i j ≫ D.leftSpec t j i = D.rightSpec t i j := by
  unfold swap leftSpec rightSpec
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact D.rev_left i j a.val

theorem swap_swap (t : Finset R) (i j : D.charts) :
    D.swap t i j ≫ D.swap t j i = 𝟙 _ := by
  unfold swap
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  change D.revRes i j (D.revRes j i a.val) = a.val
  unfold revRes
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp,
    Subsingleton.elim (_ ≫ _) (𝟙 _), X.presheaf.map_id]
  rfl

instance swap_iso (t : Finset R) (i j : D.charts) : IsIso (D.swap t i j) :=
  ⟨D.swap t j i, D.swap_swap t i j, D.swap_swap t j i⟩

theorem rightOpen [IsSeparated f] {t : Finset R} {i j : D.charts}
    (h : D.PairConditions t j i) : IsOpenImmersion (D.rightSpec t i j) := by
  rw [← D.swap_left]
  have : IsOpenImmersion (D.leftSpec t j i) := D.leftOpen h
  infer_instance

theorem swap_id (t : Finset R) (i : D.charts) :
    D.swap t i i = 𝟙 _ := by
  unfold swap
  rw [← Spec.map_id]
  congr 1
  ext a
  change D.revRes i i a.val = a.val
  unfold revRes
  rw [Subsingleton.elim (homOfLE _).op (𝟙 _), X.presheaf.map_id]
  rfl

abbrev selfRes (i : D.charts) :=
  (X.presheaf.map (homOfLE (show D.chart i ≤ D.chart i ⊓ D.chart i from
    le_inf le_rfl le_rfl)).op).hom

theorem self_left (i : D.charts) (a : Γ(X, D.chart i)) :
    D.selfRes i (D.lres i i a) = a := by
  unfold selfRes lres
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp,
    Subsingleton.elim (_ ≫ _) (𝟙 _), X.presheaf.map_id]
  rfl

def selfMap (t : Finset R) (i : D.charts) : D.overlap t i i →+* D.small t i := by
  refine ((D.selfRes i).comp (D.overlap t i i).val.toRingHom).codRestrict
    (D.small t i) fun a => ?_
  have le : (D.overlap t i i).toSubring ≤ (D.small t i).toSubring.comap (D.selfRes i) := by
    conv_lhs => rw [overlap, Algebra.adjoin_int]
    apply Subring.closure_le.mpr
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;>
      change D.selfRes i (D.lres i i x) ∈ D.small t i <;> rwa [D.self_left]
  exact le a.property

instance leftSpec_self (t : Finset R) (i : D.charts) : IsIso (D.leftSpec t i i) := by
  refine ⟨Spec.map (CommRingCat.ofHom (D.selfMap t i)), ?_, ?_⟩
  · unfold leftSpec
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    change D.lres i i (D.selfRes i a.val) = a.val
    unfold selfRes lres
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp,
      Subsingleton.elim (_ ≫ _) (𝟙 _), X.presheaf.map_id]
    rfl
  · unfold leftSpec
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    exact D.self_left i a.val

abbrev triple (t : Finset R) (i j k : D.charts) :=
  pullback (D.leftSpec t i j) (D.leftSpec t i k)

/-- On triple intersections, the two induced maps to the other charts
must factor together through their specified overlap. -/
structure Compatibility (t : Finset R) where
  through : ∀ i j k, D.triple t i j k ⟶ Spec (CommRingCat.of (D.overlap t j k))
  fst : ∀ i j k, through i j k ≫ D.leftSpec t j k =
    pullback.fst _ _ ≫ D.rightSpec t i j
  snd : ∀ i j k, through i j k ≫ D.rightSpec t j k =
    pullback.snd _ _ ≫ D.rightSpec t i k

variable {D} {t : Finset R} (H : D.Compatibility t)

def Compatibility.rotate (i j k : D.charts) :
    D.triple t i j k ⟶ D.triple t j k i :=
  pullback.lift (H.through i j k) (pullback.fst _ _ ≫ D.swap t i j)
    (by rw [H.fst, Category.assoc, D.swap_left])

@[reassoc]
theorem Compatibility.rotate_fst (i j k : D.charts) :
    H.rotate i j k ≫ pullback.fst _ _ = H.through i j k :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem Compatibility.rotate_snd (i j k : D.charts) :
    H.rotate i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ D.swap t i j :=
  pullback.lift_snd _ _ _

theorem Compatibility.cocycle (i j k : D.charts)
    (h : ∀ a b, IsOpenImmersion (D.leftSpec t a b)) :
    H.rotate i j k ≫ H.rotate j k i ≫ H.rotate k i j = 𝟙 _ := by
  apply (cancel_mono (pullback.fst (D.leftSpec t i j) (D.leftSpec t i k))).mp
  apply (cancel_mono (D.leftSpec t i j)).mp
  rw [Category.id_comp]
  simp only [Category.assoc, H.rotate_fst_assoc, H.fst, H.snd, H.rotate_snd_assoc]
  rw [← D.swap_left t j i, ← Category.assoc (D.swap t i j), D.swap_swap, Category.id_comp]

def Compatibility.glue (h : ∀ a b, IsOpenImmersion (D.leftSpec t a b)) :
    Scheme.GlueData.{u} where
  J := D.charts
  U i := Spec (CommRingCat.of (D.small t i))
  V ij := Spec (CommRingCat.of (D.overlap t ij.1 ij.2))
  f i j := D.leftSpec t i j
  f_mono i j := inferInstanceAs (Mono (D.leftSpec t i j))
  f_id i := D.leftSpec_self t i
  t i j := D.swap t i j
  t_id i := D.swap_id t i
  t' := H.rotate
  t_fac := H.rotate_snd
  cocycle i j k := H.cocycle i j k h
  f_open := h

end ChartData

section Glue
variable (G : Scheme.GlueData.{u}) {S : Scheme.{u}} (p : ∀ i, G.U i ⟶ S)
  (w : ∀ i j, G.f i j ≫ p i = (G.t i j ≫ G.f j i) ≫ p j)

include w in
theorem glueCompatible (i j : G.J) :
    pullback.fst (G.ι i) (G.ι j) ≫ p i = pullback.snd _ _ ≫ p j := by
  have h : IsPullback (G.f i j) (G.t i j ≫ G.f j i) (G.ι i) (G.ι j) :=
    IsPullback.of_isLimit (G.vPullbackConeIsLimit i j)
  rw [← cancel_epi h.isoPullback.hom, h.isoPullback_hom_fst_assoc,
    h.isoPullback_hom_snd_assoc]
  exact w i j

def gluedMap (w : ∀ i j, G.f i j ≫ p i = (G.t i j ≫ G.f j i) ≫ p j) : G.glued ⟶ S :=
  G.openCover.glueMorphisms p (glueCompatible G p w)

@[reassoc]
theorem gluedMap_chart (i : G.J) : G.ι i ≫ gluedMap G p w = p i :=
  G.openCover.ι_glueMorphisms p _ i

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
theorem gluedMap_finite [IsAffine S] [Finite G.J] [∀ i, IsAffine (G.U i)]
    (hp : ∀ i, LocallyOfFiniteType (p i)) :
    QuasiCompact (gluedMap G p w) ∧ LocallyOfFiniteType (gluedMap G p w) := by
  constructor
  · have : Finite G.openCover.I₀ := inferInstanceAs (Finite G.J)
    have : ∀ i, CompactSpace (G.openCover.X i) := fun i => Scheme.compactSpace_of_isAffine (G.U i)
    have : HasAffineProperty @QuasiCompact (fun X _ _ _ ↦ CompactSpace X) := instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
    apply (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr
    exact G.openCover.compactSpace
  · have : IsZariskiLocalAtSource @LocallyOfFiniteType := HasRingHomProperty.instIsZariskiLocalAtSource
    refine (IsZariskiLocalAtSource.iff_of_openCover G.openCover).mpr fun i => ?_
    change LocallyOfFiniteType (G.ι i ≫ gluedMap G p w)
    rw [gluedMap_chart]
    exact hp i

end Glue

theorem separatedOfPairDiagonals {S : Scheme.{u}} (p : X ⟶ S) (C : X.OpenCover)
    (h : ∀ i j, IsClosedImmersion (pullback.mapDesc (C.f i) (C.f j) p)) :
    IsSeparated p := by
  constructor
  apply IsZariskiLocalAtTarget.of_openCover
    (Scheme.Pullback.openCoverOfLeftRight C C p p)
  rintro ⟨i,j⟩
  have sq := pullback_map_diagonal_isPullback (C.f i) (C.f j) p
  change IsClosedImmersion (pullback.snd (pullback.diagonal p)
    (pullback.map (C.f i ≫ p) (C.f j ≫ p) p p (C.f i) (C.f j) (𝟙 _) (Category.comp_id _) (Category.comp_id _)))
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion sq.isoPullback.hom,
    sq.isoPullback_hom_snd]
  exact h i j

theorem closedMapDesc {Y Z S T : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    (p : S ⟶ T) (l : Z ⟶ X) (r : Z ⟶ Y) (sq : IsPullback l r a b)
    {u : X ⟶ T} {v : Y ⟶ T} (hu : a ≫ p = u) (hv : b ≫ p = v)
    (w : l ≫ u = r ≫ v) (hc : IsClosedImmersion (pullback.lift l r w)) :
    IsClosedImmersion (pullback.mapDesc a b p) := by
  subst u v
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion sq.isoPullback.hom]
  have e : sq.isoPullback.hom ≫ pullback.mapDesc a b p = pullback.lift l r w := by
    apply pullback.hom_ext <;> simp [pullback.mapDesc]
  rw [e]
  exact hc

namespace ChartData

variable {R : Type u} [CommRing R] {f : X ⟶ Spec (CommRingCat.of R)}
  {D : ChartData f} {t : Finset R} (H : D.Compatibility t)
  (h : ∀ a b, IsOpenImmersion (D.leftSpec t a b))

theorem Compatibility.chartComm (i j : (H.glue h).J) :
    (H.glue h).f i j ≫ D.chartProj t i = ((H.glue h).t i j ≫ (H.glue h).f j i) ≫ D.chartProj t j :=
  (D.pair_comm t i j).trans (congrArg (fun m => m ≫ D.chartProj t j) (D.swap_left t i j).symm)

def Compatibility.model : SchemeOverRing (baseRing t) :=
  Over.mk (gluedMap (H.glue h) (D.chartProj t) (H.chartComm h))

theorem Compatibility.model_chart (i : D.charts) :
    (H.glue h).ι i ≫ (H.model h).hom = D.chartProj t i :=
  gluedMap_chart (H.glue h) (D.chartProj t) (H.chartComm h) i

theorem Compatibility.model_finite :
    QuasiCompact (H.model h).hom ∧ LocallyOfFiniteType (H.model h).hom := by
  have : Finite (H.glue h).J := D.finite.to_subtype
  have : ∀ i, IsAffine ((H.glue h).U i) := fun i =>
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (D.small t i))))
  unfold model
  exact gluedMap_finite (H.glue h) (D.chartProj t) (H.chartComm h) (D.chartProj_finiteType t)

theorem Compatibility.model_separated : IsSeparated (H.model h).hom := by
  apply separatedOfPairDiagonals _ (H.glue h).openCover
  intro i j
  have sq : IsPullback (D.leftSpec t i j) (D.rightSpec t i j)
      ((H.glue h).ι i) ((H.glue h).ι j) := by
    erw [← D.swap_left]
    exact IsPullback.of_isLimit ((H.glue h).vPullbackConeIsLimit i j)
  exact closedMapDesc _ _ _ _ _ sq (H.model_chart h i) (H.model_chart h j)
    (D.pair_comm t i j) (D.pairDiagonal_closed t i j)

end ChartData

theorem affinePairPullback (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : IsAffineOpen (U ⊓ V)) :
    IsPullback (Spec.map (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op))
      (Spec.map (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op))
      hU.fromSpec hV.fromSpec := by
  refine (isPullback_opens_inf U V).of_iso h.isoSpec hU.isoSpec hV.isoSpec (Iso.refl X)
    ?_ ?_ ?_ ?_
  · rw [← cancel_mono hU.fromSpec, Category.assoc, Category.assoc,
      hU.isoSpec_hom_fromSpec, hU.map_fromSpec h, h.isoSpec_hom_fromSpec, X.homOfLE_ι]
  · rw [← cancel_mono hV.fromSpec, Category.assoc, Category.assoc,
      hV.isoSpec_hom_fromSpec, hV.map_fromSpec h, h.isoSpec_hom_fromSpec, X.homOfLE_ι]
  · simp
  · simp

namespace ChartData
variable {R : Type u} [CommRing R] {f : X ⟶ Spec (CommRingCat.of R)} (D : ChartData f)

abbrev src (i : D.charts) : Spec Γ(X, D.chart i) ⟶ X := i.val.property.fromSpec

def sourceCover : X.OpenCover where
  I₀ := D.charts
  X i := Spec Γ(X, D.chart i)
  f := D.src
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun i => i.val.property.isOpenImmersion_fromSpec⟩
    intro x
    have hx : x ∈ (⊤ : X.Opens) := trivial
    rw [D.cover] at hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    obtain ⟨hi', hxi⟩ := Opens.mem_iSup.mp hi
    exact ⟨⟨i, hi'⟩, i.property.range_fromSpec.ge hxi⟩

theorem src_proj (i : D.charts) :
    D.src i ≫ f = Spec.map (CommRingCat.ofHom (chartMap f (D.chart i))) := by
  rw [src, ← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) i.val.property (by simp),
    IsAffineOpen.fromSpec_top, chartMap, CommRingCat.ofHom_comp, Spec.map_comp]
  congr 1
  rw [← cancel_mono (Spec (CommRingCat.of R)).toSpecΓ, Scheme.isoSpec_inv_toSpecΓ]
  exact (SpecMap_ΓSpecIso_inv_toSpecΓ _).symm

variable {D} {t : Finset R} (H : D.Compatibility t)
  (h : ∀ a b, IsOpenImmersion (D.leftSpec t a b))

abbrev Compatibility.inc (i : D.charts) : Spec (CommRingCat.of (D.small t i)) ⟶
    (H.model h).left := (H.glue h).ι i

theorem Compatibility.comm_inc (i j : D.charts) :
    D.leftSpec t i j ≫ H.inc h i = D.rightSpec t i j ≫ H.inc h j := by
  rw [← D.swap_left, Category.assoc]
  exact ((H.glue h).glue_condition i j).symm

theorem Compatibility.matching [IsSeparated f] (i j : D.charts) :
    pullback.fst (D.src i) (D.src j) ≫ D.chartInclusion t i ≫ H.inc h i =
    pullback.snd (D.src i) (D.src j) ≫ D.chartInclusion t j ≫ H.inc h j := by
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from f]
    infer_instance
  have sq := affinePairPullback i.val.property j.val.property (i.val.property.inf j.val.property)
  let m := Spec.map (CommRingCat.ofHom (D.overlap t i j).val.toRingHom)
  have l : Spec.map (CommRingCat.ofHom (D.lres i j)) ≫ D.chartInclusion t i =
      m ≫ D.leftSpec t i j := by
    unfold m chartInclusion leftSpec
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have r : Spec.map (CommRingCat.ofHom (D.rres i j)) ≫ D.chartInclusion t j =
      m ≫ D.rightSpec t i j := by
    unfold m chartInclusion rightSpec
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  rw [← cancel_epi sq.isoPullback.hom]
  erw [sq.isoPullback_hom_fst_assoc, sq.isoPullback_hom_snd_assoc,
    ← Category.assoc, ← Category.assoc _ (D.chartInclusion t j), l, r, Category.assoc,
    Category.assoc, H.comm_inc]

variable [IsSeparated f]

def Compatibility.toModel : X ⟶ (H.model h).left :=
  D.sourceCover.glueMorphisms (fun i => D.chartInclusion t i ≫ H.inc h i) (H.matching h)

@[reassoc]
theorem Compatibility.src_toModel (i : D.charts) :
    D.src i ≫ H.toModel h = D.chartInclusion t i ≫ H.inc h i :=
  D.sourceCover.ι_glueMorphisms _ (H.matching h) i

theorem Compatibility.toModel_over :
    H.toModel h ≫ (H.model h).hom = f ≫ baseProj t := by
  refine D.sourceCover.hom_ext _ _ (fun (i : D.charts) => ?_)
  change D.src i ≫ H.toModel h ≫ (H.model h).hom = D.src i ≫ f ≫ baseProj t
  rw [H.src_toModel_assoc, ← Category.assoc _ f, D.src_proj]
  have e : H.inc h i ≫ (H.model h).hom = D.chartProj t i := H.model_chart h i
  rw [e]
  unfold chartInclusion chartProj baseProj
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

theorem Compatibility.preimage_chart (hp : ∀ i j, D.PairConditions t i j)
    (i : D.charts) : Set.range (D.src i) = H.toModel h ⁻¹' Set.range (H.inc h i) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨D.chartInclusion t i y, by rw [← Scheme.Hom.comp_apply, ← H.src_toModel]; rfl⟩
  · obtain ⟨j, y, rfl⟩ : ∃ j : D.charts, ∃ y, D.src j y = x := D.sourceCover.exists_eq x
    change H.toModel h (D.src j y) ∈ Set.range (H.inc h i) → _
    rw [← Scheme.Hom.comp_apply, H.src_toModel, Scheme.Hom.comp_apply]
    rintro ⟨z, hz⟩
    have sq : IsPullback (D.leftSpec t j i) (D.rightSpec t j i) (H.inc h j) (H.inc h i) := by
      erw [← D.swap_left]
      exact IsPullback.of_isLimit ((H.glue h).vPullbackConeIsLimit j i)
    obtain ⟨v, hv, -⟩ := Scheme.exists_preimage_of_isPullback sq _ _ hz.symm
    obtain ⟨a, ha⟩ : ∃ a, D.leftMap t j i ⟨D.basic j i a, (hp j i a).1⟩ ∉ v.asIdeal := by
      by_contra! hn
      apply v.2.ne_top
      rw [← top_le_iff, ← D.leftMap_unit (hp j i), Ideal.span_le, Set.range_subset_iff]
      exact hn
    have hy : D.basic j i a ∉ y.asIdeal := by
      change (⟨D.basic j i a, (hp j i a).1⟩ : D.small t j) ∉
        (D.chartInclusion t j y).asIdeal
      erw [← hv]
      exact ha
    have hy' : D.src j y ∈ X.basicOpen (D.basic j i a) := by
      change y ∈ j.val.property.fromSpec ⁻¹ᵁ X.basicOpen (D.basic j i a)
      rw [j.val.property.fromSpec_preimage_basicOpen]
      exact hy
    exact i.val.property.range_fromSpec.ge (((D.pair j i).le_inter a hy').2)

theorem Compatibility.chart_square (hp : ∀ i j, D.PairConditions t i j)
    (i : D.charts) : IsPullback (D.chartInclusion t i) (D.src i) (H.inc h i) (H.toModel h) := by
  have : IsOpenImmersion (H.inc h i) := (H.glue h).ι_isOpenImmersion i
  have : IsOpenImmersion (D.src i) := i.val.property.isOpenImmersion_fromSpec
  exact IsOpenImmersion.isPullback _ _ _ _ (H.src_toModel h i)
    (Opens.ext (H.preimage_chart h hp i).symm)

end ChartData

theorem closedOnChart {Y Z V U : Scheme.{u}} (m : X ⟶ Y) (p : Y ⟶ Z)
    (i : U ⟶ X) (j : V ⟶ Z) (a : U ⟶ V)
    (sq : IsPullback a i j (m ≫ p))
    (hc : IsClosedImmersion (pullback.lift (i ≫ m) a
      (show (i ≫ m) ≫ p = a ≫ j by rw [Category.assoc, sq.w]))) :
    IsClosedImmersion (pullback.snd m (pullback.fst p j)) := by
  let b := pullback.lift (i ≫ m) a (show (i ≫ m) ≫ p = a ≫ j by rw [Category.assoc, sq.w])
  have hs : IsPullback b i (pullback.fst p j) m := by
    apply IsPullback.of_right _ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback p j).flip
    rw [show b ≫ pullback.snd p j = a from pullback.lift_snd _ _ _]
    exact sq
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion hs.flip.isoPullback.hom,
    hs.flip.isoPullback_hom_snd]
  exact hc

namespace ChartData
variable {R : Type u} [CommRing R] {f : X ⟶ Spec (CommRingCat.of R)} [IsSeparated f]
  {D : ChartData f} {t : Finset R} (H : D.Compatibility t)
  (h : ∀ a b, IsOpenImmersion (D.leftSpec t a b))

def Compatibility.embedding : X ⟶ pullback (H.model h).hom (baseProj t) :=
  pullback.lift (H.toModel h) f (H.toModel_over h)

theorem Compatibility.embedding_closed (hp : ∀ i j, D.PairConditions t i j) :
    IsClosedImmersion (H.embedding h) := by
  let p := pullback.fst (H.model h).hom (baseProj t)
  have e : H.embedding h ≫ p = H.toModel h := pullback.lift_fst _ _ _
  apply IsZariskiLocalAtTarget.of_openCover ((H.glue h).openCover.pullback₁ p)
  refine fun (i : D.charts) => ?_
  change IsClosedImmersion (pullback.snd (H.embedding h) (pullback.fst p (H.inc h i)))
  have sq : IsPullback (D.chartInclusion t i) (D.src i) (H.inc h i) (H.embedding h ≫ p) := by
    rw [e]
    exact H.chart_square h hp i
  apply closedOnChart _ _ _ _ _ sq
  have : IsAffineHom p := isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback (H.model h).hom (baseProj t)).flip (inferInstance : IsAffineHom (baseProj t))
  refine D.small_closed t i _ (pullback.snd _ _)
    (pullback.fst _ _ ≫ pullback.snd (H.model h).hom (baseProj t))
    (pullback.lift_snd _ _ _) ?_
  rw [pullback.lift_fst_assoc, Category.assoc]
  unfold embedding
  rw [pullback.lift_snd, D.src_proj]

include H h in
theorem Compatibility.conclusion (hp : ∀ i j, D.PairConditions t i j) :
    ∃ Y : SchemeOverRing (baseRing t),
      IsSeparated Y.hom ∧ QuasiCompact Y.hom ∧ LocallyOfFiniteType Y.hom ∧
      ∃ i : Over.mk f ⟶ (baseChange (baseProj t)).obj Y, IsClosedImmersion i.left := by
  refine ⟨H.model h, H.model_separated h, (H.model_finite h).1, (H.model_finite h).2,
    Over.homMk (H.embedding h) (pullback.lift_snd _ _ _), H.embedding_closed h hp⟩

end ChartData
section SmallerLocalization
variable {A L : Type u} [CommRing A] [CommRing L]

def intoCleared (q : A →+* L) (r : A) : A →+* cleared q r :=
  q.codRestrict _ fun a => ⟨a, 0, by simp⟩

theorem clearedLocalization (q : A →+* L) (r : A) (hu : IsUnit (q r))
    (he : ∀ a b, q a = q b → ∃ n : ℕ, r ^ n * a = r ^ n * b) :
    let := (intoCleared q r).toAlgebra
    IsLocalization.Away r (cleared q r) := by
  let := (intoCleared q r).toAlgebra
  apply IsLocalization.Away.mk
  · obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hu
    apply isUnit_iff_exists_inv.mpr
    exact ⟨⟨z, 1, 1, by rw [map_one, pow_one, hz]⟩, Subtype.ext hz⟩
  · intro s
    obtain ⟨a, n, ha⟩ := s.property
    exact ⟨n, a, Subtype.ext (show s.val * q r ^ n = q a by rw [ha, mul_comm])⟩
  · intro a b hab
    exact he a b (congrArg Subtype.val hab)

theorem subringLocalization (A₀ : Subalgebra ℤ A) (r : A₀) [Algebra A L]
    [IsLocalization.Away r.val L] :
    let q := (algebraMap A L).comp A₀.val.toRingHom
    let := (intoCleared q r).toAlgebra
    IsLocalization.Away r (cleared q r) := by
  refine clearedLocalization _ _ (IsLocalization.Away.algebraMap_isUnit r.val) ?_
  intro a b hab
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := L) r.val (a := a.val) (b := b.val) hab
  exact ⟨n, Subtype.ext hn⟩

end SmallerLocalization

namespace ChartData
variable {R : Type u} [CommRing R] {f : X ⟶ Spec (CommRingCat.of R)}
  (D : ChartData f) (t : Finset R)

abbrev resTo (i : D.charts) {W : X.Opens} (e : W ≤ D.chart i) :=
  (X.presheaf.map (homOfLE e).op).hom.comp (D.small t i).val.toRingHom

abbrev resPair (i j : D.charts) {W : X.Opens} (e : W ≤ D.chart i ⊓ D.chart j) :=
  (X.presheaf.map (homOfLE e).op).hom.comp (D.overlap t i j).val.toRingHom

theorem resPair_left (i j : D.charts) {W : X.Opens} (e : W ≤ D.chart i ⊓ D.chart j)
    (x : D.small t i) :
    D.resPair t i j e (D.leftMap t i j x) = D.resTo t i (e.trans inf_le_left) x := by
  change (X.presheaf.map (homOfLE e).op).hom (D.lres i j x.val) = _
  unfold lres
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp]
  rfl

theorem resPair_right (i j : D.charts) {W : X.Opens} (e : W ≤ D.chart i ⊓ D.chart j)
    (x : D.small t j) :
    D.resPair t i j e (D.rightMap t i j x) = D.resTo t j (e.trans inf_le_right) x := by
  change (X.presheaf.map (homOfLE e).op).hom (D.rres i j x.val) = _
  unfold rres
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp]
  rfl

theorem resPair_mem (i j : D.charts) {W : X.Opens} (e : W ≤ D.chart i ⊓ D.chart j)
    (L : Subring Γ(X, W)) (hl : ∀ a, D.resTo t i (e.trans inf_le_left) a ∈ L)
    (hr : ∀ b, D.resTo t j (e.trans inf_le_right) b ∈ L) (x : D.overlap t i j) :
    D.resPair t i j e x ∈ L := by
  have le : (D.overlap t i j).toSubring ≤ L.comap (X.presheaf.map (homOfLE e).op).hom := by
    conv_lhs => rw [overlap, Algebra.adjoin_int]
    apply Subring.closure_le.mpr
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · change D.resPair t i j e (D.leftMap t i j ⟨a, ha⟩) ∈ L
      rw [D.resPair_left]
      exact hl _
    · change D.resPair t i j e (D.rightMap t i j ⟨a, ha⟩) ∈ L
      rw [D.resPair_right]
      exact hr _
  exact le x.property

theorem resPair_cleared [IsSeparated f] (i j : D.charts) {W : X.Opens}
    (e : W ≤ D.chart i ⊓ D.chart j) (hp : D.PairConditions t i j)
    (a : (D.pair i j).ι) (b : D.small t i) (x : D.overlap t i j) :
    D.resPair t i j e x ∈ cleared (D.resTo t i (e.trans inf_le_left))
      ((⟨D.basic i j a, (hp a).1⟩ : D.small t i) * b) := by
  let r : D.small t i := ⟨D.basic i j a, (hp a).1⟩
  obtain ⟨y, n, hy⟩ := Localization.awayMap_surjective_iff.mp (D.leftMap_bijective hp a).2 x
  have he := congrArg (D.resPair t i j e) hy
  simp only [map_mul, map_pow, D.resPair_left] at he
  refine ⟨y * b ^ n, n, ?_⟩
  rw [map_mul, map_pow, he, map_mul, mul_pow]
  ac_rfl

abbrev localSpec (i j : D.charts) {W : X.Opens} (e : W ≤ D.chart i ⊓ D.chart j)
    (L : Subring Γ(X, W)) (h : ∀ x, D.resPair t i j e x ∈ L) :=
  Spec.map (CommRingCat.ofHom ((D.resPair t i j e).codRestrict L h))

theorem localSpec_left (i j : D.charts) {W : X.Opens} (e : W ≤ D.chart i ⊓ D.chart j)
    (L : Subring Γ(X, W)) (h : ∀ x, D.resPair t i j e x ∈ L)
    (hl : ∀ x, D.resTo t i (e.trans inf_le_left) x ∈ L) :
    D.localSpec t i j e L h ≫ D.leftSpec t i j =
      Spec.map (CommRingCat.ofHom ((D.resTo t i (e.trans inf_le_left)).codRestrict L hl)) := by
  unfold localSpec leftSpec
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact D.resPair_left t i j e x

theorem localSpec_right (i j : D.charts) {W : X.Opens} (e : W ≤ D.chart i ⊓ D.chart j)
    (L : Subring Γ(X, W)) (h : ∀ x, D.resPair t i j e x ∈ L)
    (hr : ∀ x, D.resTo t j (e.trans inf_le_right) x ∈ L) :
    D.localSpec t i j e L h ≫ D.rightSpec t i j =
      Spec.map (CommRingCat.ofHom ((D.resTo t j (e.trans inf_le_right)).codRestrict L hr)) := by
  unfold localSpec rightSpec
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact D.resPair_right t i j e x

abbrev O (i j : D.charts) := Spec (CommRingCat.of (D.overlap t i j))
abbrev M (i : D.charts) := Spec (CommRingCat.of (D.small t i))

/-- Over the common principal open of chart i, take the subring of sections
obtained by inverting the product of the two denominators in the smaller
chart ring. The cleared expressions put both adjacent chart rings inside
this subring. Because the j,k overlap ring is generated by those two
images, restriction factors through the smaller subring as well. This
gives the third side of the triangle directly, without having to compare
the chosen unit witnesses in the cocycle argument. -/
theorem localTriangle [IsSeparated f] (hp : ∀ i j, D.PairConditions t i j)
    (i j k : D.charts) (a : (D.pair i j).ι) (b : (D.pair i k).ι) :
    let r := (⟨D.basic i j a, (hp i j a).1⟩ : D.small t i) *
      (⟨D.basic i k b, (hp i k b).1⟩ : D.small t i)
    ∃ (T : Scheme.{u}) (u : T ⟶ D.O t i j) (v : T ⟶ D.O t i k) (w : T ⟶ D.O t j k),
      u ≫ D.leftSpec t i j = v ≫ D.leftSpec t i k ∧
      w ≫ D.leftSpec t j k = u ≫ D.rightSpec t i j ∧
      w ≫ D.rightSpec t j k = v ≫ D.rightSpec t i k ∧
      IsOpenImmersion (u ≫ D.leftSpec t i j) ∧
      Set.range (u ≫ D.leftSpec t i j) = (PrimeSpectrum.basicOpen r).1 := by
  let x : D.small t i := ⟨D.basic i j a, (hp i j a).1⟩
  let y : D.small t i := ⟨D.basic i k b, (hp i k b).1⟩
  let r := x * y
  let W := X.basicOpen r.val
  have e : W ≤ D.chart i := X.basicOpen_le _
  have ej : W ≤ D.chart i ⊓ D.chart j := by
    change X.basicOpen (D.basic i j a * D.basic i k b) ≤ _
    rw [Scheme.basicOpen_mul]
    exact inf_le_left.trans ((D.pair i j).le_inter a)
  have ek : W ≤ D.chart i ⊓ D.chart k := by
    change X.basicOpen (D.basic i j a * D.basic i k b) ≤ _
    rw [Scheme.basicOpen_mul]
    exact inf_le_right.trans ((D.pair i k).le_inter b)
  have ejk : W ≤ D.chart j ⊓ D.chart k := le_inf (ej.trans inf_le_right) (ek.trans inf_le_right)
  let L := cleared (D.resTo t i e) r
  have lij : ∀ z, D.resPair t i j ej z ∈ L := D.resPair_cleared t i j ej (hp i j) a y
  have lik : ∀ z, D.resPair t i k ek z ∈ L := by
    unfold L r
    rw [mul_comm]
    exact D.resPair_cleared t i k ek (hp i k) b x
  have li : ∀ z, D.resTo t i e z ∈ L := fun z => ⟨z, 0, by simp⟩
  have lj : ∀ z, D.resTo t j (ej.trans inf_le_right) z ∈ L := fun z =>
    (D.resPair_right t i j ej z) ▸ lij (D.rightMap t i j z)
  have lk : ∀ z, D.resTo t k (ek.trans inf_le_right) z ∈ L := fun z =>
    (D.resPair_right t i k ek z) ▸ lik (D.rightMap t i k z)
  have ljk := D.resPair_mem t j k ejk L lj lk
  refine ⟨_, D.localSpec t i j ej L lij, D.localSpec t i k ek L lik,
    D.localSpec t j k ejk L ljk, ?_, ?_, ?_, ?_⟩
  · exact (D.localSpec_left t i j ej L lij li).trans (D.localSpec_left t i k ek L lik li).symm
  · exact (D.localSpec_left t j k ejk L ljk lj).trans (D.localSpec_right t i j ej L lij lj).symm
  · exact (D.localSpec_right t j k ejk L ljk lk).trans (D.localSpec_right t i k ek L lik lk).symm
  · rw [D.localSpec_left t i j ej L lij li]
    have := i.val.property.isLocalization_basicOpen r.val
    let := (intoCleared (D.resTo t i e) r).toAlgebra
    have : IsLocalization.Away r L := subringLocalization (L := Γ(X, X.basicOpen r.val)) _ r
    exact ⟨IsOpenImmersion.of_isLocalization (S := L) r,
      PrimeSpectrum.localization_away_comap_range L r⟩

theorem findBasic (i j : D.charts) (hp : D.PairConditions t i j)
    (x : D.O t i j) :
    ∃ a, D.leftSpec t i j x ∈ PrimeSpectrum.basicOpen
      (⟨D.basic i j a, (hp a).1⟩ : D.small t i) := by
  change ∃ a, D.leftMap t i j ⟨D.basic i j a, (hp a).1⟩ ∉ x.asIdeal
  by_contra! hn
  apply x.2.ne_top
  rw [← top_le_iff, ← D.leftMap_unit hp, Ideal.span_le, Set.range_subset_iff]
  exact hn

theorem tripleLocal [IsSeparated f] (hp : ∀ i j, D.PairConditions t i j)
    (i j k : D.charts) (x : D.triple t i j k) :
    ∃ (T : Scheme.{u}) (m : T ⟶ D.triple t i j k) (w : T ⟶ D.O t j k),
      IsOpenImmersion m ∧ x ∈ Set.range m ∧
      w ≫ D.leftSpec t j k = m ≫ pullback.fst _ _ ≫ D.rightSpec t i j ∧
      w ≫ D.rightSpec t j k = m ≫ pullback.snd _ _ ≫ D.rightSpec t i k := by
  let p := pullback.fst (D.leftSpec t i j) (D.leftSpec t i k)
  let q := pullback.snd (D.leftSpec t i j) (D.leftSpec t i k)
  have hpq : p ≫ D.leftSpec t i j = q ≫ D.leftSpec t i k := pullback.condition
  have : IsOpenImmersion (D.leftSpec t i j) := D.leftOpen (hp i j)
  have : IsOpenImmersion (D.leftSpec t i k) := D.leftOpen (hp i k)
  have : IsOpenImmersion p := by unfold p; infer_instance
  have : IsOpenImmersion (p ≫ D.leftSpec t i j) := by infer_instance
  obtain ⟨a, ha⟩ := D.findBasic t i j (hp i j) (p x)
  obtain ⟨b, hb⟩ := D.findBasic t i k (hp i k) (q x)
  obtain ⟨T, u, v, w, e, el, er, ho, hr⟩ := D.localTriangle t hp i j k a b
  let m := pullback.lift u v e
  have em : m ≫ p ≫ D.leftSpec t i j = u ≫ D.leftSpec t i j :=
    pullback.lift_fst_assoc _ _ _ _
  have : IsOpenImmersion (m ≫ p ≫ D.leftSpec t i j) := em.symm ▸ ho
  refine ⟨T, m, w, IsOpenImmersion.of_comp m (p ≫ D.leftSpec t i j), ?_, ?_, ?_⟩
  · have hx : (p ≫ D.leftSpec t i j) x ∈ Set.range (u ≫ D.leftSpec t i j) := by
      rw [hr, PrimeSpectrum.basicOpen_mul]
      exact ⟨ha, by rw [hpq]; exact hb⟩
    rw [← em] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, (p ≫ D.leftSpec t i j).isOpenEmbedding.injective hy⟩
  · unfold m
    rw [pullback.lift_fst_assoc, el]
  · unfold m
    rw [pullback.lift_snd_assoc, er]

end ChartData
theorem factorLocal {Y Z T : Scheme.{u}} (l : Y ⟶ Z) (r : Y ⟶ T)
    [IsOpenImmersion l] (a : X ⟶ Z) (b : X ⟶ T)
    (loc : ∀ x : X, ∃ (U : Scheme.{u}) (m : U ⟶ X) (w : U ⟶ Y),
      IsOpenImmersion m ∧ x ∈ Set.range m ∧ w ≫ l = m ≫ a ∧ w ≫ r = m ≫ b) :
    ∃ w : X ⟶ Y, w ≫ l = a ∧ w ≫ r = b := by
  choose U m w hm hx hl hr using loc
  have he : Set.range a ⊆ Set.range l := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx x
    exact ⟨w x y, by rw [← Scheme.Hom.comp_apply, hl, Scheme.Hom.comp_apply, hy]⟩
  let u := IsOpenImmersion.lift l a he
  have hu : u ≫ l = a := IsOpenImmersion.lift_fac _ _ _
  refine ⟨u, hu, ?_⟩
  let C : X.OpenCover := ⟨⟨X, U, m⟩, ⟨by simpa using show ∀ x, ∃ j y, m j y = x from
    (⟨_, hx ·⟩), by simpa⟩⟩
  refine C.hom_ext _ _ fun x => ?_
  change m x ≫ u ≫ r = m x ≫ b
  have hw : m x ≫ u = w x := by rw [← cancel_mono l, Category.assoc, hu, hl]
  rw [← Category.assoc, hw, hr]

theorem ChartData.compatible {R : Type u} [CommRing R] {f : X ⟶ Spec (CommRingCat.of R)}
    [IsSeparated f] (D : ChartData f) (t : Finset R)
    (hp : ∀ i j, D.PairConditions t i j) : Nonempty (D.Compatibility t) := by
  have ho : ∀ i j, IsOpenImmersion (D.leftSpec t i j) := fun i j => D.leftOpen (hp i j)
  choose w hl hr using fun i j k =>
    factorLocal (D.leftSpec t j k) (D.rightSpec t j k)
      (pullback.fst (D.leftSpec t i j) (D.leftSpec t i k) ≫ D.rightSpec t i j)
      (pullback.snd (D.leftSpec t i j) (D.leftSpec t i k) ≫ D.rightSpec t i k)
      (D.tripleLocal t hp i j k)
  exact ⟨⟨w, hl, hr⟩⟩

/-- ETA-A04, closed enlargement over a finitely generated subring. -/
theorem existsModel :
  ∀ (R : Type u) [CommRing R] (X : SchemeOverRing R),
    IsSeparated X.hom → QuasiCompact X.hom → LocallyOfFiniteType X.hom →
    ∃ A : Subalgebra ℤ R, A.FG ∧ ∃ Y : SchemeOverRing A,
      IsSeparated Y.hom ∧ QuasiCompact Y.hom ∧ LocallyOfFiniteType Y.hom ∧
      ∃ i : X ⟶ (baseChange (Spec.map (CommRingCat.ofHom A.val.toRingHom))).obj Y,
        IsClosedImmersion i.left := by
  intro R _ X hsep hqc hft
  obtain ⟨D⟩ := existsChartData X.hom
  obtain ⟨t, hp, _⟩ := D.existsCoefficients
  obtain ⟨H⟩ := D.compatible t hp
  have ho : ∀ i j, IsOpenImmersion (D.leftSpec t i j) := fun i j => D.leftOpen (hp i j)
  exact ⟨ChartData.baseRing t, ⟨t, rfl⟩, H.conclusion ho hp⟩

end GeoVolumeTwo.EtaEnlargement
