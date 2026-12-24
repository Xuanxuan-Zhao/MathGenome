import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClInduced
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSign
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Topology Function
open scoped BigOperators

namespace YeChenII

open DiskSpec (S sphereFinite sphereInfty)
open GermSpec
open D12Complex (sphereCoordinate)
open private sign_coordinate_data sign_coordinate_order from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSign
open private coordinate_degree_comp from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem flatSign_lift_holomorphic {Λ : FullLattice} {π : FlatTorus Λ → S}
    (hπ : IsFlatSignQuotient Λ π) :
    Holomorphic (M := .plane) (N := .sphere) univ (π ∘ flatProjection Λ) := by
  change DiskSpec.PlaneSphereHolomorphicOn univ _
  simpa only [ClFlatSpec.FlatSphereHolomorphicOn, preimage_univ] using hπ.holomorphic

private theorem flatSign_lift_affine {Λ : FullLattice} {π : FlatTorus Λ → S}
    (hπ : IsFlatSignQuotient Λ π) (n : ℕ) (b : ℂ) :
    Holomorphic (M := .plane) (N := .sphere) univ
      (π ∘ flatAffine Λ n (flatProjection Λ b) ∘ flatProjection Λ) := by
  let L : ℂ → ℂ := fun z => (n : ℂ) * z + b
  have hL : Holomorphic (M := .plane) (N := .plane) univ L :=
    ⟨isOpen_univ, fun z _ => ((flatAffine_lift_derivative Λ n b).2 z).differentiableAt⟩
  have h := Germs.holomorphic_comp hL (flatSign_lift_holomorphic hπ) (mapsTo_univ _ _)
  have hlift := (flatAffine_lift_derivative Λ n b).1
  exact (show (π ∘ flatProjection Λ) ∘ L =
      π ∘ flatAffine Λ n (flatProjection Λ b) ∘ flatProjection Λ by
    exact funext fun z => congrArg π (congrFun hlift z)) ▸ h

private theorem flatSign_descend {Λ : FullLattice} {π : FlatTorus Λ → S}
    (hπ : IsFlatSignQuotient Λ π) {n : ℕ} (hn : 0 < n) {β : FlatTorus Λ}
    (hβ : (2 : ℕ) • β = 0) :
    ∃ F : S → S, Semiconj π (flatAffine Λ n β) F ∧
      Holomorphic (M := .sphere) (N := .sphere) univ F ∧ Surjective F := by
  classical
  let T := flatAffine Λ n β
  let F : S → S := fun y => π (T (Classical.choose (hπ.surjective y)))
  have hF : Semiconj π T F := by
    intro u
    let v := Classical.choose (hπ.surjective (π u))
    change π (T u) = π (T v)
    have hv : π v = π u := Classical.choose_spec (hπ.surjective (π u))
    rcases (hπ.fiber_iff u v).mp hv.symm with hvu | hvu
    · rw [hvu]
    · apply (hπ.fiber_iff _ _).mpr
      exact Or.inr (hvu ▸ flatAffine_neg Λ n β hβ u)
  have hsurj : Surjective F := by
    intro y
    obtain ⟨v, rfl⟩ := hπ.surjective y
    obtain ⟨u, hu⟩ := flatAffine_surjective Λ n hn β v
    exact ⟨π u, (hF u).symm.trans (congrArg π hu)⟩
  have hp : IsQuotientMap (flatProjection Λ) := QuotientAddGroup.isQuotientMap_mk _
  have hπcont : Continuous π := hp.continuous_iff.mpr
    (continuous_iff_continuousAt.mpr fun z => (sign_coordinate_data hπ z).1)
  let : CompactSpace (FlatTorus Λ) := ⟨flatTorus_compact Λ⟩
  have hq : IsQuotientMap π := .of_surjective_continuous hπ.surjective hπcont
  obtain ⟨b, hb⟩ : ∃ b, flatProjection Λ b = β := hp.surjective β
  have hH : Holomorphic (M := .plane) (N := .sphere) univ
      (π ∘ T ∘ flatProjection Λ) := by
    dsimp only [T]
    rw [← hb]
    exact flatSign_lift_affine hπ n b
  have hcont : Continuous F := by
    apply hq.continuous_iff.mpr
    apply (hp.continuous_iff (g := F ∘ π)).mpr
    have heq : (F ∘ π) ∘ flatProjection Λ = π ∘ T ∘ flatProjection Λ :=
      funext fun z => (hF (flatProjection Λ z)).symm
    rw [heq]
    exact continuous_iff_continuousAt.mpr fun z =>
      ((Germs.holomorphic_iff _ _).mp hH).2 z trivial |>.1
  let B := flatSignBranchValues Λ π
  have hB : B.Finite := (flatSign_branchValues Λ π hπ).2.1
  have hreg : ∀ y ∉ B, ∃ V : Set S, y ∈ V ∧
      Holomorphic (M := .sphere) (N := .sphere) V F := by
    intro y hy
    obtain ⟨u, rfl⟩ := hπ.surjective y
    obtain ⟨z, rfl⟩ := hp.surjective u
    let P := π ∘ flatProjection Λ
    have ht : ¬ (2 : ℕ) • flatProjection Λ z = 0 :=
      fun he => hy ⟨flatProjection Λ z, he, rfl⟩
    have hdeg : degree (M := .plane) (N := .sphere) P z = 1 := by
      have ho := sign_coordinate_order hπ z (chosenChart .sphere (P z))
        (Germs.chart_valid .sphere (P z))
      let g := sphereCoordinate (chosenChart .sphere (P z)) ∘ π ∘ flatProjection Λ
      change (analyticOrderAt (fun w => g w - g z) z).toNat = 1
      simpa only [ClSignSpec.flatSignLocalDegree, ite_eq_right ht, ENat.toNat_natCast] using
        congrArg ENat.toNat ho
    obtain ⟨W, V, g, _, hyV, _, _, hg, _, _, _, hright⟩ :=
      Germs.local_inverse (flatSign_lift_holomorphic hπ) (mem_univ z) hdeg
    have hcomp := Germs.holomorphic_comp hg hH (mapsTo_univ _ _)
    have heq : EqOn ((π ∘ T ∘ flatProjection Λ) ∘ g) F V := by
      intro w hw
      change π (T (flatProjection Λ (g w))) = F w
      rw [hF (flatProjection Λ (g w))]
      exact congrArg F (hright hw)
    refine ⟨V, hyV, ?_⟩
    change D12Complex.SphereHolomorphicOn V F
    change D12Complex.SphereHolomorphicOn V _ at hcomp
    exact ⟨hcomp.1, fun w hw => (hcomp.2 w hw).congr
      (Filter.mem_of_superset (hcomp.1.mem_nhds hw) fun _ ha => heq ha)⟩
  have hoff : Holomorphic (M := .sphere) (N := .sphere) Bᶜ F := by
    rw [Germs.holomorphic_iff]
    exact ⟨hB.isClosed.isOpen_compl, fun y hy => by
      obtain ⟨V, hyV, hV⟩ := hreg y hy
      exact ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) V F).mp hV).2 y hyV⟩
  refine ⟨F, hF, ?_, hsurj⟩
  rw [Germs.holomorphic_iff]
  refine ⟨isOpen_univ, fun y _ => ?_⟩
  -- Remove the other branch values so the singularity at y is isolated.
  let U := (B \ {y})ᶜ
  have hU : IsOpen U := (hB.subset sdiff_subset).isClosed.isOpen_compl
  have hyU : y ∈ U := by simp [U]
  have hsub : U \ {y} ⊆ Bᶜ := by
    intro w hw hwB
    exact hw.1 ⟨hwB, hw.2⟩
  have hpunct : Holomorphic (M := .sphere) (N := .sphere) (U \ {y}) F := by
    rw [Germs.holomorphic_iff]
    exact ⟨hU.sdiff isClosed_singleton, fun w hw =>
      ((Germs.holomorphic_iff _ _).mp hoff).2 w (hsub hw)⟩
  exact ((Germs.holomorphic_iff _ _).mp
    (Germs.removable hU hyU hpunct hcont.continuousAt)).2 y hyU

private theorem flatSign_induced_localDegree_nat {Λ : FullLattice} {π : FlatTorus Λ → S}
    (hπ : IsFlatSignQuotient Λ π) {n : ℕ} (hn : 0 < n) (β : FlatTorus Λ)
    {d : ℕ} (f : Rat d) (hf : Semiconj π (flatAffine Λ n β) f.val)
    (u : FlatTorus Λ) :
    localDegree f.val (π u) * flatSignLocalDegree Λ u =
      flatSignLocalDegree Λ (flatAffine Λ n β u) := by
  obtain ⟨z, rfl⟩ : ∃ z, flatProjection Λ z = u := QuotientAddGroup.mk_surjective u
  obtain ⟨b, rfl⟩ : ∃ b, flatProjection Λ b = β := QuotientAddGroup.mk_surjective β
  let P := π ∘ flatProjection Λ
  let L : ℂ → ℂ := fun w => (n : ℂ) * w + b
  have hPL : P ∘ L = f.val ∘ P := funext fun w =>
    (congrArg π (congrFun (flatAffine_lift_derivative Λ n b).1 w)).trans
      (hf (flatProjection Λ w))
  have hbase := congrFun hPL z
  change P (L z) = f.val (P z) at hbase
  let c := chosenChart .sphere (P z)
  let e := chosenChart .sphere (f.val (P z))
  have hc : P z ∈ (sphereCoordinate c).source := Germs.chart_valid .sphere (P z)
  have he : f.val (P z) ∈ (sphereCoordinate e).source :=
    Germs.chart_valid .sphere (f.val (P z))
  have hπg := sign_coordinate_data hπ z
  have hfg := ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ f.val).mp
    (rat_holomorphic f)).2 (P z) trivial
  have hcomp := coordinate_degree_comp (M := .plane) (N := .sphere) (P := .sphere)
    (c := ()) (d := c) (e := e) hπg.1 (by trivial) hc (hπg.2 c hc) (hfg.2 c e hc he)
  change localDegreeIn (PartialEquiv.refl ℂ) (sphereCoordinate e) (f.val ∘ P) z =
    localDegree f.val (P z) *
      localDegreeIn (PartialEquiv.refl ℂ) (sphereCoordinate c) P z at hcomp
  have horder := sign_coordinate_order hπ z c hc
  have hdegP : localDegreeIn (PartialEquiv.refl ℂ) (sphereCoordinate c) P z =
      flatSignLocalDegree Λ (flatProjection Λ z) :=
    congrArg ENat.toNat horder
  have hdegPL : localDegreeIn (PartialEquiv.refl ℂ) (sphereCoordinate e) (P ∘ L) z =
      flatSignLocalDegree Λ (flatProjection Λ (L z)) := by
    have ha : AnalyticAt ℂ L z := (analyticAt_const.mul analyticAt_id).add analyticAt_const
    have hd : deriv L z ≠ 0 := by
      rw [((flatAffine_lift_derivative Λ n b).2 z).deriv]
      exact Nat.cast_ne_zero.mpr hn.ne'
    have hes : π (flatProjection Λ (L z)) ∈ (sphereCoordinate e).source := by
      change P (L z) ∈ _
      rwa [hbase]
    have ho := sign_coordinate_order hπ (L z) e hes
    change (analyticOrderAt ((fun w => sphereCoordinate e (P w) -
      sphereCoordinate e (P (L z))) ∘ L) z).toNat = _
    rw [analyticOrderAt_comp_of_deriv_ne_zero ha hd]
    exact congrArg ENat.toNat ho
  rw [← hPL, hdegPL, hdegP] at hcomp
  have hL := congrFun (flatAffine_lift_derivative Λ n b).1 z
  exact hcomp.symm.trans (congrArg (flatSignLocalDegree Λ) hL)

private theorem flatAffine_toNat (Λ : FullLattice) {m : ℤ} (hm : 0 ≤ m)
    (β : FlatTorus Λ) : flatAffine Λ m.toNat β = (fun u => m • u + β) := by
  funext u
  change m.toNat • u + β = m • u + β
  simpa only [natCast_zsmul] using
    congrArg (fun k : ℤ => k • u + β) (Int.toNat_of_nonneg hm)

theorem flatSign_induced_localDegree : ClInducedSpec.flatSign_induced_localDegree_type := by
  intro Λ π hπ m hm β _ d f hf u
  have hT := flatAffine_toNat Λ (by omega : 0 ≤ m) β
  rw [← congrFun hT u]
  exact flatSign_induced_localDegree_nat hπ (by omega) β f (by rw [hT]; exact hf) u

private theorem sum_over_preimage {X Y : Type*} (p : X → Y) (A : Finset Y)
    (h : ∀ y : Y, (p ⁻¹' {y}).Finite) (w : X → ℕ) :
    ∃ D : Finset X, (∀ x, x ∈ D ↔ p x ∈ A) ∧
      ∑ x ∈ D, w x = ∑ y ∈ A, ∑ x ∈ (h y).toFinset, w x := by
  classical
  let D := A.biUnion fun y => (h y).toFinset
  have hD (x : X) : x ∈ D ↔ p x ∈ A := by simp [D]
  refine ⟨D, hD, ?_⟩
  have hmap : MapsTo p (D : Set X) (A : Set Y) := fun x hx => (hD x).mp hx
  rw [← Finset.sum_fiberwise_of_maps_to hmap w]
  refine Finset.sum_congr rfl fun y hy => ?_
  have heq : D.filter (fun x => p x = y) = (h y).toFinset := by
    ext x
    simp only [Finset.mem_filter, hD, Finite.mem_toFinset, mem_preimage, mem_singleton_iff]
    exact ⟨And.right, fun hx => ⟨hx.symm ▸ hy, hx⟩⟩
  rw [heq]

private theorem flatSign_fiber_sum {Λ : FullLattice} {π : FlatTorus Λ → S}
    (hπ : IsFlatSignQuotient Λ π) (y : S) :
    ∑ u ∈ (flatSign_degree Λ π hπ y).1.toFinset, flatSignLocalDegree Λ u = 2 := by
  classical
  let h := (flatSign_degree Λ π hπ y).1
  let := h.fintype
  have hs := (flatSign_degree Λ π hπ y).2
  rw [finsum_eq_sum_of_fintype] at hs
  exact (Finset.sum_subtype h.toFinset (fun _ => Finite.mem_toFinset _) _).trans hs

private theorem flatSign_induced_degree_nat {Λ : FullLattice} {π : FlatTorus Λ → S}
    (hπ : IsFlatSignQuotient Λ π) {n : ℕ} (hn : 0 < n) (β : FlatTorus Λ)
    {d : ℕ} (f : Rat d) (hf : Semiconj π (flatAffine Λ n β) f.val) : d = n ^ 2 := by
  classical
  let T := flatAffine Λ n β
  let r := flatSignLocalDegree Λ
  let y : S := sphereInfty
  obtain ⟨A, hA, hd⟩ := rat_fiber_total f y
  let hπfinite (v : S) := (flatSign_degree Λ π hπ v).1
  have hTcard (v : FlatTorus Λ) : Nat.card (T ⁻¹' {v}) = n ^ 2 :=
    flatAffine_fiber_card Λ n hn β v
  have hTfinite (v : FlatTorus Λ) : (T ⁻¹' {v}).Finite := by
    rw [← Set.finite_coe_iff]
    exact Nat.finite_of_card_ne_zero (by rw [hTcard]; positivity)
  -- Partition the common fiber by the two intermediate maps in the semiconjugacy.
  obtain ⟨D, hD, hleft⟩ := sum_over_preimage π A hπfinite
    (fun u => localDegree f.val (π u) * r u)
  obtain ⟨E, hE, hright⟩ := sum_over_preimage T (hπfinite y).toFinset hTfinite
    (fun u => r (T u))
  have hDE : D = E := by
    ext u
    rw [hD, hE, hA, Finite.mem_toFinset, mem_preimage, mem_singleton_iff, hf u]
  have hsum₁ : ∑ u ∈ D, localDegree f.val (π u) * r u = d * 2 := by
    rw [hleft]
    refine Eq.trans ?_ (congrArg (fun k : ℕ => k * 2) hd)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    calc
      ∑ u ∈ (hπfinite v).toFinset, localDegree f.val (π u) * r u
          = ∑ u ∈ (hπfinite v).toFinset, localDegree f.val v * r u := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have huv : π u = v := (hπfinite v).mem_toFinset.mp hu
            rw [huv]
      _ = localDegree f.val v * 2 := by
        rw [← Finset.mul_sum, flatSign_fiber_sum hπ v]
  have hsum₂ : ∑ u ∈ E, r (T u) = n ^ 2 * 2 := by
    rw [hright]
    refine Eq.trans ?_ (congrArg (fun k : ℕ => n ^ 2 * k) (flatSign_fiber_sum hπ y))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    calc
      ∑ u ∈ (hTfinite v).toFinset, r (T u)
          = ∑ u ∈ (hTfinite v).toFinset, r v := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have huv : T u = v := (hTfinite v).mem_toFinset.mp hu
            rw [huv]
      _ = n ^ 2 * r v := by
        let := (hTfinite v).fintype
        rw [Finset.sum_const, (hTfinite v).card_toFinset,
          ← Nat.card_eq_fintype_card, hTcard, Nat.nsmul_eq_mul]
  have heq : d * 2 = n ^ 2 * 2 := by
    rw [← hsum₁, ← hsum₂, ← hDE]
    exact Finset.sum_congr rfl fun u _ => flatSign_induced_localDegree_nat hπ hn β f hf u
  omega

theorem flatSign_induced_degree : ClInducedSpec.flatSign_induced_degree_type := by
  intro Λ π hπ m hm β _ d f hf
  exact flatSign_induced_degree_nat hπ (n := m.toNat) (by omega) β f
    (by rw [flatAffine_toNat Λ (by omega : 0 ≤ m)]; exact hf)

theorem flatSign_induced : ClInducedSpec.flatSign_induced_type := by
  intro Λ π hπ m hm β hβ
  have hn : 0 < m.toNat := by omega
  obtain ⟨F, hF, hhol, hsurj⟩ := flatSign_descend hπ hn hβ
  have hnc : ¬ ∃ c : S, F = fun _ => c := by
    rintro ⟨c, rfl⟩
    obtain ⟨_, h₀⟩ := hsurj (sphereFinite 0)
    obtain ⟨_, hinfty⟩ := hsurj sphereInfty
    exact OnePoint.infty_ne_coe 0 (hinfty.symm.trans h₀)
  obtain ⟨d, f, hf⟩ := (rational_iff F).mpr ⟨hhol, hnc⟩
  have hsemi : Semiconj π (flatAffine Λ m.toNat β) f.val := hf.symm ▸ hF
  have hd := flatSign_induced_degree_nat hπ hn β f hsemi
  subst d
  refine ⟨f, ?_, fun g hg => ?_⟩
  · rwa [← flatAffine_toNat Λ (by omega : 0 ≤ m) β]
  · rw [← flatAffine_toNat Λ (by omega : 0 ≤ m) β] at hg
    apply Subtype.ext
    funext y
    obtain ⟨u, rfl⟩ := hπ.surjective y
    exact (hg u).symm.trans (hsemi u)

end YeChenII
