import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ConeEmbedding
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.ConeIdentification
import Batteries.Tactic.OpenPrivate

open Filter
open scoped Topology NNReal

namespace Geo05

open private tendsto_const_div from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ConeEmbedding

universe u v

theorem coneAdmissibleIffOfBoundedDistance : ConeIdentificationSpec.admissibleIff.{u} := by
  intro X _ o o' r hr hrInf ho x
  obtain ⟨C, hC⟩ := ho
  obtain ⟨E, hE⟩ := (tendsto_const_div hrInf (C : ℝ)).bddAbove_range
  have transfer (a b : ℕ → X) (hab : ∀ i, dist (a i) (b i) ≤ (C : ℝ))
      (hx : ∃ B : ℝ, ∀ i, dist (x i) (a i) / r i ≤ B) :
      ∃ B : ℝ, ∀ i, dist (x i) (b i) / r i ≤ B := by
    obtain ⟨B, hB⟩ := hx
    refine ⟨B + E, fun i => ?_⟩
    calc
      dist (x i) (b i) / r i ≤ (dist (x i) (a i) + (C : ℝ)) / r i :=
        div_le_div_of_nonneg_right
          ((dist_triangle _ (a i) _).trans (add_le_add le_rfl (hab i))) (hr i).le
      _ ≤ B + E := by
        rw [add_div]
        exact add_le_add (hB i) (hE (Set.mem_range_self i))
  exact ⟨transfer o o' hC, transfer o' o (fun i => (dist_comm _ _).trans_le (hC i))⟩

private theorem coneMkEqOfBoundedDistance {X : Type u} [MetricSpace X]
    {o : ℕ → X} {r : ℕ → ℝ} (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop)
    (x y : ConeSequence X o r) (hxy : AtBoundedDistance x.val y.val) :
    coneMk ω hω hr hrInf x = coneMk ω hω hr hrInf y := by
  obtain ⟨C, hC⟩ := hxy
  have hle : ω.toFilter ≤ atTop := hω.trans_eq Nat.cofinite_eq_atTop
  apply dist_le_zero.mp
  exact le_of_tendsto_of_tendsto' (tendstoConeDist ω hω hr hrInf x y)
    ((tendsto_const_div hrInf (C : ℝ)).mono_left hle)
    (fun i => div_le_div_of_nonneg_right (hC i) (hr i).le)

theorem existsUniqueConeBasepointIsometry : ConeIdentificationSpec.basepointIsometry.{u} := by
  intro X _ o o' r ω hω hr hrInf ho
  change ∃! I : Cone ω X o r hω hr hrInf ≃ᵢ Cone ω X o' r hω hr hrInf,
    ConeIdentificationSpec.ActsOnRepresentatives id (⇑I) ∧
    I (coneOrigin ω o hω hr hrInf) = coneOrigin ω o' hω hr hrInf
  let rebase : ConeSequence X o r → ConeSequence X o' r := fun x =>
    ⟨x.val, (coneAdmissibleIffOfBoundedDistance hr hrInf ho x.val).mp x.property⟩
  let mk := coneMk (X := X) (o := o) ω hω hr hrInf
  let mk' := coneMk (X := X) (o := o') ω hω hr hrInf
  have hmk : Function.Surjective mk := coneMkSurjective ω hω hr hrInf
  have dist_rebase (x y : ConeSequence X o r) :
      dist (mk' (rebase x)) (mk' (rebase y)) = dist (mk x) (mk y) := by
    rw [coneDistMk, coneDistMk]
  let I := fun a => mk' (rebase (Function.surjInv hmk a))
  have I_mk (x : ConeSequence X o r) : I (mk x) = mk' (rebase x) := by
    apply dist_eq_zero.mp
    change dist (mk' (rebase (Function.surjInv hmk (mk x)))) (mk' (rebase x)) = 0
    rw [dist_rebase, Function.rightInverse_surjInv hmk _, dist_self]
  have hI : Isometry I := by
    apply Isometry.of_dist_eq
    intro a b
    obtain ⟨x, rfl⟩ := hmk a
    obtain ⟨y, rfl⟩ := hmk b
    rw [I_mk, I_mk, dist_rebase]
  have hI_surj : Function.Surjective I := by
    intro a
    obtain ⟨y, rfl⟩ := coneMkSurjective ω hω hr hrInf a
    let x : ConeSequence X o r :=
      ⟨y.val, (coneAdmissibleIffOfBoundedDistance hr hrInf ho y.val).mpr y.property⟩
    have hy : rebase x = y := Subtype.ext rfl
    exact ⟨mk x, (I_mk x).trans (congrArg mk' hy)⟩
  let e := IsometryEquiv.mk' I (Function.surjInv hI_surj)
    (Function.rightInverse_surjInv hI_surj) hI
  refine ⟨e, ⟨fun x => ⟨rebase x, fun _ => rfl, I_mk x⟩, ?_⟩, ?_⟩
  · let x : ConeSequence X o r := ⟨o, ⟨0, by simp⟩⟩
    let y : ConeSequence X o' r := ⟨o', ⟨0, by simp⟩⟩
    change I (mk x) = mk' y
    exact (I_mk x).trans (coneMkEqOfBoundedDistance ω hω hr hrInf (rebase x) y ho)
  · intro e' he'
    apply IsometryEquiv.ext
    intro a
    obtain ⟨x, rfl⟩ := hmk a
    obtain ⟨y, hy, he'x⟩ := he'.1 x
    have hxy : y = rebase x := Subtype.ext (funext hy)
    exact he'x.trans (by rw [hxy]; exact (I_mk x).symm)

theorem coneMapsSimultaneousChange : ConeIdentificationSpec.simultaneousChange.{u, v} := by
  intro X Y _ _ o o' r ω hω hr hrInf f g lam ε lam' ε' hf _ ho hfg
  obtain ⟨C, hC⟩ := ho
  obtain ⟨D, hD⟩ := hfg
  have hlam : 0 ≤ lam := zero_le_one.trans hf.1
  refine ⟨⟨⟨lam * (C : ℝ) + ε + (D : ℝ),
    add_nonneg (add_nonneg (mul_nonneg hlam C.coe_nonneg) hf.2.1) D.coe_nonneg⟩,
    fun i => ?_⟩, ?_⟩
  · change dist (f (o i)) (g (o' i)) ≤ lam * (C : ℝ) + ε + (D : ℝ)
    calc
      _ ≤ dist (f (o i)) (f (o' i)) + dist (f (o' i)) (g (o' i)) :=
        dist_triangle _ _ _
      _ ≤ (lam * dist (o i) (o' i) + ε) + (D : ℝ) :=
        add_le_add (hf.2.2 _ _).2 (hD (o' i))
      _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hC i) hlam) le_rfl) le_rfl
  · intro I J F G hI hJ hF hG
    funext a
    change J (F a) = G (I a)
    obtain ⟨x, rfl⟩ := coneMkSurjective ω hω hr hrInf a
    obtain ⟨x', hx', hIx⟩ := hI x
    obtain ⟨y, hy, hFx⟩ := hF x
    obtain ⟨y', hy', hJy⟩ := hJ y
    obtain ⟨z, hz, hGx⟩ := hG x'
    have hyz : AtBoundedDistance y'.val z.val := by
      refine ⟨D, fun i => ?_⟩
      rw [hy', hy, hz, hx']
      exact hD (x.val i)
    have hclass : ConeSpec.mkValue ω hω hr hrInf y' = ConeSpec.mkValue ω hω hr hrInf z :=
      coneMkEqOfBoundedDistance ω hω hr hrInf y' z hyz
    exact (congrArg J hFx).trans (hJy.trans (hclass.trans (hGx.symm.trans (congrArg G hIx.symm))))

theorem coneMapsChangeBasepoints : ConeIdentificationSpec.changeBasepoints.{u, v} := by
  intro X Y _ _ o o' r ω hω hr hrInf f lam ε hf ho
  exact coneMapsSimultaneousChange ω hω hr hrInf hf hf ho ⟨0, by simp⟩

theorem coneMapsChangeMap : ConeIdentificationSpec.changeMap.{u, v} := by
  intro X Y _ _ o r ω hω hr hrInf f g lam ε lam' ε' hf hg hfg
  have ho : AtBoundedDistance o o := ⟨0, by simp⟩
  obtain ⟨hbase, hcomm⟩ := coneMapsSimultaneousChange ω hω hr hrInf hf hg ho hfg
  refine ⟨hbase, fun J F G hJ hF hG => ?_⟩
  exact hcomm id J F G (fun x => ⟨x, fun _ => rfl, rfl⟩) hJ hF hG

end Geo05
