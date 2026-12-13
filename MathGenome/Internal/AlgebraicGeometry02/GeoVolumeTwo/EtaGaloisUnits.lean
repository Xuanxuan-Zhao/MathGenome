import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGaloisUnits
import MathGenome.Internal.RingModuleAssociativeAlgebra.RM03.Brauer.AbsoluteIsomorphism
import MathGenome.Internal.FieldAndGaloisTheoryDeepening.GaloisFormalization.GH.Hilbert90

noncomputable section
namespace GeoVolumeTwo.EtaGaloisUnits
open GaloisFormalization GaloisFormalization.GH.Model
open RM03.Brauer
universe u v w
set_option backward.isDefEq.respectTransparency false
variable (k : Type u) (S : Type v) [Field k] [Field S] [Algebra k S] [IsSepClosure k S]
local instance : TopologicalSpace Sˣ := ⊥
local instance : DiscreteTopology Sˣ := ⟨rfl⟩
local instance : ContinuousSMul Gal(S/k) Sˣ := GH.KrullLayers.continuous_unitsAction k S

theorem hOne : Specs.hOneAt k S :=
  GH.Hilbert90.unitsVanishing (k := k) (L := S)

local notation "Z" => ContinuousCohomology.continuousCocycles k S
local notation "Γ" => Gal(S/k)
local notation "M" => Additive Sˣ

def convertCycle (c : Z) : continuousCocycles Γ M 2 := by
  let a : continuousCochains Γ M 2 :=
    ⟨fun x => Additive.ofMul (c.val.val (x 0, x 1)),
      continuous_ofMul.comp (Continuous.comp (show Continuous c.val.val from c.property)
        ((continuous_apply 0).prodMk (continuous_apply 1)))⟩
  refine ⟨a, (GH.mem_continuousCocycles_two a).mpr ?_⟩
  intro g h j
  rw [add_comm]
  exact c.val.property g h j

private theorem pair_eta {T : Type*} (x : Fin 2 → T) : ![x 0,x 1] = x := by
  funext i
  fin_cases i <;> rfl

theorem convertCycle_surjective : Function.Surjective (convertCycle k S) := by
  intro a
  have hp : Continuous (fun p : Γ × Γ => ![p.1,p.2]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  let c : ScalarObstruction.ScalarCocycle k S :=
    ⟨fun p => (a.val.val ![p.1,p.2]).toMul, by
      intro g h j
      have e := (GH.mem_continuousCocycles_two a.val).mp a.property g h j
      rw [add_comm] at e
      exact congrArg Additive.toMul e⟩
  refine ⟨⟨c, continuous_toMul.comp (a.val.property.comp hp)⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact congrArg a.val.val (pair_eta x)

def classHom : Z →* Multiplicative (ContinuousH Γ M 2) where
  toFun c := Multiplicative.ofAdd (continuousClass Γ M 2 (convertCycle k S c))
  map_one' := congrArg Multiplicative.ofAdd (map_zero (continuousClass Γ M 2))
  map_mul' c d := congrArg Multiplicative.ofAdd
    (map_add (continuousClass Γ M 2) (convertCycle k S c) (convertCycle k S d))

theorem classHom_surjective : Function.Surjective (classHom k S) := by
  intro z
  obtain ⟨a, ha⟩ := GH.continuousClass_surjective 2 z.toAdd
  obtain ⟨c, rfl⟩ := convertCycle_surjective k S a
  exact ⟨c, congrArg Multiplicative.ofAdd ha⟩

private theorem differential_pair (t : continuousCochains Γ M 1) (g h : Γ) :
    (continuousDifferential Γ M 1 t).val ![g,h] =
      g • t.val ![h] - t.val ![g*h] + t.val ![g] := by
  rw [GH.differential_one, add_comm (t.val ![g]), add_sub_right_comm]

theorem classHom_kernel :
    ContinuousCohomology.continuousCoboundaries k S = (classHom k S).ker := by
  ext c
  change (∃ f : ContinuousCohomology.continuousOneCochains k S,
    ScalarObstruction.coboundary k S f.val = c.val) ↔
    continuousClass Γ M 2 (convertCycle k S c) = 0
  rw [← map_zero (continuousClass Γ M 2), GH.continuousClass_succ_eq_iff]
  change _ ↔ ∃ t : continuousCochains Γ M 1,
    continuousDifferential Γ M 1 t = (convertCycle k S c).val - 0
  simp only [sub_zero]
  constructor
  · rintro ⟨f,hf⟩
    let t : continuousCochains Γ M 1 :=
      ⟨fun x => Additive.ofMul (f.val (x 0)),
        continuous_ofMul.comp ((show Continuous f.val from f.property).comp (continuous_apply 0))⟩
    refine ⟨t, Subtype.ext ?_⟩
    funext x
    rw [← pair_eta x, differential_pair]
    exact congrArg (fun z : ScalarObstruction.ScalarCocycle k S =>
      Additive.ofMul (z.val (x 0,x 1))) hf
  · rintro ⟨t,ht⟩
    have hp : Continuous (fun g : Γ => ![g]) := by
      apply continuous_pi
      intro i
      rw [Subsingleton.elim i 0]
      exact continuous_id
    refine ⟨⟨fun g => (t.val ![g]).toMul, continuous_toMul.comp (t.property.comp hp)⟩,
      Subtype.ext ?_⟩
    funext p
    have he := congrArg (fun a : continuousCochains Γ M 2 => a.val ![p.1,p.2]) ht
    rw [differential_pair] at he
    exact congrArg Additive.toMul he

theorem comparison : Specs.comparisonAt k S := by
  let e := (QuotientGroup.quotientMulEquivOfEq (classHom_kernel k S)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (classHom k S) (classHom_surjective k S))
  refine ⟨⟨(Additive.toMul.trans e.toEquiv).trans Multiplicative.toAdd,
    fun x y => congrArg Multiplicative.toAdd (map_mul e x.toMul y.toMul)⟩, ?_⟩
  intro c a ha
  change continuousClass Γ M 2 (convertCycle k S c) = continuousClass Γ M 2 a
  apply congrArg
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact (ha (x 0) (x 1)).symm.trans (congrArg a.val.val (pair_eta x))

theorem brauer : Specs.brauerAt.{u,v,w} k S := by
  obtain ⟨g,hg,e,_⟩ :=
    AbsoluteIsomorphism.absolute_brauer_isomorphism.{u,v,w} (k := k) (S := S)
  let := g
  obtain ⟨f,_⟩ := comparison k S
  exact ⟨g,hg,⟨e.trans f⟩⟩

end GeoVolumeTwo.EtaGaloisUnits
