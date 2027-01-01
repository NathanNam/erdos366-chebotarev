import SK221Frames

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
theorem unimodular221 (s ρ : ℝ) (v : FinPlace E) :
    (boxes221 d T D σ s ρ v).UnitDet v := by
  let p := v.resPrime
  let w : PPlace E p.val := ⟨v,rfl⟩
  change (atPlace221 d T D σ s ρ p w).UnitDet v
  unfold atPlace221
  split
  · let f := (T p w).f
    have hu : (f.i:E)*f.l - (f.j:E)*f.k = 1 := f.det_cast
    change v.abv (σ (f.i:E)*σ (f.l:E) - σ (f.j:E)*σ (f.k:E)) = 1
    rw [← map_mul, ← map_mul, ← map_sub, hu,map_one,map_one]
  split
  · let g := (frob v)⁻¹ * σ
    change v.abv (σ (g.symm x)*σ (g.symm d.form.d) -
      σ (g.symm y)*σ (g.symm d.form.c)) = 1
    rw [← map_mul σ, ← map_mul σ, ← map_sub σ, ← map_mul g.symm, ← map_mul g.symm, ← map_sub g.symm,
      d.form.unimodular,map_one,map_one,map_one]
  exact Box.unitDet_std v

def exceptions221 (T : Family E) : Set (FinPlace E) :=
  {v | (T v.resPrime ⟨v,rfl⟩).w ≠ 0}

omit [IsGalois ℚ E] in
theorem exceptionsFinite221 (hT : Wdata x y T) : (exceptions221 T).Finite := by
  obtain ⟨F,hF⟩ := hT.2
  have h := F.finite_toSet.preimage' (f := FinPlace.resPrime (K := E)) fun p _ =>
    (FinPlace.finite_resPrime E p.val).subset fun _ hp => congrArg Subtype.val hp
  exact h.subset fun v hv => by
    change v.resPrime ∈ F
    by_contra hn
    exact hv (hF v.resPrime hn ⟨v,rfl⟩)

omit [IsGalois ℚ E] in
theorem away221 (hT : Wdata x y T) (s ρ : ℝ) :
    ∀ᶠ v in cofinite, boxes221 d T D σ s ρ v = Box.std := by
  have hf : {v : FinPlace E | ∃ m, ShortRows.resonant D s ρ v.resPrime m}.Finite :=
    (finiteResonant183 D s ρ).preimage' (f := FinPlace.resPrime) fun p _ =>
      (FinPlace.finite_resPrime E p.val).subset fun _ h => congrArg Subtype.val h
  filter_upwards [(exceptionsFinite221 T hT).eventually_cofinite_notMem,
    hf.eventually_cofinite_notMem] with v hw hp
  change ¬ (T v.resPrime ⟨v,rfl⟩).w ≠ 0 at hw
  change ¬ ∃ m, ShortRows.resonant D s ρ v.resPrime m at hp
  rw [boxes221,atPlace221,ite_eq_right hw,dite_eq_right hp]

omit [IsGalois ℚ E] in
theorem exactOutside221 (s ρ : ℝ) (v : FinPlace E) (h : v ∉ exceptions221 T) :
    (boxes221 d T D σ s ρ v).Exact v := by
  change ¬ (T v.resPrime ⟨v,rfl⟩).w ≠ 0 at h
  rw [boxes221,atPlace221,ite_eq_right h]
  split
  · rename_i hm
    have hp : 0 < (v.resPrime.val:ℝ) := by exact_mod_cast v.resPrime.prop.pos
    intro i
    fin_cases i
    · refine ⟨((v.resPrime.val : E) ^ order221 D hm.choose)⁻¹, ?_⟩
      change _ = Real.exp ((order221 D hm.choose : ℝ) * Real.log v.resPrime.val)
      rw [map_inv₀, map_pow, v.abv_resPrime,inv_pow,inv_inv,Real.exp_nat_mul,Real.exp_log hp]
    · exact ⟨1, (map_one _).trans Real.exp_zero.symm⟩
  exact Box.exact_std v

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unimodular221
#print axioms Erdos366.Skeleton.Neutral.exceptions221
#print axioms Erdos366.Skeleton.Neutral.exceptionsFinite221
#print axioms Erdos366.Skeleton.Neutral.away221
#print axioms Erdos366.Skeleton.Neutral.exactOutside221
